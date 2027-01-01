package org.continuon.aegis

import android.content.Context
import android.os.SystemClock
import android.util.AtomicFile
import org.json.JSONObject
import java.io.File
import java.security.Signature

/**
 * The process-wide state: one sealed [Vault] and one Rust app handle, shared
 * by the activity and the reminder receiver. Every call takes this object's
 * lock, so a reminder's Cancel and a screen action never interleave.
 */
object Aegis {
    private var handle = 0L
    private lateinit var vault: Vault
    private lateinit var chain: ChainStore
    private lateinit var server: ServerStore
    internal lateinit var evidence: File
        private set

    /** Why opening failed, shown instead of any screen. */
    var openError: String? = null
        private set

    @Synchronized
    fun init(context: Context): Boolean {
        if (handle != 0L) return true
        val app = context.applicationContext
        vault = Vault(app)
        chain = ChainStore(app, vault)
        server = ServerStore(app, vault)
        evidence = File(app.filesDir, "evidence").apply { mkdirs() }
        return reload()
    }

    /** (Re)open the Rust state from the sealed file as it is on disk now. */
    private fun reload(): Boolean {
        if (handle != 0L) Native.appFree(handle)
        handle = 0L
        return try {
            val l = vault.load()
            handle = Native.appOpen(l.config, l.ledger, uptime(), boot())
            openError = if (handle == 0L) "Stored state refused: " + Native.lastError() else null
            handle != 0L
        } catch (e: Exception) {
            openError = e.message ?: e.javaClass.simpleName
            false
        }
    }

    fun now(): Long = System.currentTimeMillis() / 1000

    /** Seconds since the phone started, sleep included. Unlike [now], nobody
     * can set it. The desktop smoke test replaces it. */
    internal var uptime: () -> Long = { SystemClock.elapsedRealtime() / 1000 }

    /** Which start of the phone this is: the kernel makes a new random name at
     * each. Where Android does not let the app read it, a name of this process
     * alone, so that data from before it counts as old and never as new. The
     * desktop tests replace it. */
    internal var boot: () -> String = { start }
    private val start: String by lazy {
        runCatching { File("/proc/sys/kernel/random/boot_id").readText().trim() }.getOrNull()?.ifEmpty { null }
            ?: hex(ByteArray(16).also { java.security.SecureRandom().nextBytes(it) })
    }

    /** What the owner wants to do next. Rust says how new the chain data must be for it. */
    enum class Need(internal val key: String) { CHECK("check"), DATE("date"), RELEASE("release") }

    /** Whether the stored snapshot is new enough for [need], so that no sync is due. */
    @Synchronized
    fun chainFits(need: Need): Boolean = chainStatus()?.optBoolean(need.key) == true

    /** Rust's answer about the stored snapshot's age, also while frozen; null without one. */
    private fun chainStatus(): JSONObject? {
        val h = latest()
        val head = chain.head() ?: return null
        return if (h == 0L) null else JSONObject(Native.appChainStatus(h, head, now(), uptime()))
    }

    /** The owner pressed Confirm on the summary, which showed [shown]. */
    @Synchronized
    fun confirm(psbt: ByteArray, intended: String, shown: String): JSONObject =
        ledger { h, s -> Native.appConfirm(h, s, psbt, chain.get() ?: "", now(), intended, shown) }

    @Synchronized
    fun addPayee(authed: Signature, name: String, address: String, method: String, hours: String): JSONObject =
        config(authed) { h, s -> Native.appAddPayee(h, s, name, address, method, hours, now(), chain.get() ?: "") }

    /** Whether [setting] would loosen a rule: then it needs [Need.DATE]. A
     * tightening never waits for a sync. */
    @Synchronized
    fun loosens(setting: JSONObject): Boolean =
        ready() && Native.appLoosens(handle, setting.toString(), now(), chain.get() ?: "")

    @Synchronized
    fun setRule(authed: Signature, setting: JSONObject): JSONObject =
        config(authed) { h, s -> Native.appSetRule(h, s, setting.toString(), now(), chain.get() ?: "") }

    fun signer(): Signature = vault.configSigner()

    /** Save how long the waits have run. Every other save does so too. */
    @Synchronized
    fun saveTimer(): JSONObject = ledger { h, s -> Native.appSaveTimer(h, s) }

    @Synchronized
    fun view(): JSONObject {
        // After a freeze the in-memory state may not match the file: show nothing from it.
        if (!ready()) return JSONObject().put("result", "error").put("error", unready())
        // Pending rule changes take effect only after both clocks pass.
        return JSONObject(Native.appView(handle, now(), chain.head() ?: ""))
    }

    // Synchronized: reading an AtomicFile deletes a write still under way.
    @Synchronized
    fun chainJson(): String? = chain.get()

    /** No snapshot is stored, not even one that cannot be read. */
    @Synchronized
    fun neverSynced(): Boolean = !chain.exists()

    /** The snapshot's tip and age, for the owner. */
    @Synchronized
    fun chainSummary(): String = when {
        chain.head() != null -> chainStatus()?.optString("summary") ?: "Aegis is not open."
        chain.exists() -> "Chain state unreadable or altered. Sync again."
        else -> "Chain not synced yet."
    }

    /** For the restart probe, which runs no sync; the app uses the methods here. */
    fun chainStore(): ChainStore = chain

    /** Store a synced (or, on regtest, imported) snapshot, then record its spends in the ledger at
     * once: the ledger is rollback-protected, the chain file is not, so an
     * older sealed chain copy put back later cannot hide them. */
    @Synchronized
    fun importChain(json: String, began: Long = uptime()): String? {
        recordStored()
        chain.put(json, began)?.let { return it }
        // While frozen the ledger cannot be written: recover() records this
        // snapshot's spends before it reports success.
        if (!ready()) return null
        val raw = chain.get() ?: return "The stored chain state does not open."
        val r = ledger { h, s -> Native.appObserve(h, s, raw, now()) }
        return if (r.optString("result") == "ok") null else "Synced, but its spends were not recorded: " + r.optString("error")
    }

    /** Record from the stored snapshot before it goes, in case that failed when
     * it was stored: only it may show an unconfirmed spend with its key (§4.6).
     * Best effort, so that a phone that cannot save still takes fresh data.
     * Nothing is written when there is nothing new. */
    private fun recordStored() {
        if (ready()) chain.get()?.let { raw -> ledger { h, s -> Native.appObserve(h, s, raw, now()) } }
    }

    /** The enrolled account's network, also while frozen; null if none. */
    @Synchronized
    fun enrolledNetwork(): String? {
        val h = latest()
        if (h == 0L) return null
        val p = JSONObject(Native.appSyncPlan(h))
        return if (p.optString("result") == "ok") JSONObject(p.getString("plan")).getString("network") else null
    }

    /** The owner's chain-source settings, or null when none (valid) are saved. */
    @Synchronized
    fun server(): Server? = server.get()

    /** Save the chain source. Needs the owner's unlock, like any setting that
     * decides what the phone believes (§4). */
    @Synchronized
    fun setServer(authed: Signature, s: Server) = server.put(authed, s)

    /** What a sync needs, read together: the account, the server and the headers. */
    class SyncJob(val plan: String, val server: Server, val headers: ByteArray?)

    /** Throws with the reason when there is nothing to sync. Starting over
     * leaves the stored headers unread. */
    @Synchronized
    fun syncJob(startOver: Boolean): SyncJob {
        val h = latest()
        check(h != 0L) { openError ?: "Aegis is not open." }
        val s = checkNotNull(server.get()) { "Set an Electrum server on the Chain screen first." }
        val p = JSONObject(Native.appSyncPlan(h))
        check(p.optString("result") == "ok") { p.optString("error") }
        return SyncJob(p.getString("plan"), s, if (startOver) null else server.headers())
    }

    /** Get the signed payment [txid] ready, and the server to send it to: null, or why not. */
    @Synchronized
    fun prepareSend(txid: String): JSONObject? {
        val r = if (ready()) JSONObject(Native.appPrepareSend(handle, txid)) else hold(unready()).put("code", "unsent")
        return r.takeIf { it.optString("result") != "ok" }
    }

    @Synchronized
    fun saveHeaders(b: ByteArray): Boolean = server.putHeaders(b)

    @Synchronized
    fun forgetChain(): Boolean {
        recordStored()
        return chain.forget()
    }

    private fun hold(reason: String) = JSONObject().put("decision", "HOLD").put("result", "refused")
        .put("error", reason).put("findings", org.json.JSONArray().put(reason))

    private const val UNREADABLE = "Chain state unreadable or altered. Sync again on the Chain screen."
    private const val RECOVERY = "HOLD: restore the latest sealed file, restart and authenticate with fresh chain data."

    /** Why [ready] said no. Only a frozen phone needs its file restored. */
    private fun unready(): String = when {
        handle == 0L -> openError ?: "Aegis is not open."
        vault.frozen -> RECOVERY
        else -> "HOLD: Aegis could not read its records just now. Try again."
    }

    /**
     * Whether the app may act: nothing is frozen, and [handle] holds what the
     * sealed file holds. If that is not certain, because a save failed or an
     * interrupted one has only now been finished, the state is read again from
     * the file first. Everything that acts on [handle] asks this before it does,
     * so this also brings the waits up to date.
     */
    @Synchronized
    fun ready(): Boolean = ::vault.isInitialized && (handle != 0L || reload()) && vault.ready() && (vault.inStep || reload()) &&
        Native.appTick(handle, uptime())

    /** [handle], as recent as it can be, also while frozen: a sync needs only
     * the account, and a recovery that failed halfway needs a new sync. */
    private fun latest(): Long {
        ready()
        return handle
    }

    /** The phone is known to be frozen: only [recover] goes on. */
    @Synchronized
    fun frozen(): Boolean = ::vault.isInitialized && vault.frozen

    @Synchronized
    fun generation(): Long = vault.currentGeneration()

    /** Any intervening write, even Cancel then a new hold for the same
     * txid, invalidates the pending unlock. Read the chain after unlock. */
    @Synchronized
    fun release(txid: String, expected: Long): JSONObject {
        if (!ready()) return hold(unready())
        if (generation() != expected) return hold("The payment state changed. Review it again.")
        val c = chain.get() ?: return hold("Sync the chain first.")
        return ledger { h, s -> Native.appRelease(h, s, txid, c, now()) }
    }

    @Synchronized
    fun recover(authed: Signature) {
        val raw = checkNotNull(chain.reimported) { "Sync the chain first." }
        check(raw == chain.get()) { "Sync the chain again: the stored chain data changed." }
        // Before the freeze is lifted, and keeping the import until then:
        vault.recover(authed, raw) {
            // The restored file may be ahead of this process's memory.
            check(reload()) { "The restored state did not open; still frozen." }
            // The import was made while frozen, so its spends are not yet in the
            // rollback-protected ledger. Rust checks that the sync is new and
            // covers the restored state, then records them.
            val r = JSONObject(Native.appRecover(handle, vault.Writer(null), raw, now()))
            check(r.optString("result") == "ok") { "Still frozen: " + r.optString("error") }
        }
        chain.consumeReimport()
    }

    /** Run a ledger-only operation (no authentication). */
    @Synchronized
    fun ledger(op: (Long, Native.Sink) -> String): JSONObject = run(null, op)

    /** Run a config operation with the Signature a BiometricPrompt unlocked. */
    @Synchronized
    fun config(authed: Signature, op: (Long, Native.Sink) -> String): JSONObject = run(authed, op)

    private fun run(authed: Signature?, op: (Long, Native.Sink) -> String): JSONObject {
        if (!ready()) return hold(unready())
        val w = vault.Writer(authed)
        var acknowledged = false
        val r = try {
            // A save followed by an error may be one that Rust does not know
            // of. A backup check and a signed one give a result without a save.
            JSONObject(op(handle, w)).also { acknowledged = it.optString("result") != "error" && it.optBoolean("saved", true) }
        } finally {
            if (w.used && !acknowledged) vault.distrust()
        }
        // Reads the state again from the file after any save that failed.
        if (!ready()) return hold(unready())
        w.error?.let { if (r.optString("result") == "error") r.put("error", r.optString("error") + " (" + it + ")") }
        return r
    }

    @Synchronized
    fun check(psbt: ByteArray, intended: String): JSONObject {
        if (!ready()) return hold(unready())
        val c = chain.get() ?: return JSONObject().put("decision", "HOLD").put("findings", org.json.JSONArray().put(
            if (chain.unreadable) UNREADABLE
            else "No chain state yet. Sync it on the Chain screen."))
        return decided(Native.appCheck(handle, psbt, c, now(), intended))
    }

    /** The summary of the payment on hold [txid], as [check] gives it. */
    @Synchronized
    fun review(txid: String): JSONObject {
        if (!ready()) return hold(unready())
        val c = chain.get() ?: return hold("Sync the chain first, on the Chain and server screen.")
        return decided(Native.appReview(handle, txid, c, now()))
    }

    @Synchronized
    fun checkSigned(txid: String, returned: ByteArray): JSONObject =
        ledger { h, s -> Native.appCheckSigned(h, s, txid, returned, chain.get() ?: "", now()) }
            .let { if (it.has("decision")) it else hold(it.optString("error", "internal error")) }

    /** A receive address (§4.4), recorded as given out before it is returned.
     * Each call may use one up: call it only when the owner asks. */
    @Synchronized
    fun receive(): JSONObject {
        val c = chain.get()
        // Without the history, an address that was paid would look new.
        if (c == null && chain.unreadable) return JSONObject().put("result", "error").put("error", UNREADABLE)
        return ledger { h, s -> Native.appReceive(h, s, c ?: "", now()) }
    }

    /** The coins behind already public keys (§4.6). */
    @Synchronized
    fun exposure(): JSONObject {
        if (!ready()) return hold(unready())
        val c = chain.get() ?: return JSONObject().put("result", "error").put("error", "Sync the chain first, on the Chain and server screen.")
        return JSONObject(Native.appExposure(handle, c, now()))
    }

    /** The address in a scanned or typed [text], as Rust reads it (§4.2). */
    @Synchronized
    fun readPayee(text: String, method: String): JSONObject = if (ready()) JSONObject(Native.appReadPayee(handle, text, method)) else hold(unready())

    /** The enrolled payee a scanned payment request names (§3.5). */
    @Synchronized
    fun payRequest(text: String): JSONObject = if (ready()) JSONObject(Native.appPayRequest(handle, text)) else hold(unready())

    /** Build an unsigned payment on the phone (§3.5). It is not checked yet. */
    @Synchronized
    fun build(request: JSONObject): JSONObject {
        if (!ready()) return hold(unready())
        val c = chain.get() ?: return JSONObject().put("result", "error").put("error", "Sync the chain first, on the Chain and server screen.")
        return JSONObject(Native.appBuild(handle, request.toString(), c, now()))
    }

    /** One frame of the account to enroll (§4.1); always answers with a "state". */
    @Synchronized
    fun enrollFrame(frame: String): JSONObject {
        val r = if (ready()) JSONObject(Native.appEnrollFrame(handle, frame)) else hold(unready())
        return if (r.has("state")) r else r.put("state", "error")
    }

    /** Forget a half-finished scan of an account (§4.1, §4.5). */
    @Synchronized
    fun accountScanReset() {
        if (handle != 0L) Native.appBackupReset(handle)
    }

    /** One frame of the spare signer's account; always answers with a "state". */
    @Synchronized
    fun backupFrame(frame: String): JSONObject {
        val r = ledger { h, s -> Native.appBackupFrame(h, s, frame, now()) }
        if (!r.has("state")) return r.put("state", "error")
        if (r.getString("state") != "complete") return r
        // A write can land although it was reported as failed: ask the store.
        val v = view()
        val b = v.optJSONObject("backup")
        val kept = b != null && b.getLong("at") == r.getLong("at") && b.getBoolean("passed") == r.getBoolean("passed")
        r.put("saved", r.getBoolean("saved") || kept)
        unsaved = if (r.getBoolean("saved")) null else r to v.optString("enroll")
        return r
    }

    /** The last backup check of the enrolled account, if it could not be
     * saved: the stored record is then an older one. Lost with the process. */
    @Synchronized
    fun unsavedCheck(): JSONObject? = unsaved?.takeIf { it.second == view().optString("enroll") }?.first
    private var unsaved: Pair<JSONObject, String>? = null

    @Synchronized
    fun recoveryCard(): JSONObject =
        if (ready()) JSONObject(Native.appRecoveryCard(handle)) else hold(unready())

    /**
     * Keep the record [o] of a refused payment (§7 step 4), for [record]. The
     * same refusal again, as when its page is drawn again, keeps nothing new.
     * Sealed like the chain data: a report in it names the account and payees.
     */
    @Synchronized
    fun keep(why: String, o: JSONObject) {
        val last = records().firstOrNull { it.endsWith("-$why$SEALED") }?.let(::record)
        // A Trezor's result has no file, and its reasons are one level down.
        fun what(r: JSONObject): List<String?> {
            val s = r.optJSONObject("summary")
            val report = s?.optJSONObject("report")
            return listOf(r.opt("psbt"), s?.opt("txid"), s?.opt("intended"), s?.opt("findings"), report?.opt("findings"), report?.has("default")).map { it?.toString() }
        }
        if (last != null && what(last) == what(o)) return
        // Two in one second must not share a file: the later one would replace the other.
        val now = generateSequence(now()) { it + 1 }.first { !File(evidence, "$it-$why$SEALED").exists() }
        val f = AtomicFile(File(evidence, "$now-$why$SEALED"))
        val out = f.startWrite()
        try {
            out.write(vault.sealFile(EVIDENCE, o.put("time", now).toString().toByteArray(Charsets.UTF_8)))
            // AtomicFile only logs it when this fails.
            out.fd.sync()
            f.finishWrite(out)
        } catch (e: Exception) {
            f.failWrite(out)
            throw e
        }
        vault.syncFolder(evidence)
        for (old in records().drop(MAX_RECORDS)) File(evidence, old).delete()
    }

    /** How many records of refused payments are kept: as many as the screen lists. */
    const val MAX_RECORDS = 50

    /** The names of the kept records, `<time>-<why>.…`, newest first. */
    @Synchronized
    fun records(): List<String> = evidence.list().orEmpty().filter { it.endsWith(SEALED) || it.endsWith(".json") }
        .sortedByDescending { it.substringBefore('-').toLongOrNull() ?: 0 }

    /** A kept record, or null if it does not open. An older build wrote plain JSON. */
    @Synchronized
    fun record(name: String): JSONObject? = runCatching {
        val b = AtomicFile(File(evidence, name)).readFully()
        JSONObject(String(if (name.endsWith(SEALED)) vault.openFile(EVIDENCE, b) else b, Charsets.UTF_8))
    }.getOrNull()

    private const val SEALED = ".sealed"
    private const val EVIDENCE = "aegis evidence v1"

    /** A check result; an answer without a decision (an error) is a HOLD. */
    private fun decided(raw: String): JSONObject {
        val r = JSONObject(raw)
        return if (r.has("decision")) r else hold(r.optString("error", "internal error"))
    }

}

/**
 * The last chain snapshot for the checker (§5.5), from the owner's Electrum
 * server ([ChainSync]) or, on regtest, an imported JSON file (README.md).
 */
class ChainStore(context: Context, private val vault: Vault) {
    // Sealed (see Vault.sealChain): a file-only edit fails to open and reads
    // as no chain state, so every check holds until the next sync.
    private val file = File(context.filesDir, "chain.sealed")
    var reimported: String? = null
        private set

    // The digest of the file as this process last stored it or first opened it,
    // empty after [forget]: another sealed file put in its place does not open.
    // Null until then, so the file found at a start of the app counts by its own age.
    private var stored: ByteArray? = null

    /** Drop the snapshot: every check holds until the next sync. False if the file is still there. */
    fun forget(): Boolean {
        AtomicFile(file).delete()
        stored = ByteArray(0)
        head = null
        reimported = null
        unreadable = false
        return !file.exists()
    }

    fun exists(): Boolean = file.exists()

    /** Recovery used the import; the next freeze needs a new one. */
    fun consumeReimport() {
        reimported = null
    }

    /** True when a chain file exists but does not open (altered or foreign). */
    var unreadable = false
        private set

    fun get(): String? {
        if (!file.exists()) return null
        return try {
            val sealed = AtomicFile(file).readFully()
            val now = digest(sealed)
            check(stored?.contentEquals(now) != false) { "not the file last stored" }
            String(vault.openFile(WHAT, sealed), Charsets.UTF_8).also {
                stored = now
                unreadable = false
            }
        } catch (e: Exception) {
            unreadable = true
            null
        }
    }

    /** Store [snapshot] as Rust hands it back, which checks it and adds when its
     * sync began: [began] is [Aegis.uptime] before the first request, so the age
     * is never understated. Returns an error message or null. */
    fun put(snapshot: String, began: Long = Aegis.uptime()): String? = try {
        val r = JSONObject(Native.chainStore(snapshot, Aegis.now(), Aegis.boot(), began))
        check(r.optString("result") == "ok") { r.optString("error") }
        val json = r.getString("chain")
        // Atomic, like the sealed file: a kill mid-write keeps the old copy.
        val a = AtomicFile(file)
        val out = a.startWrite()
        try {
            val sealed = vault.sealFile(WHAT, json.toByteArray(Charsets.UTF_8))
            out.write(sealed)
            out.fd.sync()
            a.finishWrite(out)
            stored = digest(sealed)
            // Only an import made while frozen can authorise recovery, so a
            // snapshot imported before the freeze never counts as fresh.
            reimported = if (vault.frozen) json else null
            head = null
        } catch (e: Exception) {
            a.failWrite(out)
            throw e
        }
        null
    } catch (e: Exception) {
        e.message ?: "not a chain snapshot"
    }

    private var head: Pair<List<Long>, String>? = null

    /** What Rust needs to say how old the snapshot is ([Native.chainHead]), kept
     * in memory so that the screens do not open and parse the whole file each
     * time. Checks never use it. Null if there is none or it does not open. */
    fun head(): String? {
        // Reread when the file was replaced behind the app's back.
        val stamp = listOf(file.lastModified(), file.length())
        head?.takeIf { it.first == stamp && !unreadable }?.let { return it.second }
        head = null
        return get()?.let(Native::chainHead)?.ifEmpty { null }?.also { head = stamp to it }
    }

    private fun digest(b: ByteArray) = java.security.MessageDigest.getInstance("SHA-256").digest(b)

    private companion object {
        const val WHAT = "aegis chain v2"
    }
}

fun hex(b: ByteArray): String = b.joinToString("") { "%02x".format(it.toInt() and 0xff) }

fun unhex(s: String): ByteArray {
    require(s.length % 2 == 0) { "odd hex" }
    return ByteArray(s.length / 2) { i -> s.substring(2 * i, 2 * i + 2).toInt(16).toByte() }
}
