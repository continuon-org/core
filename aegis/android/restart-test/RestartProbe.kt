package org.continuon.aegis

import android.app.Activity
import android.hardware.biometrics.BiometricManager.Authenticators.DEVICE_CREDENTIAL
import android.hardware.biometrics.BiometricPrompt
import android.os.Bundle
import android.os.CancellationSignal
import android.os.Process
import android.text.Layout
import android.util.Log
import android.view.View
import android.widget.TextView
import org.json.JSONObject
import java.io.File
import java.security.Signature

/** Separate, test-only APK. Never include this activity in the debug app. */
class RestartProbe : Activity() {
    private val sealedFile get() = File(filesDir, "aegis.sealed")
    private fun fixture(name: String) = assets.open(name).use { it.readBytes() }
    private fun chain(t: Long) = """{"tip":200,"mtp":${t-3600},"synced_at":$t,"began":{"boot":"${Aegis.boot()}","uptime":${maxOf(0, Aegis.uptime() - 1)}},
        "highest_used":{"external":1,"internal":null},
        "used":["0014c0cebcd6c3d3ca8c75dc5ec62ebe55330ef910e2","00149c90f934ea51fa0f6504177043e0908da6929983"],
        "origin":{"account":"${String(fixture("account"))}","window":{"external":20,"internal":20}},
        "utxos":[],"unconfirmed":[],"confirmations":[],"txs":[],"spends":[]}"""
    private val script = "00201863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262"
    private val instruction get() = """{"payee":"Bob","sats":50000,"script":"$script"}"""

    /** Render the checked PSBT, not the owner's instruction. This is a layout
     * and focus-text check, not a test of a particular speech engine. */
    private fun checkRecipient(t: Long) {
        val summary = Aegis.ledger { h, _ -> Native.appCheck(h, fixture("psbt"), chain(t), t, instruction) }
        check(summary.getString("decision") == "WAIT")
        val ui = Ui(this)
        ui.paid(summary)
        // Bob's fixture in app_flow.rs, grouped as on the signer.
        val address = "bc1q rp33 g0q5 c5tx sp9a rysr x4k6 zdkf s4nc e4xj 0gdc ccef vpys xf3q ccfm v3"
        val rows = (0 until ui.root.childCount).map { ui.root.getChildAt(it) as TextView }
        val row = rows.single { it.text.toString() == address }
        val label = "Pay Bob: 50,000 sats (0.00050000 BTC)"
        check(rows[rows.indexOf(row) - 1].text.toString() == "$label\nEnrolled address at time of check:")
        val description = row.contentDescription.toString()
        check(description.startsWith("$label. Enrolled address at time of check. "))
        check(description.substringAfter("check. ").replace(", ", " ").replace(" ", "") == address.replace(" ", ""))
        // Constrain the screen to 320dp and double the summary text size.
        rows.forEach { it.textSize = 32f }
        val width = ui.dp(320)
        ui.root.measure(View.MeasureSpec.makeMeasureSpec(width, View.MeasureSpec.EXACTLY),
            View.MeasureSpec.makeMeasureSpec(0, View.MeasureSpec.UNSPECIFIED))
        ui.root.layout(0, 0, width, ui.root.measuredHeight)
        Log.i("AegisRestart", "Recipient layout widthPx=${row.width} lines=${row.lineCount} " +
            "resolvedDirection=${row.textDirection}")
        check(row.width in 1..width) { "Invalid address width at 320dp" }
        check(row.lineCount > 1) { "Address did not wrap at 320dp" }
        // Without supportsRtl Android resolves View.textDirection to FIRST_STRONG.
        // Check what was laid out, including every run inside each wrapped line.
        for (line in 0 until row.lineCount) {
            val direction = row.layout.getParagraphDirection(line)
            Log.i("AegisRestart", "Recipient line=$line direction=$direction")
            check(direction == Layout.DIR_LEFT_TO_RIGHT) {
                "Address line $line is not left to right"
            }
            for (offset in row.layout.getLineStart(line) until row.layout.getLineEnd(line)) {
                check(!row.layout.isRtlCharAt(offset)) { "Reversed address at $offset" }
            }
            check(row.layout.getEllipsisCount(line) == 0)
            check(row.layout.getLineMax(line) <= row.width + 1f)
        }
        check(row.layout.getLineEnd(row.lineCount - 1) == address.length)
    }

    private fun verify(status: String): JSONObject {
        val ledger = JSONObject(String(checkNotNull(Vault(this).load().ledger)))
        val approvals = ledger.getJSONArray("approvals")
        check(approvals.length() == 1)
        val a = approvals.getJSONObject(0)
        check(a.getString("status") == status && a.getLong("debit") == 52_081L)
        val i = a.getJSONObject("intended")
        check(i.getString("payee") == "Bob" && i.getLong("amount") == 50_000L && i.getString("script") == script)
        val extra = ledger.getJSONArray("extras").getJSONObject(0)
        check(extra.getString("txid") == a.getString("txid"))
        check(extra.isNull("relay") == (status == "held"))
        check(extra.isNull("approved") == (status == "held"))
        return a
    }

    /** The waits also run on the phone's running time, which a test cannot move
     * (§3.1), so put a little over a day onto the saved count. The next step's
     * process reads it. Not the 91,000 seconds that the dates lie back: the step
     * "cancel" sets the clocks back to those dates, and a count over 26 hours
     * ahead of the clocks would show the payee's date to be wrong. */
    private fun age() {
        val vault = Vault(this)
        val saved = vault.load()
        val doc = JSONObject(String(checkNotNull(saved.ledger)))
        val timer = doc.getJSONObject("timer")
        timer.put("count", timer.getLong("count") + 87_000)
        check(vault.Writer(null).write(checkNotNull(saved.config), false, doc.toString().toByteArray()))
    }

    // run.sh passes a fresh token per step, so a stale log line never counts.
    private fun pass(step: String) =
        Log.i("AegisRestart", "PASS $step token=${intent.getStringExtra("token") ?: "-"} pid=${Process.myPid()}")

    private fun unlock(signer: Signature?, action: (Signature?) -> Unit) {
        val prompt = BiometricPrompt.Builder(this).setTitle("Authorize synthetic restart test")
            .setAllowedAuthenticators(DEVICE_CREDENTIAL).build()
        val callback = object : BiometricPrompt.AuthenticationCallback() {
            override fun onAuthenticationSucceeded(result: BiometricPrompt.AuthenticationResult) {
                action(result.cryptoObject?.signature)
            }
            override fun onAuthenticationError(code: Int, msg: CharSequence) {
                Log.e("AegisRestart", "FAIL $code $msg")
            }
        }
        if (signer == null) prompt.authenticate(CancellationSignal(), mainExecutor, callback)
        else prompt.authenticate(BiometricPrompt.CryptoObject(signer), CancellationSignal(), mainExecutor, callback)
    }

    companion object {
        // Per process: run.sh force-stops the app before each step.
        private var started: String? = null
    }

    override fun onCreate(state: Bundle?) {
        super.onCreate(state)
        // A configuration change that configChanges doesn't cover relaunches
        // this activity in the same process with the same intent. Running the
        // step again would repeat its checks and call authenticate() a second
        // time, which cancels the first prompt (code 5). The first instance
        // owns the step. A new step in the same process means force-stop
        // didn't give a fresh process, so it fails at once. The step is
        // compared too, since the README's manual loop passes no token.
        val launch = "${intent.getStringExtra("step")} token=${intent.getStringExtra("token") ?: "-"}"
        started?.let { owner ->
            if (owner == launch) Log.i("AegisRestart", "RELAUNCH ignored pid=${Process.myPid()}")
            else Log.e("AegisRestart", "FAIL stale process pid=${Process.myPid()} already ran $owner")
            return
        }
        started = launch
        check(packageName == "org.continuon.aegis.restart")
        val step = intent.getStringExtra("step")
        val earlier = File(filesDir, "held.test")
        val latest = File(filesDir, "released.test")
        if (step == "init") {
            check(!sealedFile.exists())
            // Else every restart of the app would ask for a new sync.
            check(Aegis.boot() == File("/proc/sys/kernel/random/boot_id").readText().trim())
            val vault = Vault(this)
            vault.load()
            unlock(vault.configSigner()) { signer ->
                val t = Aegis.now() - 91_000
                val config = JSONObject(String(fixture("config")))
                val payees = config.getJSONArray("payees")
                for (j in 0 until payees.length()) {
                    payees.getJSONObject(j).getJSONArray("addresses").getJSONObject(0).put("added_at", t)
                }
                val writer = vault.Writer(signer)
                check(writer.write(config.toString().toByteArray(), true, fixture("ledger"))) { writer.error.toString() }
                check(Aegis.init(this)) { Aegis.openError.toString() }
                checkRecipient(t)
                val hold = Aegis.ledger { h, s -> Native.appConfirm(h, s, fixture("psbt"), chain(t), t, instruction, "WAIT") }
                check(hold.getString("result") == "held") { hold.toString() }
                age()
                verify("held")
                sealedFile.copyTo(earlier)
                pass("init")
            }
            return
        }
        if (step == "missing") {
            // Simulate an authenticated, unexposed record from a buggy writer.
            verify("held")
            val vault = Vault(this)
            val saved = vault.load()
            val doc = JSONObject(String(checkNotNull(saved.ledger)))
            doc.getJSONArray("approvals").getJSONObject(0).remove("intended")
            check(vault.Writer(null).write(checkNotNull(saved.config), false, doc.toString().toByteArray()))
            pass("missing")
            return
        }
        if (step == "rollback") {
            check(!Aegis.init(this) && !Aegis.ready())
            latest.copyTo(sealedFile, overwrite = true)
            // "Try again" in the same process: it opens, still frozen.
            check(Aegis.init(this) && !Aegis.ready()) { Aegis.openError.toString() }
            pass("rollback")
            return
        }
        check(Aegis.init(this)) { Aegis.openError.toString() }
        if (step == "cancel") {
            val held = Aegis.view().getJSONArray("approvals").getJSONObject(0)
            check(held.getBoolean("cancel_only") && held.getLong("debit") == 52_081L)
            val id = held.getString("txid")
            val before = Aegis.generation()
            check(Aegis.chainStore().put(chain(Aegis.now())) == null)
            check(Aegis.release(id, before).getString("decision") == "HOLD")
            check(Aegis.ledger { h, s -> Native.appCancel(h, s, id, Aegis.now()) }.getString("result") == "ok")
            check(Aegis.view().getJSONArray("approvals").length() == 0)
            // A delayed unlock must not release a new hold with the same txid.
            val t = held.getLong("confirmed_at")
            val next = Aegis.ledger { h, s -> Native.appConfirm(h, s, fixture("psbt"), chain(t), t, instruction, "WAIT") }
            check(next.getString("result") == "held" && next.getString("txid") == id)
            check(Aegis.release(id, before).getString("decision") == "HOLD")
            age()
            verify("held")
            sealedFile.copyTo(earlier, overwrite = true)
            pass("cancel")
            return
        }
        if (step == "release") {
            val held = verify("held")
            val id = held.getString("txid")
            val t = held.getLong("release_at")
            val before = Aegis.generation()
            val lag = Aegis.ledger { h, s -> Native.appRelease(h, s, id, chain(t), t) }
            // The rules' clock is min(now, mtp): a lagging MTP is too early (#292).
            check(lag.getString("result") == "too_early" && !lag.has("relay_psbt")) { lag.toString() }
            check(Aegis.generation() == before)
            check(Aegis.chainStore().put(chain(Aegis.now())) == null)
            pass("held after restart, lagging MTP too early")
            unlock(null) {
                val r = Aegis.release(id, before)
                check(r.getString("result") == "show" && r.getString("relay_psbt").startsWith("70736274ff")) { r.toString() }
                check(Aegis.generation() == before + 1)
                verify("released")
                sealedFile.copyTo(latest)
                pass("release")
            }
            return
        }
        val id = verify("released").getString("txid")
        fun redisplay() = Aegis.ledger { h, s -> Native.appRedisplay(h, s, id, chain(Aegis.now()), Aegis.now()) }
        when (step) {
            "again" -> {
                val gen = Aegis.generation()
                val first = redisplay()
                check(first.getString("result") == "show" && gen == Aegis.generation())
                check(first.getString("relay_psbt") == hex(fixture("relay")))
                val signed = fixture("signed")
                val good = Aegis.checkSigned(id, signed)
                check(good.getString("decision") == "MATCH" && good.getString("tx") == hex(signed))
                // The key it carries is recorded as public (§4.6): a newer file.
                check(good.getBoolean("saved") && Aegis.generation() == gen + 1)
                sealedFile.copyTo(latest, overwrite = true)
                signed[signed.lastIndex] = 1 // different locktime
                val changed = Aegis.checkSigned(id, signed)
                check(changed.getString("decision") == "REJECT" && changed.getBoolean("tampering"))
                val unsigned = Aegis.checkSigned(id, unhex(first.getString("relay_psbt")))
                check(unsigned.getString("decision") == "REJECT" && unsigned.isNull("tx"))
                val stale = Aegis.ledger { h, s ->
                    Native.appRedisplay(h, s, id, chain(Aegis.now() - 91_000), Aegis.now())
                }
                check(stale.getString("decision") == "HOLD" && !stale.has("relay_psbt"))
                check(Aegis.ledger { h, s -> Native.appCancel(h, s, id, Aegis.now()) }.getString("result") == "already_exposed")
                // A chain imported before the freeze must not authorise recovery.
                check(Aegis.chainStore().put(chain(Aegis.now())) == null)
                earlier.copyTo(sealedFile, overwrite = true)
                check(redisplay().getString("decision") == "HOLD")
                check(Aegis.chainStore().reimported == null)
                check(Aegis.ledger { _, _ -> error("must never enter JNI") }.getString("decision") == "HOLD")
                pass("again")
            }
            "recover" -> {
                check(redisplay().getString("decision") == "HOLD")
                // The app's import path: while frozen it stores the snapshot,
                // and recover() records its spends.
                check(Aegis.importChain(chain(Aegis.now())) == null)
                unlock(Aegis.signer()) { signer ->
                    Aegis.recover(checkNotNull(signer))
                    check(redisplay().getString("result") == "show")
                    pass("recover")
                }
            }
            "final" -> {
                check(redisplay().getString("result") == "show")
                pass("final")
            }
            else -> error("Unknown step")
        }
    }
}
