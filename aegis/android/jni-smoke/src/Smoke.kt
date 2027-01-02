import org.continuon.aegis.Native
import org.continuon.aegis.PickedFile
import org.continuon.aegis.approvalText
import org.continuon.aegis.claimed
import org.continuon.aegis.dayText
import org.continuon.aegis.isDate
import org.continuon.aegis.satsText
import org.json.JSONObject
import java.io.ByteArrayInputStream
import java.io.File
import java.io.InputStream

fun hex(b: ByteArray) = b.joinToString("") { "%02x".format(it.toInt() and 0xff) }
fun unhex(s: String) = ByteArray(s.length / 2) { s.substring(2 * it, 2 * it + 2).toInt(16).toByte() }
fun check(c: Boolean, m: String) { if (!c) { println("FAIL: $m"); System.exit(1) } else println("ok: $m") }

class Mem(var allow: Boolean, val boom: Boolean = false) : Native.Sink {
    var last: Triple<ByteArray, Boolean, ByteArray>? = null
    override fun write(config: ByteArray, configChanged: Boolean, ledger: ByteArray): Boolean {
        if (boom) throw RuntimeException("disk on fire")
        if (configChanged && !allow) return false
        last = Triple(config, configChanged, ledger); return true
    }
}

/** BIP 84's test account. */
const val MAINNET = "wpkh([73c5da0a/84h/0h/0h]zpub6rFR7y4Q2AijBEqTUquhVz398htDFrtymD9xYYfG1m4wAcvPhXNfE3EfH1r1ADqtfSdVCToUG868RvUUkgDKf31mGDtKsAYz2oz2AGutZYs)"

/** A picked file is read up to a limit, and a PSBT over 4 MiB is refused in each form (F-29 of #686). */
fun fileSmoke(psbt: ByteArray) {
    val endless = object : InputStream() {
        var given = 0L
        override fun read(): Int { given++; return 0 }
        override fun read(b: ByteArray, off: Int, len: Int): Int { given += len; return len }
    }
    check(PickedFile.read(endless) == null && endless.given == 8L * 1024 * 1024 + 3, "an endless file is refused after 8 MiB (${endless.given} bytes read)")
    // A stream may give fewer bytes than asked.
    val slow = object : InputStream() {
        val from = ByteArrayInputStream(psbt)
        override fun read() = from.read()
        override fun read(b: ByteArray, off: Int, len: Int) = from.read(b, off, minOf(len, 7))
    }
    check(PickedFile.read(slow).contentEquals(psbt), "a file is read whole")
    check(PickedFile.read(ByteArrayInputStream(psbt), psbt.size) != null && PickedFile.read(ByteArrayInputStream(psbt), psbt.size - 1) == null, "the limit counts every byte")
    val base64 = java.util.Base64.getEncoder().encodeToString(psbt)
    for (b in listOf(psbt, base64.toByteArray(), "$base64\n".toByteArray(), hex(psbt).toByteArray())) {
        check(PickedFile.psbt(b).contentEquals(psbt), "a PSBT file of ${b.size} bytes")
    }
    check(PickedFile.psbt("hello".toByteArray()) == null, "another file is not a PSBT")
    val magic = "70736274ff"
    val most = unhex(magic) + ByteArray(4 * 1024 * 1024 - 5)
    check(PickedFile.psbt(most).contentEquals(most) && PickedFile.psbt(most + 0) == null, "a binary PSBT of 4 MiB is the largest")
    check(!PickedFile.tooLarge(most) && PickedFile.tooLarge(most + 0) && !PickedFile.tooLarge(ByteArray(most.size + 1)), "one byte more is too large, not another kind of file")
}

/** Each window needs guardWindow for itself, so the app makes one only in the
 * two classes that call it (F-14 of #686). */
fun windowSmoke() {
    val makes = Regex("""\b(Activity|\w*Dialog|PopupWindow|PopupMenu|Presentation|Spinner)\(|\.addView\([^)]*WindowManager|\bToast\.""")
    val files = File(System.getProperty("aegis.app")).walk().filter { it.extension == "kt" }.toList()
    check(files.size > 20, "the app's ${files.size} files")
    val windows = files.flatMap { f -> f.readLines().filter { makes.containsMatchIn(it) && !it.contains("GuardedDialog(this,") }.map { f to it.trim() } }
    check(windows.map { it.first.name }.sorted() == listOf("GuardedDialog.kt", "MainActivity.kt"), "windows: ${windows.map { it.second }}")
    for ((f, line) in windows) check(f.readText().contains(if (line.contains("AlertDialog")) "guardWindow(checkNotNull(window))" else "guardWindow(window)"), "${f.name} guards its window")
    // What the guards do, and where the app must use them.
    for ((name, parts) in mapOf(
        "GuardedDialog.kt" to listOf("w.setFlags(WindowManager.LayoutParams.FLAG_SECURE, WindowManager.LayoutParams.FLAG_SECURE)", "w.setHideOverlayWindows(true)", "= guard.pass(ev)"),
        "MainActivity.kt" to listOf("= guard.pass(ev)", ".use { PickedFile.read(it) }"),
        "SummaryView.kt" to listOf(".any { claimed(", "if (claimed(n)) \" (not checked)\""),
    )) {
        val text = files.single { it.name == name }.readText()
        for (p in parts) check(text.contains(p), "$name has $p")
    }
}

fun main() {
    // The same on every phone: German groups digits with points, Arabic has its own.
    val locale = java.util.Locale.getDefault()
    for (tag in listOf("en-US", "de-DE", "ar-EG")) {
        java.util.Locale.setDefault(java.util.Locale.forLanguageTag(tag))
        check(satsText(123_456_789) == "123,456,789 sats (1.23456789 BTC)", "an amount in $tag: ${satsText(123_456_789)}")
        check(satsText("18446744073709551615") == "18,446,744,073,709,551,615 sats (184467440737.09551615 BTC)", "an amount past a Long in $tag: ${satsText("18446744073709551615")}")
        check(satsText(-50_000) == "-50,000 sats (-0.00050000 BTC)", "a negative amount in $tag: ${satsText(-50_000)}")
    }
    java.util.Locale.setDefault(locale)
    check(isDate(0) && isDate(253_402_300_799) && !isDate(253_402_300_800) && !isDate(Long.MAX_VALUE) && !isDate(-1), "what is a date")
    // 28 December 2026, noon, and 366 days later: "Wed 29 Dec" would look like tomorrow.
    val zone = java.util.TimeZone.getDefault()
    java.util.Locale.setDefault(java.util.Locale.US)
    java.util.TimeZone.setDefault(java.util.TimeZone.getTimeZone("UTC"))
    check(dayText(1_798_459_200, 1_798_459_200) == "Mon 28 Dec 12:00", "a day of this year")
    check(dayText(1_830_081_600, 1_798_459_200) == "Wed 29 Dec 2027 12:00", "a day of another year: ${dayText(1_830_081_600, 1_798_459_200)}")
    java.util.TimeZone.setDefault(zone)
    java.util.Locale.setDefault(locale)
    // An input as the summary has it now, and as a refused payment has it that a
    // version before "verified" saved.
    for ((input, want) in listOf(
        """{"outpoint":"a:0","sats":5,"verified":false}""" to true,
        """{"outpoint":"a:0","sats":5,"verified":true}""" to false,
        """{"outpoint":"a:0","sats":null,"verified":false}""" to false,
        """{"outpoint":"a:0","sats":5}""" to false,
    )) check(claimed(JSONObject(input)) == want, "only the wallet states the amount of $input: $want")
    approvalTextSmoke()
    check(JSONObject(Native.selfTest()).getBoolean("ok"), "selfTest")
    val psbt = unhex("70736274ff0100750200000001268171371edff285e937adeea4b37b78000c0566cbb3ad64641713ca42171bf60000000000feffffff02d3dff505000000001976a914d0c59903c5bac2868760e90fd521a4665aa7652088ac00e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787b32e1300000100fda5010100000000010289a3c71eab4d20e0371bbba4cc698fa295c9463afa2e397f8533ccb62f9567e50100000017160014be18d152a9b012039daf3da7de4f53349eecb985ffffffff86f8aa43a71dff1448893a530a7237ef6b4608bbb2dd2d0171e63aec6a4890b40100000017160014fe3e9ef1a745e974d902c4355943abcb34bd5353ffffffff0200c2eb0b000000001976a91485cff1097fd9e008bb34af709c62197b38978a4888ac72fef84e2c00000017a914339725ba21efd62ac753a9bcd067d6c7a6a39d05870247304402202712be22e0270f394f568311dc7ca9a68970b8025fdd3b240229f07f8a5f3a240220018b38d7dcd314e734c9276bd6fb40f673325bc4baa144c800d2f2f02db2765c012103d2e15674941bad4a996372cb87e1856d3652606d98562fe39c5e9e7e413f210502483045022100d12b852d85dcd961d2f5f4ab660654df6eedcc794c0c33ce5cc309ffb5fce58d022067338a8e0e1725c197fb1a88af59f51e44e4255b20167c8684031c05d1f2592a01210223b72beef0965d10be0778efecd61fcac6f79a4ea169393380734464f84f2ab300000000000000")
    fileSmoke(psbt)
    windowSmoke()
    // UR round trip through the Rust encoder and scanner.
    val enc = Native.urEncoderNew(psbt, 60)
    val sc = Native.scannerNew()
    var done: JSONObject? = null
    for (i in 0 until 200) {
        val r = JSONObject(Native.scannerReceive(sc, Native.urEncoderNext(enc)))
        if (r.getString("state") == "complete") { done = r; break }
    }
    Native.urEncoderFree(enc); Native.scannerFree(sc)
    check(done != null && done.getString("kind") == "psbt" && done.getString("hex") == hex(psbt), "UR animated round trip")
    val frames = org.json.JSONArray(Native.bbqrFrames(psbt, true, 100))
    val sc2 = Native.scannerNew()
    var last = JSONObject()
    for (i in 0 until frames.length()) last = JSONObject(Native.scannerReceive(sc2, frames.getString(i)))
    Native.scannerFree(sc2)
    check(frames.length() > 1 && last.getString("hex") == hex(psbt), "BBQr round trip (${frames.length()} frames)")
    val sc3 = Native.scannerNew()
    check(JSONObject(Native.scannerReceive(sc3, "not a qr payload")).getString("state") == "error", "bad frame is an error")
    Native.scannerFree(sc3)
    check(JSONObject(Native.scannerReceive(0L, "UR:CRYPTO-PSBT/X")).getString("state") == "error", "closed scanner is an error")
    check(JSONObject(Native.appView(0L, 1_800_000_000, "")).getString("result") == "error", "closed app handle is an error")
    check(Native.urEncoderNew(ByteArray(4 * 1024 * 1024), 250) == 0L, "PSBT over the transport limit gives no encoder")

    val h = Native.appOpen(null, null, 1_000, "one")
    check(h != 0L, "appOpen fresh")
    val desc = "wpkh([73c5da0a/84h/1h/0h]tpubDC8msFGeGuwnKG9Upg7DM2b4DaRqg3CUZa5g8v2SRQ6K4NSkxUgd7HsL2XVWbVm39yBA4LAxysQAm397zwQSQoQgewGiYZqrA9DsP4zbQ1M)"
    val noAuth = Mem(false)
    check(JSONObject(Native.appEnroll(h, noAuth, desc, "regtest", 1_800_000_000)).getString("result") == "error", "enroll refused without auth")
    val auth = Mem(true)
    check(JSONObject(Native.appEnroll(h, auth, MAINNET, "mainnet", 1_800_000_000)).getString("result") == "error" && auth.last == null, "mainnet refused")
    check(JSONObject(Native.appEnroll(h, auth, desc, "regtest", 1_800_000_000)).getString("result") == "ok", "enroll with auth")
    check(auth.last!!.second, "config flagged changed")
    val chain = """{"tip":200,"mtp":1800000000,"synced_at":1800000000,"began":{"boot":"one","uptime":1000},"highest_used":{"external":null,"internal":null},"used":[],"utxos":[],"confirmations":[],"txs":[]}"""
    fun proves(now: Long, c: String = chain) = JSONObject(Native.appRecover(h, auth, c, now)).getString("result") == "ok"
    check(proves(1_800_000_000) && proves(1_800_003_600) && !proves(1_800_003_601), "fresh chain boundary")
    check(!proves(1_800_000_000, chain.replace("\"one\"", "\"two\"")) && !proves(1_800_000_000, "{}"), "nor does another start of the phone or incomplete data recover")
    // The core says what to store, and from a small part of it how old it is.
    val kept = JSONObject(Native.chainStore(chain, 1_800_000_000, "two", 7))
    check(kept.getString("result") == "ok" && JSONObject(kept.getString("chain")).getJSONObject("began").toString() == """{"boot":"two","uptime":7}""", "what is stored: $kept")
    for (bad in listOf("{}", "[]", "nonsense")) check(JSONObject(Native.chainStore(bad, 1_800_000_000, "one", 7)).getString("result") == "error" && Native.chainHead(bad) == "", "nothing is stored for $bad")
    check(JSONObject(Native.chainStore(chain, 1_799_999_999, "one", 7)).getString("error") == "synced_at is in the future", "nor a sync of tomorrow")
    fun status(now: Long, uptime: Long, head: String = Native.chainHead(chain)) = JSONObject(Native.appChainStatus(h, head, now, uptime))
    val half = status(1_800_000_000, 2_800)
    check(!half.getBoolean("check") && half.getBoolean("date") && !half.getBoolean("release") && half.getString("summary") == "Tip 200, synced 30 min ago", "half an hour old: $half")
    check(!status(1_800_000_000, 1_000, "").getBoolean("check"), "no snapshot is not a new one")
    // F-02: a link's own text is neither shown nor saved.
    val link = "bitcoin:bcrt1qw508d6qejxtdg4y5r3zarvary0c5xw7kygt080?x=12345678"
    val read = JSONObject(Native.appReadPayee(h, link, "scanned"))
    check(read.getString("address") == "bcrt1qw508d6qejxtdg4y5r3zarvary0c5xw7kygt080" && read.getString("last") == "7kygt080", "a scanned link reads as its address: $read")
    check(JSONObject(Native.appReadPayee(h, link, "typed")).getString("result") == "error", "a typed link is refused")
    check(JSONObject(Native.appAddPayee(h, auth, "Alice", link, "scanned", "24", 1_800_000_000, chain)).getString("result") == "error", "a link is not saved")
    check(JSONObject(Native.appAddPayee(h, auth, "Alice\nBob", read.getString("address"), "scanned", "24", 1_800_000_000, chain)).getString("result") == "error", "a name with a line break is refused")
    val r = JSONObject(Native.appAddPayee(h, Mem(true, boom = true), "Alice", "bcrt1qw508d6qejxtdg4y5r3zarvary0c5xw7kygt080", "scanned", "24", 1_800_000_000, chain))
    check(r.getString("result") == "error", "throwing sink is an error, no crash: $r")
    val added = JSONObject(Native.appAddPayee(h, auth, "Alice", "bcrt1qw508d6qejxtdg4y5r3zarvary0c5xw7kygt080", "scanned", "24", 1_800_000_000, chain))
    check(added.getString("result") == "ok", "add payee: $added")
    val v = JSONObject(Native.appView(h, 1_800_000_000, ""))
    check(v.getJSONArray("payees").length() == 1, "view shows payee")
    val c = JSONObject(Native.appCheck(h, psbt, chain, 1_800_000_000, ""))
    check(c.getString("decision") != "MATCH", "foreign PSBT does not MATCH: ${c.getString("decision")}")
    check(JSONObject(Native.appConfirm(h, Mem(false), psbt, chain, 1_800_000_000, "", "MATCH")).getString("result") == "refused", "confirm refused")
    check(JSONObject(Native.appCancel(h, Mem(false), "00".repeat(32), 1_800_000_000)).getString("result") == "error", "cancel unknown")
    check(JSONObject(Native.appCheck(h, psbt, "{bad json", 1_800_000_000, "")).getString("decision") == "HOLD", "bad chain JSON holds")
    check(JSONObject(Native.appRelease(h, noAuth, "00".repeat(32), chain, 1_800_000_000)).getString("decision") == "HOLD", "unknown release holds")
    check(JSONObject(Native.appReview(h, "00".repeat(32), chain, 1_800_000_000)).getString("decision") == "HOLD", "no summary of an unknown hold")
    check(JSONObject(Native.appObserve(h, noAuth, chain, 1_800_000_000)).getString("result") == "ok", "observe")
    check(JSONObject(Native.appRedisplay(h, noAuth, "00".repeat(32), chain, 1_800_000_000)).getString("decision") == "HOLD", "unknown redisplay holds")
    check(JSONObject(Native.appCheckSigned(h, noAuth, "00".repeat(32), psbt, "", 1_800_000_000)).getString("decision") == "HOLD", "signed return for unknown txid holds")
    val rule = """{"kind":"payment_cap","value":100000}"""
    check(!Native.appLoosens(h, rule, 1_800_000_000, chain) && Native.appLoosens(h, """{"kind":"payment_cap","value":2000000000000}""", 1_800_000_000, chain), "which change is a loosening")
    check(!Native.appLoosens(0L, rule, 1_800_000_000, chain), "no answer from a closed app")
    check(JSONObject(Native.appSetRule(h, noAuth, rule, 1_800_000_000, chain)).getString("result") == "error", "rule change refused without auth")
    check(JSONObject(Native.appSetRule(h, auth, rule, 1_800_000_000, chain)).getString("result") == "ok", "rule change with auth")
    check(JSONObject(Native.appSetRule(h, auth, "{\"kind\":\"nope\"}", 1_800_000_000, chain)).getString("result") == "error", "unknown rule is an error")
    // A clock before 1970 decides nothing, and stops neither the home screen nor a cancel (#686, F-23).
    val unset = "The phone clock is not set."
    val at = 1_800_000_000L
    // The largest number that Rust has is past a Long, and arrives whole (F-11).
    val most = "18446744073709551615"
    val loose = JSONObject(Native.appSetRule(h, auth, """{"kind":"payment_cap","value":$most}""", at, chain))
    check(loose.getBoolean("waits") && loose.getLong("effective_at") > at, "a loosening waits: $loose")
    val waiting = JSONObject(Native.appView(h, at, Native.chainHead(chain))).getJSONArray("pending").getJSONObject(0)
    check(waiting.getJSONObject("setting").getString("value") == most, "a number past a Long arrives whole: $waiting")
    val later = Native.chainHead(chain.replace("1800000000", "${at + 10 * 86_400}"))
    check(JSONObject(Native.appView(h, at + 10 * 86_400, later)).getJSONArray("pending").length() == 1, "the running time counts too")
    for (t in listOf(-1L, Long.MIN_VALUE, 0L, 86_400L)) {
        check(JSONObject(Native.appView(h, t, later)).getJSONArray("pending").length() == 1, "a loosening still waits at clock $t")
        check(JSONObject(Native.appCheck(h, psbt, chain, t, "")).toString() == """{"decision":"HOLD","findings":["$unset"]}""", "no check at clock $t")
        check(JSONObject(Native.appConfirm(h, auth, psbt, chain, t, "", "MATCH")).getString("error") == unset, "no confirm at clock $t")
        check(JSONObject(Native.appRelease(h, auth, "00".repeat(32), chain, t)).getString("error") == unset, "no release at clock $t")
        check(JSONObject(Native.appAddPayee(h, auth, "Bob", "bcrt1qw508d6qejxtdg4y5r3zarvary0c5xw7kygt080", "scanned", "24", t, chain)).getString("error") == unset, "no payee at clock $t")
        check(JSONObject(Native.appSetRule(h, auth, rule, t, chain)).getString("error") == unset, "no rule at clock $t")
        check(Native.appLoosens(h, rule, t, chain) && !proves(t) && listOf(Native.appChainStatus(h, "", t, 1_000), Native.chainStore(chain, t, "one", 1_000)).all { JSONObject(it).getString("error") == unset }, "nothing is fresh at clock $t")
        val f = JSONObject(Native.appBackupFrame(h, auth, desc, t))
        check(f.getString("state") == "error" && f.getString("error") == unset, "no backup check at clock $t")
        val id = "00".repeat(32)
        val trezor = Native.trezorNew()
        for ((what, answer) in listOf(
            "appEnroll" to Native.appEnroll(h, auth, desc, "regtest", t),
            "appRedisplay" to Native.appRedisplay(h, auth, id, chain, t),
            "appRecover" to Native.appRecover(h, auth, chain, t),
            "appObserve" to Native.appObserve(h, auth, chain, t),
            "appReceive" to Native.appReceive(h, auth, chain, t),
            "appExposure" to Native.appExposure(h, chain, t),
            "appBuild" to Native.appBuild(h, "{}", chain, t),
            "trezorSign" to Native.trezorSign(trezor, h, auth, id, chain, t),
            "trezorSave" to Native.trezorSave(trezor, h, auth, t),
        )) check(JSONObject(answer).getString("error") == unset, "$what refuses clock $t")
        Native.trezorFree(trezor)
        for (answer in listOf(Native.appReview(h, id, chain, t), Native.appCheckSigned(h, auth, id, psbt, chain, t)))
            check(JSONObject(answer).getJSONArray("findings").getString(0) == unset, "no review of a payment at clock $t")
        check(JSONObject(Native.appRemovePayee(h, auth, "Nobody", t)).getString("error") != unset, "removing a payee reads no clock")
        check(JSONObject(Native.appCancel(h, auth, "00".repeat(32), t)).getString("error") != unset, "a cancel reads no clock")
    }
    // Hours that wrapped to 25 hours, to no time at all and to 24 hours (F-11), and too few.
    for (t in listOf("5124095576030456", "2562047788015216", "99999999999999999999", "2562047788015215", "23", "0", "", "-24", "24.5"))
        check(JSONObject(Native.appAddPayee(h, auth, "Bob", "bcrt1qw508d6qejxtdg4y5r3zarvary0c5xw7kygt080", "scanned", t, at, chain)).getString("error").contains("cooling-off period"), "no cooling-off of $t hours")
    val back = JSONObject(Native.appSetRule(h, auth, rule, at, chain))
    check(back.getString("result") == "ok" && !back.getBoolean("waits"), "the loosening is taken back at once: $back")
    // The Receive screen: works without a sync, and each call takes the next address.
    check(JSONObject(Native.appReceive(h, Mem(false, boom = true), "", 1_800_000_000)).getString("result") == "error", "an unsaved receive address is an error")
    val first = JSONObject(Native.appReceive(h, auth, "", 1_800_000_000))
    check(first.getString("address") == "bcrt1q6rz28mcfaxtmd6v789l9rrlrusdprr9pz3cppk" && !first.isNull("sync_note"), "receive before a sync")
    check(JSONObject(Native.appReceive(h, auth, chain, 1_800_000_000)).getInt("index") == 1, "the next receive address")
    check(JSONObject(Native.appReceive(h, auth, "{bad json", 1_800_000_000)).getString("result") == "error", "bad chain JSON gives no address")
    // Payments created on the phone.
    check(JSONObject(Native.appPayRequest(h, "bitcoin:nonsense")).getString("result") == "error", "a bad payment request is an error")
    check(JSONObject(Native.appBuild(h, "{}", chain, 1_800_000_000)).getString("result") == "error", "an empty payment is not built")
    val move = """{"move":"0014751e76e8199196d454941c45d1b3a323f1433bd6","fee_rate":"2","use_committed":false}"""
    check(JSONObject(Native.appBuild(h, move, chain, 1_800_000_000)).getString("error").contains("Sync the chain"), "no move without a history")
    // Exposed keys: only with the wallet's history, which this chain data lacks.
    check(JSONObject(Native.appExposure(h, chain, 1_800_000_000)).getString("error").contains("Sync the chain"), "no exposed-keys view without a history")
    // The backup check and the recovery card.
    val scanned = JSONObject(Native.appEnrollFrame(h, desc))
    check(scanned.getString("state") == "complete" && scanned.getJSONArray("descriptors").length() == 1, "account scan")
    check(JSONObject(Native.appBackupReset(h)).getString("result") == "ok", "backup reset")
    check(JSONObject(Native.appBackupFrame(h, auth, "abandon abandon about", 1_800_000_000)).getString("state") == "error", "words are refused")
    val b = JSONObject(Native.appBackupFrame(h, Mem(false), desc, 1_800_000_000))
    check(b.getString("state") == "complete" && b.getBoolean("passed") && b.getBoolean("saved"), "backup check passes without auth")
    check(JSONObject(Native.appView(h, 1_800_000_000, "")).getJSONObject("backup").getBoolean("passed"), "view shows the backup check")
    check(JSONObject(Native.appRecoveryCard(h)).getString("card").contains("Master fingerprint: 73c5da0a"), "recovery card")
    // The running timer: a payee is cooling off, so its count is saved without an unlock.
    check(Native.appTick(h, 5_000) && !Native.appTick(h, -1) && !Native.appTick(0, 5_000), "the timer moves on")
    check(JSONObject(Native.appSaveTimer(h, auth)).getBoolean("saved") && JSONObject(String(auth.last!!.third)).getJSONObject("timer").getLong("count") == 4_000L, "the timer is saved")
    Native.appFree(h)
    val h2 = Native.appOpen(auth.last!!.first, auth.last!!.third, 5_000, "one")
    check(h2 != 0L && JSONObject(Native.appView(h2, 1_800_000_000, "")).getJSONArray("payees").length() == 1, "reopen from written bytes")
    check(JSONObject(Native.appRemovePayee(h2, noAuth, "Alice", 1_800_000_000)).getString("result") == "error", "remove payee refused without auth")
    check(JSONObject(Native.appRemovePayee(h2, auth, "Alice", 1_800_000_000)).getString("result") == "ok", "remove payee with auth")
    check(JSONObject(Native.appView(h2, 1_800_000_000, "")).getJSONArray("payees").length() == 0, "view shows payee removed")
    Native.appFree(h2)
    for (t in listOf(-1L, Long.MIN_VALUE)) {
        check(Native.appOpen(auth.last!!.first, auth.last!!.third, t, "one") == 0L && Native.lastError().contains("running time"), "a running time of $t is refused")
    }
    check(Native.appOpen("{\"v\":9}".toByteArray(), null, 1_000, "one") == 0L && Native.lastError().isNotEmpty(), "bad config refused: ${Native.lastError()}")
    trezorSmoke()
    syncSmoke()
    println("ALL OK")
}

/** Use the same view fields as Payments and holds, including an absent sync. */
fun approvalTextSmoke() {
    fun label(status: String, exposed: Boolean, seen: Any = JSONObject.NULL) =
        approvalText(JSONObject().put("status", status).put("exposed", exposed).put("seen", seen))
    val unknown = label("released", true)
    check("may already be signed or sent" in unknown && "pay twice" in unknown && "confirmed" !in unknown,
        "an interrupted release neither proves sending nor makes a fresh payment safe")
    check(label("released", true, "Pending") == "Released for signing.", "leave the observation to the sync text")
    val early = label("on_chain", false)
    check("signed another way" in early && "in a block" in early && "6 confirmations" !in early,
        "a payment seen even after cancelling a hold need not be six deep")
    check("signed another way" in label("mined", false), "retain the separate signer warning after six confirmations")
    check("signed another way" !in label("mined", true) && "6 confirmations" in label("mined", true),
        "a released payment reached six confirmations")
    check("another transaction" in label("voided", true), "a conflicting spend is not this payment")
    check("unavailable" in label("unknown", false), "a new status must not default to released")
}
