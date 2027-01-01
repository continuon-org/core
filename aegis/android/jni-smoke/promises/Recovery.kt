package promises

import android.app.Notification
import android.app.PendingIntent
import android.content.Intent
import android.hardware.camera2.CameraCaptureSession
import android.hardware.camera2.CameraDevice
import android.media.ImageReader
import com.google.zxing.MultiFormatReader
import org.continuon.aegis.Aegis
import org.continuon.aegis.CameraScanner
import org.continuon.aegis.HoldReceiver
import org.continuon.aegis.KeyLost
import org.continuon.aegis.Reminders
import java.io.File
import java.security.Key
import java.security.cert.Certificate

// After something failed for a moment, the owner still has a way on (#851).
// These run the app's own HoldReceiver and CameraScanner. Storage fails at
// every step in turn, once or until the owner tries again.

private const val COUNT = "org.continuon.aegis.COUNT"
private const val REMIND = "org.continuon.aegis.REMIND"
private val ALICE = byteArrayOf(0, 20) + sha256("Alice".toByteArray()).copyOf(20)

private fun wants(ok: Boolean, what: () -> String) { if (!ok) throw AssertionError(what()) }

/** Android starts the app for [i], in a new process if [cold]. */
private fun receive(i: Intent, cold: Boolean, f: Fault? = null, step: Int = 0) {
    if (cold) Phone.stop()
    if (f != null) Disk.arm(f, step)
    HoldReceiver().onReceive(Phone.context, i)
}

private fun alarm(action: String) = Phone.alarms.due.entries.filter { it.key.intent.action == action }

/** An alarm goes off, so Android no longer has it. */
private fun ring(p: PendingIntent, cold: Boolean, f: Fault? = null, step: Int = 0) {
    Phone.alarms.due.remove(p)
    receive(p.intent, cold, f, step)
}

private fun held() = Aegis.view().getJSONArray("approvals").let { a -> (0 until a.length()).any { a.getJSONObject(it).getString("status") == "held" } }
private fun Notification.button() = actions.singleOrNull { it.title == "Cancel payment" }?.intent
private fun notes() = Phone.notifications.shown.values

/** A payment to a new payee, just put on hold as the screen does it. */
private class Hold {
    val m = Machine(emptySet())
    val id: String
    private val files: Map<File, ByteArray>
    private val keys: Map<String, Key>
    private val certs: Map<String, Certificate>
    private val real: Long
    private val booted: Long

    init {
        m.add("Alice", Address.of(ALICE), ALICE)
        m.sync()
        id = m.pay(ALICE, 40_000)!!.getString("txid")
        files = Phone.dir.walk().filter { it.isFile }.associateWith { it.readBytes() }
        keys = Keys.keys.toMap(); certs = Keys.certs.toMap()
        real = Clock.real; booted = Clock.booted
        announce()
    }

    private fun announce() {
        Reminders.notify(Phone.context, id)
        Reminders.scheduleAll(Phone.context)
        check(held() && notes().single().button() != null && alarm(COUNT).size == 1 && alarm(REMIND).size == 3)
    }

    /** That moment again, much faster than making it again. */
    fun again() {
        Phone.stop(); Disk.forget()
        Phone.dir.walk().filter { it.isFile }.toList().forEach { it.delete() }
        files.forEach { (f, b) -> f.writeBytes(b) }
        Keys.keys.clear(); Keys.keys += keys
        Keys.certs.clear(); Keys.certs += certs
        Clock.real = real
        Phone.reboot()
        Clock.booted = booted
        check(Phone.start())
        announce()
    }
}

/** [f] with a fault at each step it takes, in a new process and in one that already runs. */
private fun everyFault(f: Hold.(Boolean, Fault, Int) -> Unit) {
    val hold = Hold()
    for (cold in listOf(true, false)) for (kind in listOf(Fault.ONCE, Fault.LASTING)) {
        var n = 0
        do { hold.again(); hold.f(cold, kind, n); check(n++ < 200) { "there is no last step" } } while (Disk.hit)
        check(n > 1) { "nothing ever failed" }
    }
}

/** The next hourly alarm is set, at most an hour from now, and wakes the phone. */
private fun goesOn(whenever: String) {
    val (at, wakes) = alarm(COUNT).singleOrNull()?.value ?: throw AssertionError("no hourly alarm is left $whenever")
    val now = (Clock.real - Clock.booted) * 1000
    wants(at > now && at <= now + HOUR * 1000 && wakes) { "the hourly alarm is off $whenever" }
}

private fun hourly() {
    fun waited() = Aegis.view().getJSONArray("approvals").getJSONObject(0).getLong("waited")
    everyFault { cold, kind, n ->
        Clock.real += HOUR
        ring(alarm(COUNT).single().key, cold, kind, n)
        goesOn("after a failure at step $n ($kind, cold $cold)")
        // The next one saves the count: a restart right after it loses nothing.
        Disk.calm()
        Clock.real += HOUR
        ring(alarm(COUNT).single().key, cold)
        val before = waited()
        Phone.reboot(); Phone.restart()
        val after = waited()
        wants(before >= 2 * HOUR && after == before) { "a restart took $before s of waiting back to $after s" }
    }
    // The process dies.
    val hold = Hold()
    var n = 0
    do {
        hold.again()
        Clock.real += HOUR
        try { ring(alarm(COUNT).single().key, false, Fault.KILL, n) } catch (_: Killed) {}
        val died = Disk.dead
        goesOn("after the process died at step $n")
        check(n++ < 200) { "there is no last step" }
    } while (died)
    check(n > 1) { "it never died" }
}

private fun restarted() {
    val hold = Hold()
    for (kind in listOf(Fault.ONCE, Fault.LASTING)) {
        var n = 0
        do {
            hold.again(); Phone.reboot()
            receive(Intent(Intent.ACTION_BOOT_COMPLETED), true, kind, n)
            val failed = Disk.hit
            // The restart took the reminder away (issue 884, F-21).
            wants(failed || notes().singleOrNull()?.button() != null) { "no reminder with Cancel after a restart of the phone" }
            goesOn("after a restart of the phone that failed at step $n ($kind)")
            Disk.calm()
            Clock.real += HOUR
            ring(alarm(COUNT).single().key, true)
            wants(alarm(REMIND).any { it.key.intent.getStringExtra("txid") == hold.id }) { "no reminder is set again after a restart of the phone that failed at step $n ($kind)" }
            check(n++ < 200) { "there is no last step" }
        } while (failed)
        check(n > 1) { "nothing ever failed" }
    }
    // Android ends the process at any step of the start, and does not send this again.
    var n = 0
    do {
        hold.again(); Phone.reboot()
        try { receive(Intent(Intent.ACTION_BOOT_COMPLETED), true, Fault.KILL, n) } catch (_: Killed) {}
        val died = Disk.dead
        goesOn("after the process died at step $n of a start of the phone")
        check(n++ < 200) { "there is no last step" }
    } while (died)
    check(n > 1) { "it never died" }
}

/** Scheduled again, it stays where it is, and the next one comes a full hour after it. */
private fun steady() {
    Hold()
    val first = alarm(COUNT).single().value.first
    Clock.real = Clock.booted + first / 1000 - 1
    Reminders.scheduleAll(Phone.context)
    wants(alarm(COUNT).single().value.first == first) { "scheduling again moves the hourly alarm" }
    Clock.real += 1
    ring(alarm(COUNT).single().key, false)
    wants(alarm(COUNT).single().value.first == first + HOUR * 1000) { "the next hourly alarm is not an hour later" }
}

/** It ends as soon as nothing waits and nothing counts. */
private fun ends() {
    Machine(emptySet())
    receive(Intent(COUNT), true, Fault.LASTING)
    goesOn("while the state does not open")
    Disk.calm()
    ring(alarm(COUNT).single().key, true)
    wants(Phone.alarms.due.isEmpty()) { "an alarm goes on although nothing waits" }
}

private fun reminder() = everyFault { cold, kind, n ->
    val first = alarm(REMIND).minBy { it.value.first }.key
    Clock.real += HOUR
    Phone.notifications.shown.clear()
    ring(first, cold, kind, n)
    Disk.calm()
    if (notes().isEmpty()) {
        Clock.real += HOUR
        val now = alarm(REMIND).filter { it.value.first <= Aegis.uptime() * 1000 }
        wants(now.size == 1) { "a reminder that failed at step $n ($kind, cold $cold) does not come again" }
        ring(now.single().key, cold)
    }
    wants(notes().singleOrNull()?.button() != null) { "no reminder is shown" }
}

private fun cancel() = everyFault { cold, kind, n ->
    val here = "after a cancel failed at step $n ($kind, cold $cold)"
    val reminder = notes().single()
    receive(reminder.button()!!.intent, cold, kind, n)
    val left = notes().toList()
    Disk.calm()
    if (held()) {
        wants(reminder in left) { "the reminder is gone $here, and the payment is still on hold" }
        val said = left.singleOrNull { it.title == "Payment was not cancelled" }
        wants(said?.button() != null && said.tap != null) { "nothing says what to do $here" }
        // Nothing is frozen, so there is no file to restore.
        wants("restore" !in said!!.text.lowercase()) { "it tells the owner to restore a file $here: ${said.text}" }
    }
    // Pressed again, wherever a button is left.
    left.firstNotNullOfOrNull { it.button() }?.let { receive(it.intent, cold) }
    wants(!held() && Reminders.findApproval(id) == null) { "the payment is still on hold $here and a second press" }
    wants(notes().isEmpty()) { "a notification is left for a cancelled payment: ${notes().map { it.title }}" }
}

/** The button in the app, whose process has already opened the state. */
private fun cancelInApp() = everyFault { cold, kind, n ->
    val here = "after a cancel in the app failed at step $n ($kind, cold $cold)"
    val reminder = notes().single()
    if (cold) { Phone.stop(); check(Phone.start()) }
    Disk.arm(kind, n)
    val r = Reminders.cancelInApp(Phone.context, id)
    val left = notes().toList()
    Disk.calm()
    if (held()) {
        wants(left == listOf(reminder)) { "the reminder is gone $here, and the payment is still on hold" }
        wants("restore" !in r.getString("error").lowercase()) { "it tells the owner to restore a file $here: $r" }
    } else if (kind == Fault.ONCE) wants(left.isEmpty()) { "a notification is left for a cancelled payment $here" }
}

/** The records are gone while the Keystore does not answer. That looks like a new phone, and says nothing about the payment. */
private fun gone() {
    val hold = Hold()
    val ways = mapOf<String, (Intent) -> Unit>(
        "the notification" to { i -> receive(i, true, Fault.LASTING) },
        "the app" to { Phone.stop(); Disk.arm(Fault.LASTING, 0); Aegis.init(Phone.context); Reminders.cancelInApp(Phone.context, hold.id) },
    )
    for ((from, cancel) in ways) {
        hold.again()
        val button = notes().single().button()!!
        File(Phone.dir, "aegis.sealed").delete()
        cancel(button.intent)
        Disk.calm()
        wants(notes().any { it.button() != null }) { "a cancel from $from takes the reminder away although nobody knows about the payment" }
    }
}

/** A frozen phone says that its file must be restored, until the owner's recovery. */
private fun frozen() {
    val hold = Hold()
    fun says() = listOf(Aegis.view(), Reminders.cancelInApp(Phone.context, hold.id)).all { "restore" in it.getString("error").lowercase() }
    for (cold in listOf(false, true)) {
        hold.again()
        val file = File(Phone.dir, "aegis.sealed")
        val kept = file.readBytes()
        file.delete()
        if (cold) { Phone.stop(); Phone.start() }
        wants(says()) { "a phone without its records does not say what to do (cold $cold)" }
        file.writeBytes(kept)
        wants(says()) { "a frozen phone does not say what to do (cold $cold)" }
    }
}

/** A button that is still there although the payment is not on hold any more. */
private fun late() {
    val h = Hold()
    val button = notes().single().button()!!
    h.m.w.pass(27 * HOUR)
    check(h.m.release(h.id)!!.getString("result") == "show")
    receive(button.intent, true)
    val n = notes().single()
    wants(n.title == "Payment was not cancelled" && "already exposed" in n.text && n.button() == null) { "a released payment: ${n.title}: ${n.text}" }

    Hold()
    val again = notes().single().button()!!
    receive(again.intent, false)
    receive(again.intent, false)
    wants(notes().isEmpty()) { "a second press after a cancel says: ${notes().map { it.title }}" }
}

/** Receive does not take a damaged snapshot for a wallet without payments (issue 884, F-20). */
private fun damaged() {
    val m = Machine(emptySet())
    m.sync()
    check(Aegis.receive().getString("result") == "ok")
    File(Phone.dir, "chain.sealed").run { writeBytes(readBytes().also { it[it.size - 1] = (it.last() + 1).toByte() }) }
    Phone.stop(); check(Phone.start())
    val r = Aegis.receive()
    wants("Sync again" in r.optString("error") && !r.has("address")) { "Receive with a damaged snapshot: $r" }
    m.sync()
    wants(Aegis.receive().getString("result") == "ok") { "Receive does not work after a sync" }
}

/** A key that Android ended: it is still there, and no signature can begin with it. */
class DeadKey : java.security.PrivateKey {
    override fun getAlgorithm() = "EC"
    override fun getFormat() = null
    override fun getEncoded() = null
}

/** Java picks the provider by the key's class, so only this one is asked about a [DeadKey]. */
class DeadKeys : java.security.Provider("DeadKeys", "1", "Keys that Android ended") {
    init {
        put("Signature.SHA256withECDSA", Ended::class.java.name)
        put("Signature.SHA256withECDSA SupportedKeyClasses", DeadKey::class.java.name)
    }

    class Ended : java.security.SignatureSpi() {
        override fun engineInitSign(k: java.security.PrivateKey) = throw android.security.keystore.KeyPermanentlyInvalidatedException()
        override fun engineInitVerify(k: java.security.PublicKey) = throw java.security.InvalidKeyException()
        override fun engineUpdate(b: Byte) = error("no key")
        override fun engineUpdate(b: ByteArray, from: Int, n: Int) = error("no key")
        override fun engineSign() = error("no key")
        override fun engineVerify(s: ByteArray) = error("no key")
        @Deprecated("") override fun engineSetParameter(k: String, v: Any) = error("no key")
        @Deprecated("") override fun engineGetParameter(k: String) = error("no key")
    }
}

/** The screen lock was removed: Android ended the key, or deleted it (issue 884, F-09). */
private fun unlocked() {
    java.security.Security.addProvider(DeadKeys())
    val dead = DeadKey()
    val alias = "aegis.config.v1"
    fun says() = runCatching { Aegis.signer() }.exceptionOrNull()
    val hold = Hold()
    for (gone in listOf(false, true)) {
        hold.again()
        val cert = Keys.certs.getValue(alias)
        if (gone) { Keys.keys.remove(alias); Keys.certs.remove(alias) } else Keys.keys[alias] = dead
        wants(says() is KeyLost) { "a dead key (deleted $gone): ${says()}" }
        wants(Aegis.ready() && alias in Keys.keys != gone) { "a new key took its place, or the app stopped" }
        Phone.stop()
        wants(Phone.start() != gone) { "a start of the app (deleted $gone): ${Aegis.openError}" }
        if (gone) wants("screen lock" in Aegis.openError!!) { "it does not say why: ${Aegis.openError}" }
        Keys.certs[alias] = cert
    }
    // Before anything was saved, a new key does no harm.
    Phone.new()
    Aegis.signer()
    Keys.keys[alias] = dead
    wants(says() == null && Keys.keys[alias] !== dead) { "a phone without records: ${says()}" }
}

// ---------------------------------------------------------------- The camera

private class Scan {
    val cam = Phone.camera.also { it.opened.clear(); it.refuses = null }
    /** What is posted to the main thread, which runs it later. */
    val main = ArrayDeque<Runnable>()
    var said = 0
    val read = mutableListOf<String>()
    val view = android.view.TextureView().apply { surfaceTexture = android.graphics.SurfaceTexture() }
    val scanner = CameraScanner(Phone.context, view, main::addLast, { said++ }) { read += it }
    val devices = mutableListOf<CameraDevice>()

    init { ImageReader.all.clear(); scanner.start() }

    fun settle() { while (main.isNotEmpty()) main.removeFirst().run() }
    fun open(prepare: (CameraDevice) -> Unit = {}): CameraDevice = CameraDevice().also { prepare(it); devices += it; cam.opened.last().onOpened(it) }
    fun stream(s: CameraCaptureSession = CameraCaptureSession()) = s.also { devices.last().session!!.callback.onConfigured(it) }
}

private fun camera() {
    val gone = IllegalStateException("the camera is gone")
    val ways = mapOf<String, Scan.() -> Unit>(
        "an error" to { val d = open(); stream(); cam.opened.last().onError(d, 4) },
        "an error before it opened" to { cam.opened.last().onError(CameraDevice().also { devices += it }, 1) },
        "another app taking it" to { val d = open(); stream(); cam.opened.last().onDisconnected(d) },
        "a refused session" to { open().session!!.callback.onConfigureFailed(CameraCaptureSession()) },
        "a session that throws" to { open { it.refuses = gone } },
        "a stream that throws" to { open(); stream(CameraCaptureSession().apply { refuses = gone }) },
        "a preview that went away" to { view.surfaceTexture = null; open(); view.surfaceTexture = android.graphics.SurfaceTexture() },
    )
    for ((name, way) in ways) Scan().run {
        way()
        settle()
        wants(said == 1) { "the screen hears of $name $said times" }
        wants(devices.all { it.closed } && ImageReader.all.all { it.closed }) { "something stays open after $name" }
        // "Start again".
        scanner.start()
        wants(cam.opened.size == 2) { "Start again does not open the camera after $name" }
        // What is left of the first run changes nothing.
        cam.opened.first().run { onError(devices.first(), 4); onDisconnected(devices.first()) }
        settle()
        open()
        wants(stream().streams && said == 1 && !devices.last().closed) { "no picture after $name" }
    }
    // The camera is switched off for all apps, so opening it throws.
    Scan().run {
        scanner.stop(); settle()
        cam.refuses = gone
        scanner.start(); settle()
        wants(said == 1) { "the screen does not hear that the camera cannot open" }
        cam.refuses = null
        scanner.start(); open()
        wants(stream().streams && said == 1) { "no picture after the camera could not open" }
    }
    // The failure is on its way when the screen closes, or when the owner has already started again.
    Scan().run { cam.opened.last().onError(open(), 4); scanner.stop(); settle(); wants(said == 0) { "a closed screen hears of a failure" } }
    Scan().run {
        cam.opened.last().onError(open(), 4); scanner.start(); settle(); open()
        wants(said == 0 && stream().streams) { "an old failure ends the new run" }
    }
    // Start again while a frame is being read: the code in front of the camera still counts.
    MultiFormatReader.shown = "the same code"
    Scan().run {
        open(); stream()
        MultiFormatReader.meanwhile = { scanner.start() }
        ImageReader.all.last().show(); settle()
        open(); stream()
        repeat(3) { ImageReader.all.last().show() }; settle()
        wants(read == listOf("the same code")) { "a code that stays in front of the camera is read ${read.size} times after Start again" }
    }
    // The new run reads while the old one still does: each with a reader of its own.
    MultiFormatReader.shared = false
    Scan().run {
        open(); stream()
        MultiFormatReader.meanwhile = { scanner.start(); open(); stream(); ImageReader.all.last().show() }
        ImageReader.all.last().show()
        wants(!MultiFormatReader.shared) { "two runs read with one reader" }
    }
    MultiFormatReader.shown = null
    // The camera opens on its own thread, just when the screen closes. Often, because only some rounds meet.
    Scan().run {
        repeat(5_000) {
            scanner.start()
            val d = CameraDevice(); val s = CameraCaptureSession()
            val at = java.util.concurrent.CyclicBarrier(2)
            val t = Thread { at.await(); cam.opened.last().onOpened(d); d.session?.callback?.onConfigured(s) }.apply { start() }
            at.await()
            scanner.stop()
            t.join()
            settle()
            wants(d.closed && !s.streams) { "the camera stays open after the screen closed (round $it)" }
            cam.opened.clear(); ImageReader.all.clear()
        }
    }
    // Start again while it works.
    Scan().run { val d = open(); stream(); scanner.start(); wants(d.closed) { "the first camera stays open" }; open(); wants(stream().streams) { "no picture" } }
}

fun recovery(): Boolean {
    var ok = true
    val all = listOf("hourly alarm" to ::hourly, "after a restart of the phone" to ::restarted, "the hourly alarm comes each hour" to ::steady, "the hourly alarm ends" to ::ends, "reminder" to ::reminder, "cancel from the notification" to ::cancel, "cancel in the app" to ::cancelInApp, "a cancel without records" to ::gone, "a frozen phone" to ::frozen, "a late cancel" to ::late, "a damaged snapshot" to ::damaged, "the screen lock removed" to ::unlocked, "camera" to ::camera)
    for ((name, test) in all) {
        val began = System.nanoTime()
        val e = try { test(); null } catch (e: Throwable) { e }
        Disk.calm()
        println("Recovery, $name (${(System.nanoTime() - began) / 1_000_000_000} s): " + (e?.let { ok = false; it.stackTraceToString().take(1500) } ?: "ok"))
    }
    return ok
}
