package org.continuon.aegis

import android.app.AlarmManager
import android.app.Notification
import android.app.NotificationChannel
import android.app.NotificationManager
import android.app.PendingIntent
import android.net.Uri
import android.content.BroadcastReceiver
import android.content.Context
import android.content.Intent
import org.json.JSONObject

/**
 * Timed-hold reminders (§5.6): when the hold starts, about an hour later, and
 * a few hours before release. Each repeats the payee name, the full address
 * in groups of four and the amount, with a Cancel payment button that needs
 * no unlock. Alarms are rescheduled from the sealed ledger after a reboot or
 * an app update, so the reminders survive both; the hold itself lives in the
 * ledger and the release check, not in these alarms.
 *
 * They run on the time since the phone started, as the wait does (§3.1), so
 * setting the phone clock moves none of them. That time starts over with the
 * phone, so an hourly alarm saves how much of it has been counted.
 */
object Reminders {
    internal const val CHANNEL = "holds"
    const val ACTION_REMIND = "org.continuon.aegis.REMIND"
    const val ACTION_CANCEL = "org.continuon.aegis.CANCEL"
    const val ACTION_COUNT = "org.continuon.aegis.COUNT"
    const val EXTRA_TXID = "txid"
    private const val HOUR = 3600L
    /** The slot of a reminder that could not be shown when it was due, after those of [scheduleAll]. */
    private const val RETRY = 3
    /** No phone runs for ten years. A later time could pass a Long, and would then fire at once. */
    private const val FAR = 10 * 365 * 24 * HOUR
    // Notifications are told apart by their tag (the full txid), never a hash.
    const val NOTIFICATION = 1
    /** That a cancel failed, next to the reminder, which stays as it is. */
    private const val FAILED = 2

    // The intent data carries the full txid, so PendingIntents for different
    // payments never match each other, whatever their request codes.
    private fun key(txid: String, slot: String): Uri = Uri.fromParts("aegis-hold", txid, slot)

    /** Whether Android shows this app's reminders: the permission, the app's
     * own switch, and the switch of the reminders' channel once it exists. */
    fun on(context: Context): Boolean {
        val nm = context.getSystemService(NotificationManager::class.java)!!
        return nm.areNotificationsEnabled() && nm.getNotificationChannel(CHANNEL)?.importance != NotificationManager.IMPORTANCE_NONE
    }

    /** Schedule every reminder still ahead for every held payment, and the
     * next save of the count. Called whenever something begins to wait. If the
     * state cannot be read now, something may still be waiting in it, so the
     * hourly alarm goes on and tries again. */
    fun scheduleAll(context: Context) {
        val view = read(context) ?: return scheduleCount(context, true)
        val approvals = view.getJSONArray("approvals")
        if (view.isNull("timer")) alarms(context).cancel(count(context)) else scheduleCount(context, view.getString("timer") == "wait")
        for (i in 0 until approvals.length()) {
            val a = approvals.getJSONObject(i)
            // The core says when. Without a hold that can be read there are none.
            val times = a.getJSONArray("reminders")
            for (n in 0 until times.length()) if (!times.isNull(n)) schedule(context, a.getString("txid"), n, times.getLong(n))
        }
    }

    /** After a restart of the phone or an update of the app, which take the notifications away. */
    fun started(context: Context) {
        // First: a restart of the phone has ended every alarm, and nothing that fails here may end them.
        scheduleCount(context, true)
        scheduleAll(context)
        val view = read(context) ?: return
        val approvals = view.getJSONArray("approvals")
        for (i in 0 until approvals.length()) post(context, view, approvals.getJSONObject(i).getString("txid"))
    }

    /** The state as the screens see it, or null if it cannot be read now. */
    private fun read(context: Context): JSONObject? =
        if (Aegis.init(context)) Aegis.view().takeIf { it.has("approvals") } else null

    /** The same for a payment that was on hold. Without an account the state knows none: a phone
     * whose records are gone looks new while its Keystore does not answer. */
    private fun readHolds(context: Context): JSONObject? = read(context)?.takeUnless { it.isNull("enroll") }

    /** On the next full hour of the phone's running time, so that scheduling it
     * again never puts it off. Only a wait of a day or so wakes the phone for it. */
    internal fun scheduleCount(context: Context, wake: Boolean) = alarms(context).setAndAllowWhileIdle(
        if (wake) AlarmManager.ELAPSED_REALTIME_WAKEUP else AlarmManager.ELAPSED_REALTIME,
        (Aegis.uptime() / HOUR + 1) * HOUR * 1000, count(context),
    )

    private fun alarms(context: Context) = context.getSystemService(AlarmManager::class.java)!!

    private fun count(context: Context) = PendingIntent.getBroadcast(
        context, 0, Intent(context, HoldReceiver::class.java).setAction(ACTION_COUNT),
        PendingIntent.FLAG_IMMUTABLE or PendingIntent.FLAG_UPDATE_CURRENT,
    )

    /** Remind of [txid] in [secs] seconds. Each slot [n] is an alarm of its own. */
    private fun schedule(context: Context, txid: String, n: Int, secs: Long) {
        val pi = PendingIntent.getBroadcast(
            context,
            n,
            Intent(context, HoldReceiver::class.java).setAction(ACTION_REMIND).setData(key(txid, "remind$n"))
                .putExtra(EXTRA_TXID, txid),
            PendingIntent.FLAG_IMMUTABLE or PendingIntent.FLAG_UPDATE_CURRENT,
        )
        // Inexact is enough for "about an hour"; it needs no exact-alarm permission.
        alarms(context).setAndAllowWhileIdle(AlarmManager.ELAPSED_REALTIME_WAKEUP, (Aegis.uptime() + minOf(secs, FAR)) * 1000, pi)
    }

    /** An alarm's reminder. If the state cannot be read now, it comes an hour later. */
    fun remind(context: Context, txid: String) {
        val view = read(context) ?: return schedule(context, txid, RETRY, HOUR)
        post(context, view, txid)
    }

    /** Post the reminder for a held payment now (also called at Confirm). */
    fun notify(context: Context, txid: String) {
        read(context)?.let { post(context, it, txid) }
    }

    private fun post(context: Context, view: JSONObject, txid: String) {
        val a = approval(view, txid) ?: return
        if (a.getString("status") != "held") return
        val nm = context.getSystemService(NotificationManager::class.java)!!
        nm.createNotificationChannel(NotificationChannel(CHANNEL, "Held payments", NotificationManager.IMPORTANCE_HIGH))
        val brief = a.optJSONArray("brief")
        val lines = StringBuilder()
        if (brief != null) for (i in 0 until brief.length()) {
            val b = brief.getJSONObject(i)
            lines.append("${b.getString("name")}: ${b.getString("sats")} sats to ${b.getString("address")}\n")
        }
        lines.append("On hold until at least ${Ui.time(a.getLong("release_at"))}. Scammers often push for urgent payments. If anyone is rushing you, cancel.")
        val n = Notification.Builder(context, CHANNEL)
            .setSmallIcon(android.R.drawable.ic_lock_idle_alarm)
            .setContentTitle("Payment on hold")
            .setStyle(Notification.BigTextStyle().bigText(lines))
            .setContentText(lines.lineSequence().firstOrNull() ?: "")
            .setContentIntent(open(context))
            .addAction(cancelButton(context, txid))
            .setVisibility(Notification.VISIBILITY_PRIVATE)
            .build()
        nm.notify(txid, NOTIFICATION, n)
    }

    private fun open(context: Context): PendingIntent = PendingIntent.getActivity(
        context, 0, Intent(context, MainActivity::class.java), PendingIntent.FLAG_IMMUTABLE,
    )

    private fun cancelButton(context: Context, txid: String): Notification.Action {
        val cancel = PendingIntent.getBroadcast(
            context,
            0,
            Intent(context, HoldReceiver::class.java).setAction(ACTION_CANCEL).setData(key(txid, "cancel"))
                .putExtra(EXTRA_TXID, txid),
            PendingIntent.FLAG_IMMUTABLE or PendingIntent.FLAG_UPDATE_CURRENT,
        )
        return Notification.Action.Builder(null as android.graphics.drawable.Icon?, "Cancel payment", cancel).build()
    }

    /** The button on a reminder. Cancelling only makes things safer, so it
     * needs no unlock (§5.6). Nothing with the button goes away until the
     * payment is known not to be on hold any more. */
    fun cancel(context: Context, txid: String) {
        val r = if (Aegis.init(context)) Aegis.ledger { h, s -> Native.appCancel(h, s, txid, Aegis.now()) } else JSONObject()
        if (r.optString("result") == "ok") return dismiss(context, txid)
        // The state now decides, not that answer: a save can land although it
        // was reported as failed. A cancelled payment is not listed.
        val view = readHolds(context)
        val a = view?.let { approval(it, txid) }
        val held = view == null || a?.getString("status") == "held"
        if (!held) dismiss(context, txid)
        if (view != null && a == null) return
        val why = r.optString("error").ifEmpty { Aegis.openError ?: "Aegis could not read its records" }.trimEnd('.') + "."
        val message = if (held) "$why\nTap Cancel payment to try again, or cancel it in Aegis. Nothing goes to your signer without your unlock." else why
        val warning = Notification.Builder(context, CHANNEL)
            .setSmallIcon(android.R.drawable.ic_dialog_alert)
            .setContentTitle("Payment was not cancelled")
            .setContentText(message)
            .setStyle(Notification.BigTextStyle().bigText(message))
            .setContentIntent(open(context))
            .setVisibility(Notification.VISIBILITY_PRIVATE)
        if (held) warning.addAction(cancelButton(context, txid))
        context.getSystemService(NotificationManager::class.java)!!.notify(txid, FAILED, warning.build())
    }

    /** The button in the app. As above, the state decides whether the hold is gone. */
    fun cancelInApp(context: Context, txid: String): JSONObject {
        val r = Aegis.ledger { h, s -> Native.appCancel(h, s, txid, Aegis.now()) }
        val view = if (r.optString("result") == "ok") null else readHolds(context) ?: return r
        if (view == null || approval(view, txid)?.getString("status") != "held") dismiss(context, txid)
        return r
    }

    /** Remove the hold notifications once the payment is no longer held. */
    fun dismiss(context: Context, txid: String) {
        val nm = context.getSystemService(NotificationManager::class.java) ?: return
        nm.cancel(txid, NOTIFICATION)
        nm.cancel(txid, FAILED)
    }

    fun findApproval(txid: String): JSONObject? = approval(Aegis.view(), txid)

    private fun approval(view: JSONObject, txid: String): JSONObject? {
        val approvals = view.optJSONArray("approvals") ?: return null
        return (0 until approvals.length()).map { approvals.getJSONObject(it) }.firstOrNull { it.getString("txid") == txid }
    }
}

/** Reminder alarms, the notification's Cancel button, and reboot rescheduling. */
class HoldReceiver : BroadcastReceiver() {
    override fun onReceive(context: Context, intent: Intent) {
        val txid = intent.getStringExtra(Reminders.EXTRA_TXID)
        when (intent.action) {
            Reminders.ACTION_REMIND -> if (txid != null) Reminders.remind(context, txid)
            Reminders.ACTION_COUNT -> {
                // The next alarm first, so that nothing that fails here ends them.
                Reminders.scheduleCount(context, true)
                // A failed save is tried again in an hour. It only makes a wait longer.
                if (Aegis.init(context)) Aegis.saveTimer()
                Reminders.scheduleAll(context)
            }
            Reminders.ACTION_CANCEL -> if (txid != null) Reminders.cancel(context, txid)
            Intent.ACTION_BOOT_COMPLETED, Intent.ACTION_MY_PACKAGE_REPLACED -> Reminders.started(context)
        }
    }
}
