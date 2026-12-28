@file:Suppress("PackageDirectoryMismatch", "UNUSED_PARAMETER")

package android.app

import android.content.Context
import android.content.Intent
import android.graphics.drawable.Icon

// Android's alarms and notifications, as far as Reminders.kt uses them. They
// belong to the system, so they outlive the app's process, but not a restart
// of the phone. [Recovery] reads them and presses the buttons.

/** One is the same as another if its request code and all of its intent but the extras are, whoever asks for it. */
class PendingIntent private constructor(private val code: Int, private val kind: String, val intent: Intent) {
    private val key get() = listOf(code, kind, intent.action, intent.data?.toString())
    override fun equals(other: Any?) = other is PendingIntent && key == other.key
    override fun hashCode() = key.hashCode()

    companion object {
        const val FLAG_IMMUTABLE = 1
        const val FLAG_UPDATE_CURRENT = 2
        @JvmStatic fun getBroadcast(c: Context, code: Int, i: Intent, flags: Int) = PendingIntent(code, "broadcast", i)
        @JvmStatic fun getActivity(c: Context, code: Int, i: Intent, flags: Int) = PendingIntent(code, "activity", i)
    }
}

class AlarmManager {
    /** When each is due, in milliseconds since the phone started, and whether it wakes the phone. */
    val due = LinkedHashMap<PendingIntent, Pair<Long, Boolean>>()

    fun setAndAllowWhileIdle(type: Int, at: Long, p: PendingIntent) {
        due.remove(p)
        due[p] = at to (type == ELAPSED_REALTIME_WAKEUP)
    }

    fun cancel(p: PendingIntent) { due.remove(p) }

    companion object {
        const val ELAPSED_REALTIME_WAKEUP = 2
        const val ELAPSED_REALTIME = 3
    }
}

class NotificationChannel(val id: String, name: CharSequence, val importance: Int)

class NotificationManager {
    val shown = LinkedHashMap<Pair<String, Int>, Notification>()
    private val channels = HashMap<String, NotificationChannel>()

    fun areNotificationsEnabled() = true
    fun createNotificationChannel(c: NotificationChannel) { channels[c.id] = c }
    fun getNotificationChannel(id: String): NotificationChannel? = channels[id]
    fun cancel(tag: String, id: Int) { shown.remove(tag to id) }
    fun notify(tag: String, id: Int, n: Notification) {
        // Android drops it without a word.
        if (n.channel in channels) shown[tag to id] = n
    }

    companion object {
        const val IMPORTANCE_NONE = 0
        const val IMPORTANCE_HIGH = 4
    }
}

class Notification private constructor(val channel: String) {
    var title = ""
        private set
    var text = ""
        private set
    var tap: PendingIntent? = null
        private set
    val actions = mutableListOf<Action>()

    class Action(val title: String, val intent: PendingIntent) {
        class Builder(icon: Icon?, private val title: CharSequence, private val intent: PendingIntent) {
            fun build() = Action(title.toString(), intent)
        }
    }

    class BigTextStyle {
        var text = ""
        fun bigText(t: CharSequence) = apply { text = t.toString() }
    }

    class Builder(c: Context, channel: String) {
        private val n = Notification(channel)
        fun setSmallIcon(i: Int) = this
        fun setContentTitle(t: CharSequence) = apply { n.title = t.toString() }
        fun setContentText(t: CharSequence) = this
        fun setStyle(s: BigTextStyle) = apply { n.text = s.text }
        fun setContentIntent(p: PendingIntent) = apply { n.tap = p }
        fun addAction(a: Action) = apply { n.actions += a }
        fun setVisibility(v: Int) = this
        fun build() = n
    }

    companion object { const val VISIBILITY_PRIVATE = 0 }
}
