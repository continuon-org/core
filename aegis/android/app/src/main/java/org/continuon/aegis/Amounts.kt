package org.continuon.aegis

import java.math.BigInteger
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import java.util.TimeZone
import org.json.JSONObject

/** An amount in sats and BTC, written the same way on every phone. A language
 * that groups with points would show 50.000 sats next to 0.00050000 BTC. */
fun satsText(v: Long): String = satsText(v.toBigInteger())

/** [v] is the amount as Rust wrote it, read with `getString`: a made-up one can
 * be past a Long, and `getLong` would show a smaller amount without a word. */
fun satsText(v: String): String = v.toBigIntegerOrNull()?.let(::satsText) ?: "$v sats"

private fun satsText(v: BigInteger): String {
    val n = v.abs()
    val (btc, rest) = n.divideAndRemainder(100_000_000.toBigInteger())
    val sign = if (v.signum() < 0) "-" else ""
    return String.format(Locale.ROOT, "%s%,d sats (%s%d.%08d BTC)", sign, n, sign, btc, rest)
}

/** Whether a phone can show the Unix time [unix] as a date: up to the year 9999.
 * Later ones become a date in 1969. */
fun isDate(unix: Long) = unix in 0..253_402_300_799

/** The day and time of [unix], with the year if it is not the one of [now]:
 * a wait that ends in a year must not look like one that ends tomorrow. */
fun dayText(unix: Long, now: Long): String {
    fun at(t: Long, format: String) = SimpleDateFormat(format, Locale.getDefault()).format(Date(t * 1000))
    // Around the end of summer time one hour comes twice, so name the zone then.
    val zone = TimeZone.getDefault()
    val named = if (zone.getOffset(unix * 1000) == zone.getOffset(now * 1000)) "" else " z"
    return at(unix, (if (at(unix, "yyyy") == at(now, "yyyy")) "EEE d MMM HH:mm" else "EEE d MMM yyyy HH:mm") + named)
}

/** What was typed, with the digits of any script as 0 to 9, which Rust reads. */
fun plainDigits(typed: String): String = typed.map {
    val d = Character.digit(it, 10)
    if (d in 0..9) '0' + d else if (it == '\u066B') '.' else it
}.joinToString("")

/** An input amount that only the wallet's own data states. A refused payment
 * that an earlier version saved does not say, and it still has to open. */
fun claimed(input: JSONObject) = !input.isNull("sats") && !input.optBoolean("verified", true)

/** The time above this line is the owner's approval, not a Bitcoin confirmation.
 * A release survives an interrupted signing session. A block seen earlier may
 * have been reorganised out, so report the observation in the past tense (§5.2). */
internal fun approvalText(p: JSONObject): String = when (p.getString("status")) {
    "released" -> if (p.isNull("seen")) {
        "Released for signing. It may already be signed or sent. Check before paying again: a new payment could pay twice."
    } else "Released for signing."
    "voided" -> "Aegis saw another transaction spend one of these coins with at least 6 confirmations."
    "mined", "on_chain" -> {
        val observation = if (p.getString("status") == "mined") {
            "Aegis saw this payment with at least 6 confirmations."
        } else "Aegis saw this payment in a block."
        if (p.optBoolean("exposed")) observation else "$observation It was signed another way. Payments to others still count towards your limits."
    }
    else -> "Payment status unavailable. Check before paying again."
}
