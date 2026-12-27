package org.continuon.aegis

import java.math.BigInteger
import java.util.Locale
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

/** An input amount that only the wallet's own data states. A refused payment
 * that an earlier version saved does not say, and it still has to open. */
fun claimed(input: JSONObject) = !input.isNull("sats") && !input.optBoolean("verified", true)
