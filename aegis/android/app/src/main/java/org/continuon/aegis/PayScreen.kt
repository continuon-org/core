package org.continuon.aegis

import org.json.JSONArray
import org.json.JSONObject

// Create a payment on the phone (phone-verifier.md §3.5). Rust builds the PSBT;
// it then goes to the same summary, Confirm and hold as a scanned one.

/** An enrolled address to pay, [shown] as Rust writes the payee's name, and the amount a scanned request asked for.
 * [amount] and [rate] keep what the owner typed, for Back. */
private class Pay(val payee: String, val shown: String, val script: String, val address: String, val sats: String?) {
    var amount = sats?.toString() ?: ""
    var rate = ""
}

internal fun MainActivity.pay(): Unit = page {
    title("Create a payment")
    val v = Aegis.view()
    if (v.optString("result") == "error") {
        text("HOLD. Aegis could not read its state: ${v.optString("error")}", color = Ui.RED)
        return@page
    }
    text("The phone builds the payment and your signer signs it. The computer takes no part.")
    button("Scan a payment request") {
        go {
            scan(MainActivity.Purpose.Text { s ->
                val r = Aegis.payRequest(s)
                if (r.optString("result") != "ok") replace { refusedRequest(errorText(r)) }
                else {
                    val to = Pay(r.getString("payee"), r.getString("shown"), r.getString("script"), r.getString("address"), if (r.isNull("sats")) null else r.getString("sats"))
                    replace { amount(to) }
                }
            })
        }
    }
    gap()
    text("Or choose a payee", bold = true)
    val p = v.getJSONArray("payees")
    var any = false
    for (i in 0 until p.length()) {
        val e = p.getJSONObject(i)
        val a = e.getJSONArray("addresses")
        for (j in 0 until a.length()) {
            val x = a.getJSONObject(j)
            if (!x.getBoolean("usable") || x.isNull("address")) continue
            any = true
            text(x.getString("address"), mono = true, size = 13f)
            val to = Pay(e.getString("name"), e.getString("shown"), x.getString("script"), x.getString("address"), null)
            // One name can have several addresses. Focusing the button
            // alone must still identify which one it selects.
            val label = "Pay ${to.shown}"
            button(label) { go { amount(to) } }.contentDescription =
                addressDescription("$label. Enrolled address", to.address)
        }
    }
    if (!any) text("Your payee book has no address to pay. Add a payee first, in the payee book.")
}

private fun MainActivity.refusedRequest(why: String): Unit = page {
    title("Cannot pay this request")
    text(why, color = Ui.RED)
}

private fun MainActivity.amount(to: Pay): Unit = page {
    title("Pay ${to.shown}")
    text(to.address, mono = true, bold = true, addressLabel = "Pay ${to.shown}. Enrolled address")
    if (to.sats != null) text("The request asks for ${Ui.sats(to.sats)}. Check that this is what you mean to pay.", color = Ui.AMBER)
    val sats = edit("Amount in sats", to.amount, number = true)
    val rate = edit("Fee rate in sat/vB", to.rate)
    text("Aegis does not estimate fees yet. Look up the current rate. Your fee cap applies to whatever you enter.", size = 13f)
    button("Build the payment") {
        to.amount = sats.text.toString()
        to.rate = rate.text.toString()
        val n = sats.text.toString().trim().toLongOrNull()
        if (n == null || n <= 0) return@button toast("Enter a whole, positive amount in sats.")
        build(
            JSONObject().put("payee", to.payee).put("script", to.script).put("sats", n)
                .put("fee_rate", plainDigits(rate.text.toString().trim())).put("use_committed", false).put("again", false)
        )
    }
}

private fun MainActivity.build(ask: JSONObject): Unit = synced(Aegis.Need.CHECK, false) {
    val r = Aegis.build(ask)
    when (r.optString("result")) {
        "ok" -> go { summary(unhex(r.getString("psbt")), r.getJSONObject("intended").toString()) }
        "already" -> go { already(ask, r) }
        else -> go { notBuilt(ask, r) }
    }
}

private fun JSONObject.with(k: String) = JSONObject(toString()).put(k, true)

/** §3.5: an approval in force already pays this payee, or this address, this amount. */
private fun MainActivity.already(ask: JSONObject, r: JSONObject): Unit = page {
    val payments = r.getJSONArray("payments")
    val all = (0 until payments.length()).map { payments.getJSONObject(it) }
    val same = all.any { it.getBoolean("same") }
    val sent = all.any { it.getBoolean("same") && !it.isNull("seen") && !it.getBoolean("replaced") }
    // Another payment took the coins of every one that is this payment.
    val lost = same && all.all { !it.getBoolean("same") || it.getBoolean("replaced") }
    title((if (all.all { it.isNull("confirmed_at") }) "Your wallet already sent" else "You already approved") + if (same) " this payment" else " a payment like this one")
    val then = when {
        sent -> "Do not pay it again, unless you mean to pay twice."
        lost -> "It did not go through: another payment took its coins. This one pays a second time only if the block with that other payment is undone."
        same -> "If it never reached the network, continue with it instead of paying twice."
        else -> "If that payment reached the network, this one pays a second time."
    }
    text("${r.getString("shown")}, ${Ui.sats(ask.getString("sats"))}. $then", color = Ui.AMBER)
    earlier(payments)
    more(r.getInt("more"))
    for (i in 0 until payments.length()) {
        val p = payments.getJSONObject(i)
        // Any other payment stays under Payments and holds, which shows it.
        if (p.getBoolean("signable") && p.getBoolean("same")) button("Show the signing QR from ${Ui.time(p.getLong("confirmed_at"))} again") { reshow(p.getString("txid")) }
    }
    button("Payments and holds") { go { approvals() } }
    gap()
    button(if (same) "Pay a second time" else "Make the payment I entered") { build(ask.with("again")) }
}

private fun MainActivity.notBuilt(ask: JSONObject, r: JSONObject): Unit = page {
    title("No payment was built")
    text(errorText(r), color = Ui.RED)
    val held = r.optJSONArray("held_by") ?: return@page
    if (held.length() == 0) return@page
    gap()
    text("Coins are held back for:", bold = true)
    earlier(held)
    text("A payment you released keeps its coins held back even if it was never sent. You can use those coins here. Then this payment and the one they were for cannot both go through: whichever confirms first cancels the other.")
    button("Use those coins too") { build(ask.with("use_committed")) }
}

internal fun Ui.earlier(payments: JSONArray) {
    for (i in 0 until payments.length()) {
        val p = payments.getJSONObject(i)
        val paid = p.getJSONArray("brief")
        if (paid.length() == 0) text("A transfer to yourself", bold = true)
        brief(paid)
        val fee = if (p.isNull("fee")) "" else "Fee ${Ui.sats(p.getString("fee"))}, "
        text(if (p.isNull("confirmed_at")) "Not approved on this phone" else "$fee${if (p.getString("status") == "held") "on hold" else "released"}, confirmed by you ${Ui.time(p.getLong("confirmed_at"))}")
        if (!p.isNull("seen")) text(p.getString("seen"))
    }
}

/** The payees a payment was approved for, with address and amount. */
internal fun Ui.brief(paid: JSONArray?) {
    for (j in 0 until (paid?.length() ?: 0)) {
        val b = paid!!.getJSONObject(j)
        text("${b.getString("name")}: ${Ui.sats(b.getString("sats"))}", bold = true)
        text(b.getString("address"), mono = true, size = 13f)
    }
}

/** The payments in force that this one would cancel, on its summary. */
internal fun Ui.conflicts(s: JSONObject) {
    val c = s.optJSONArray("conflicts") ?: return
    if (c.length() == 0) return
    text("This payment spends the same coins as an earlier one. Only one of them can go through:", bold = true, color = Ui.AMBER)
    earlier(c)
    more(s.optInt("conflicts_more"))
}
