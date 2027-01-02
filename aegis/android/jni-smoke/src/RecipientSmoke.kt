import org.continuon.aegis.Ui
import org.continuon.aegis.paid
import org.json.JSONObject

/** Synthetic display fields only, not addresses for the checker to parse.
 * Similar-looking groups, a repeated name and a payment request's label
 * must not change which output carries the enrolled name. */
fun recipientSmoke() {
    val summary = JSONObject("""{
        "network":"regtest", "inputs":[], "outputs":[
            {"role":"payee","name":"Jo","sats":10,"address_grouped":"1Abc 1234 5678"},
            {"role":"unknown","label":"Jo","sats":20,"address_grouped":"1Abc 1235 5678"},
            {"role":"payee","name":"Jo","sats":30,"address_grouped":"1abc 1234 5678"},
            {"role":"payee","name":"Jo","sats":40,"address_grouped":null}
        ]
    }""")
    val ui = Ui()
    ui.paid(summary)
    check(ui.said.take(9) == listOf(
        "Network: regtest",
        "Pay Jo: 10 sats (0.00000010 BTC)\nEnrolled address at time of check:", "1Abc 1234 5678",
        "UNKNOWN RECIPIENT: 20 sats (0.00000020 BTC)", "1Abc 1235 5678",
        "Pay Jo: 30 sats (0.00000030 BTC)\nEnrolled address at time of check:", "1abc 1234 5678",
        "UNKNOWN RECIPIENT: 40 sats (0.00000040 BTC)", "(no address)",
    ), "each output shows its own status, amount and full address in order")
    check(ui.descriptions == listOf(
        "Pay Jo: 10 sats (0.00000010 BTC). Enrolled address at time of check. 1 capital A b c, 1 2 3 4, 5 6 7 8",
        "UNKNOWN RECIPIENT: 20 sats (0.00000020 BTC). 1 capital A b c, 1 2 3 5, 5 6 7 8",
        "Pay Jo: 30 sats (0.00000030 BTC). Enrolled address at time of check. 1 a b c, 1 2 3 4, 5 6 7 8",
    ), "focus descriptions distinguish the whole addresses, including case")
}
