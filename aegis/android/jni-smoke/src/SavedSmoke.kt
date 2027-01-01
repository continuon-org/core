import android.content.ContextWrapper
import org.continuon.aegis.Aegis
import org.continuon.aegis.ChainStore
import org.continuon.aegis.Native
import org.continuon.aegis.Ui
import org.continuon.aegis.Vault
import org.continuon.aegis.refused
import org.json.JSONObject
import java.io.File

// Files that older versions of the app saved, in the app's own code (#725).
// Where they come from, and what the Rust tests do with the rest of them:
// crates/aegis-jni/tests/data/saved/README.md. Every set holds the same: a
// payment of 50,000 sats to a stranger, with 47,919 back and a fee of 2,081,
// refused at 1,799,996,400.

/** Aegis runs in [dir] already. */
fun savedSmoke(dir: File) {
    val sets = File(System.getProperty("aegis.saved")).listFiles { f -> f.isDirectory }!!.sortedBy { it.name }
    check(sets.size >= 6, "the files of ${sets.size} versions")
    // The phone has been on since the story of the files began, 30 days.
    val (boot, uptime) = Aegis.boot to Aegis.uptime
    Aegis.boot = { "boot" }
    Aegis.uptime = { 100 + 30 * 86_400L }
    val phone = object : ContextWrapper(null) {
        override fun getFilesDir(): File = dir
    }
    val vault = Vault(phone)
    val evidence = File(dir, "evidence")
    for ((i, set) in sets.withIndex()) {
        val refused = File(set, "refused.json").readText()
        // Until the third version a record was plain JSON on several lines.
        val name = "1799996400-tampering." + if (i < 2) "json" else "sealed"
        File(evidence, name).writeBytes(if (i < 2) JSONObject(refused).toString(2).toByteArray() else vault.sealFile("aegis evidence v1", refused.toByteArray()))
        check(name in Aegis.records(), "${set.name}: the record is listed")
        val ui = Ui()
        var offered: JSONObject? = null
        ui.refused(name, checkNotNull(Aegis.record(name)) { "${set.name}: the record opens" }) { offered = it.getJSONObject("report") }
        val said = ui.said.joinToString("\n")
        for (part in listOf("at 1799996400: sign of tampering", "Unknown recipient bc1q ", "Network: mainnet",
            "UNKNOWN RECIPIENT: 50,000 sats (0.00050000 BTC)", "Change: 47,919 sats", "Fee: 2081 sats", "\ntxid ")) {
            check(said.contains(part), "${set.name}: a refused payment says \"${part.trim()}\"")
        }
        // Both inputs carry their whole earlier transaction, and an old record does not say so.
        check(!said.contains("could not check"), "${set.name}: and casts no doubt on its amounts")
        // The report came with the third version.
        check((offered?.has("default") == true) == (i >= 2) && said.contains("No report to share") == (i < 2), "${set.name}: its report")
        File(evidence, name).delete()

        // A refused result of the signer is kept too. The sets have one since the eighth.
        val returned = File(set, "returned.json").takeIf { it.exists() }?.readText()
        check((returned != null) == (i >= 7), "${set.name}: has a refused result of the signer")
        if (returned != null) {
            val kept = "1799996400-signed-return.sealed"
            File(evidence, kept).writeBytes(vault.sealFile("aegis evidence v1", returned.toByteArray()))
            val it = Ui()
            it.refused(kept, checkNotNull(Aegis.record(kept)) { "${set.name}: the refused result opens" }) {}
            val findings = JSONObject(returned).getJSONObject("summary").getJSONArray("findings")
            check(findings.length() > 0 && findings.getString(0) in it.said && it.said.any { s -> s.startsWith("txid ") }, "${set.name}: and says why")
            File(evidence, kept).delete()
        }

        // The first version sealed its snapshot differently, and today's app asks for a new sync.
        if (i == 0) continue
        // The snapshot: one from before unconfirmed payments were recorded has no such field.
        val chain = File(set, "chain.json").readText()
        val store = File(dir, set.name).apply { mkdirs() }
        File(store, "chain.sealed").writeBytes(vault.sealFile("aegis chain v2", chain.toByteArray()))
        val c = ChainStore(object : ContextWrapper(null) {
            override fun getFilesDir(): File = store
        }, vault)
        check(c.get() == chain && JSONObject(c.head()!!).getInt("tip") == 200, "${set.name}: the chain snapshot opens")
        // The first file opened is the one that counts until the app stores another.
        val first = File(store, "chain.sealed").readBytes()
        File(store, "chain.sealed").writeBytes(vault.sealFile("aegis chain v2", chain.toByteArray()))
        check(c.get() == null && c.unreadable, "${set.name}: another file put in its place does not open")
        File(store, "chain.sealed").writeBytes(first)
        check(c.get() == chain, "${set.name}: the first one still does")
        // Before #717 it did not hold how long the phone had been on, so it may be over a day old.
        // Before #884 it did not hold the times of the blocks, which the limits need.
        val app = Native.appOpen(File(set, "config.json").readBytes(), File(set, "ledger.json").readBytes(), Aegis.uptime(), Aegis.boot())
        val age = JSONObject(Native.appChainStatus(app, c.head()!!, 1_800_000_000, Aegis.uptime()))
        Native.appFree(app)
        val aged = i >= 8
        check(age.getBoolean("date") == aged && !age.getBoolean("check"), "${set.name}: and has its age: $age")
        check(age.getString("summary") == (if (aged) "Tip 200, synced 60 min ago" else "Chain data out of date. Sync again."), "${set.name}: and says it")
        // What the app adds when it stores a sync is in the newest set too.
        if (set == sets.last()) {
            check(c.put(JSONObject(chain).put("synced_at", 1_700_000_000).toString()) == null, "${set.name}: the snapshot can be stored again")
            check(JSONObject(c.get()!!).keySet() == JSONObject(chain).keySet(), "${set.name}: the app stores the same fields. If not, add a set")
        }
    }
    Aegis.boot = boot
    Aegis.uptime = uptime
}
