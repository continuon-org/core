//! What an honest owner meets with an honest computer and signer: approved
//! payments that stay signable, and no false alarm (issue 884, F-06, F-11, F-14,
//! F-15, F-24, F-26 and F-27). The debits and indices are worked out by hand.

use aegis_check::address::Network;
use aegis_check::psbt::{decode, DecodeResult};
use aegis_check::rules::{OutPoint, PerChain, TxOut};
use aegis_check::signed::unsigned_tx;
use aegis_check::state::{Method, Setting, Status};
use aegis_check::tx::{self, Tx, TxIn};
use aegis_jni::app::{parse_descriptor, App, Sink};
use aegis_jni::codec::{chain_parse, hex, txid_display, unhex, ChainInput};
use serde_json::{json, Value};

const NOW: u64 = 1_800_000_000;
const DAY: u64 = 86_400;
const DESCRIPTOR: &str = "wpkh([73c5da0a/84h/1h/0h]tpubDC8msFGeGuwnKG9Upg7DM2b4DaRqg3CUZa5g8v2SRQ6K4NSkxUgd7HsL2XVWbVm39yBA4LAxysQAm397zwQSQoQgewGiYZqrA9DsP4zbQ1M/<0;1>/*)";
const ALICE: &str = "bcrt1qw508d6qejxtdg4y5r3zarvary0c5xw7kygt080";
const ALICE_SCRIPT: &str = "0014751e76e8199196d454941c45d1b3a323f1433bd6";
const BOB: &str = "bcrt1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3qzf4jry";
const BOB_SCRIPT: &str = "00201863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262";

struct Yes;
impl Sink for Yes {
    fn write(&mut self, _: &[u8], _: bool, _: &[u8]) -> Result<(), String> {
        Ok(())
    }
}

/// Build an unsigned PSBT v0 spending external `0/ext_idx` (funded with
/// `1,000,000` sats) to `payee_script` (`pay` sats) with `2,000` sats fee and
/// `998,000 - pay` sats change to internal `1/chg_idx`.
fn make_psbt(ext_idx: u32, chg_idx: u32, payee_script: &str, pay: u64, sequence: u32, locktime: u32) -> (Vec<u8>, Tx) {
    let e = parse_descriptor(DESCRIPTOR, Network::Regtest).unwrap();
    let in_key = e.derive(aegis_check::rules::Chain::External, ext_idx).unwrap();
    let chg_key = e.derive(aegis_check::rules::Chain::Internal, chg_idx).unwrap();
    let funding = Tx {
        version: 2,
        inputs: vec![TxIn {
            prevout: OutPoint { txid: [ext_idx as u8 + 1; 32], vout: 0 },
            script_sig: vec![],
            sequence: 0xffff_fffd,
            witness: vec![],
        }],
        outputs: vec![TxOut { value: 1_000_000, script: in_key.script.clone() }],
        locktime: 0,
    };
    let unsigned = Tx {
        version: 2,
        inputs: vec![TxIn {
            prevout: OutPoint { txid: funding.txid(), vout: 0 },
            script_sig: vec![],
            sequence,
            witness: vec![],
        }],
        outputs: vec![
            TxOut { value: pay, script: unhex(payee_script).unwrap() },
            TxOut { value: 998_000 - pay, script: chg_key.script.clone() },
        ],
        locktime,
    };
    let rec = |out: &mut Vec<u8>, k: &[u8], v: &[u8]| {
        tx::write_var_bytes(out, k);
        tx::write_var_bytes(out, v);
    };
    let origin = |k: &aegis_check::rules::DerivedKey| {
        let mut v = k.origin.fingerprint.to_vec();
        for s in &k.origin.path {
            v.extend_from_slice(&s.to_le_bytes());
        }
        v
    };
    let mut out = b"psbt\xff".to_vec();
    rec(&mut out, &[0x00], &unsigned.serialize_no_witness());
    out.push(0);
    rec(&mut out, &[0x00], &funding.serialize_no_witness());
    let mut wu = Vec::new();
    tx::write_txout(&mut wu, &funding.outputs[0]);
    rec(&mut out, &[0x01], &wu);
    rec(&mut out, &[&[0x06][..], &in_key.origin.key].concat(), &origin(&in_key));
    out.push(0);
    out.push(0);
    rec(&mut out, &[&[0x02][..], &chg_key.origin.key].concat(), &origin(&chg_key));
    out.push(0);
    (out, funding)
}

/// Receive addresses `0/ext` and `0/1` hold 1,000,000 sats each, in blocks since
/// block 199. The newest block is `tip`, and the last sync was at `synced`.
fn chain_at(now: u64, synced: u64, tip: u64, ext: u32, funds: &[&Tx]) -> ChainInput {
    let key = |i| hex(&parse_descriptor(DESCRIPTOR, Network::Regtest).unwrap().derive(aegis_check::rules::Chain::External, i).unwrap().script);
    let each = |f: &dyn Fn(&Tx, String) -> String| funds.iter().zip([key(ext), key(1)]).map(|(t, s)| f(t, s)).collect::<Vec<_>>().join(",");
    let j = format!(
        r#"{{"tip": {tip}, "mtp": {mtp}, "synced_at": {synced}, "highest_used": {{"external": 1, "internal": null}},
            "used": [{}], "utxos": [{}], "confirmations": [{}], "txs": [{}], "spends": []}}"#,
        each(&|_, s| format!(r#""{s}""#)),
        each(&|t, s| format!(r#"{{"txid": "{}", "vout": 0, "value": 1000000, "script": "{s}"}}"#, txid_display(&t.txid()))),
        each(&|t, _| format!(r#"{{"txid": "{}", "vout": 0, "n": {}}}"#, txid_display(&t.txid()), tip - 198)),
        each(&|t, _| format!(r#""{}""#, hex(&t.serialize()))),
        mtp = now - 600,
    );
    chain_parse(&j).unwrap()
}

const FINAL: u32 = 0xffff_fffd;

/// An account with Alice and Bob as payees for 10 days.
fn owner() -> App {
    let mut app = App::open(None, None).unwrap();
    assert_eq!(app.enroll(&mut Yes, DESCRIPTOR, Network::Regtest, NOW - 40 * DAY)["result"], "ok");
    let unused = PerChain { external: None, internal: None };
    let then = NOW - 10 * DAY;
    for (name, address) in [("Alice", ALICE), ("Bob", BOB)] {
        assert_eq!(app.add_payee(&mut Yes, name, address, Method::Scanned, DAY, then, then - 600, unused)["result"], "ok");
    }
    app
}

fn id(r: &Value) -> String {
    r["txid"].as_str().unwrap().to_string()
}

/// F-11: a wallet sets the locktime to the newest block. A payment approved with
/// it can still be signed days later, and a new one with that old lock cannot.
#[test]
fn a_shown_payment_does_not_grow_too_old_to_sign() {
    let (p1, f0) = make_psbt(0, 0, ALICE_SCRIPT, 100_000, FINAL, 200);
    let (p2, f1) = make_psbt(1, 1, BOB_SCRIPT, 100_000, FINAL, 200);
    let mut app = owner();
    let now = chain_at(NOW, NOW, 200, 0, &[&f0, &f1]);
    let a = app.confirm_as(&mut Yes, &p1, &now, NOW, "", "MATCH");
    assert_eq!(a["result"], "show", "{a}");
    let t = NOW + 2 * DAY;
    let later = chain_at(t, t, 500, 0, &[&f0, &f1]);
    let r = app.redisplay(&mut Yes, &id(&a), &later, t);
    assert_eq!((&r["result"], &r["relay_psbt"]), (&json!("show"), &a["relay_psbt"]), "{r}");
    let v = app.check(&p2, &later, t, None);
    assert_eq!((&v["decision"], &v["refresh"]), (&json!("HOLD"), &Value::Null), "{v}");
    assert!(v["findings"][0].as_str().unwrap().contains("locktime"), "{v}");
}

/// F-11: 902,000 sats, then 802,000 more with a limit of 1,500,000 in 30 days.
/// The second waits. The first was shown before it, and can be shown again.
#[test]
fn a_later_payment_does_not_stop_one_already_shown() {
    let (p1, f0) = make_psbt(0, 0, ALICE_SCRIPT, 900_000, FINAL, 0);
    let (p2, f1) = make_psbt(1, 1, BOB_SCRIPT, 800_000, FINAL, 0);
    let mut app = owner();
    assert_eq!(app.set_rule(&mut Yes, Setting::MonthCap(1_500_000), NOW - 5 * DAY, NOW - 5 * DAY - 600)["result"], "ok");
    let at = |t| chain_at(t, t, 200, 0, &[&f0, &f1]);
    let a = app.confirm_as(&mut Yes, &p1, &at(NOW), NOW, "", "MATCH");
    let b = app.confirm_as(&mut Yes, &p2, &at(NOW), NOW + 60, "", "WAIT");
    assert_eq!((&a["result"], &b["result"]), (&json!("show"), &json!("held")), "{a} {b}");
    assert_eq!(app.redisplay(&mut Yes, &id(&a), &at(NOW), NOW + 90)["result"], "show");
    // The first one still counts for the second.
    let early = app.release(&mut Yes, &id(&b), &at(NOW), NOW + 90);
    assert_eq!(early["result"], "too_early", "{early}");
    let t = NOW + DAY + 1_200;
    assert_eq!(app.release(&mut Yes, &id(&b), &at(t), t)["result"], "show");
    for x in [&a, &b] {
        assert_eq!(app.redisplay(&mut Yes, &id(x), &at(t), t)["result"], "show");
    }
    // A limit that the owner lowers since then stops it, as before.
    assert_eq!(app.set_rule(&mut Yes, Setting::PaymentCap(850_000), t, t - 600)["result"], "ok");
    assert_eq!(app.redisplay(&mut Yes, &id(&a), &at(t), t)["decision"], "WAIT");
}

/// F-14: the wallet knew a block that this phone did not. That is no fault of the
/// computer: the app syncs and checks again.
#[test]
fn a_newer_block_than_the_last_sync_blames_no_computer() {
    let app = owner();
    // The coin has 2 confirmations at block 200, and 3 at block 201.
    for (sequence, locktime) in [(3, 0), (FINAL, 201), (3, 201)] {
        let (p, f) = make_psbt(0, 0, ALICE_SCRIPT, 100_000, sequence, locktime);
        let at = |synced, tip| app.check(&p, &chain_at(NOW, synced, tip, 0, &[&f]), NOW, None);
        for age in [61, 180, 3_000] {
            let v = at(NOW - age, 200);
            assert_eq!((&v["decision"], &v["tampering"], &v["refresh"]), (&json!("HOLD"), &json!(false), &json!(true)), "{v}");
        }
        assert_eq!(at(NOW, 201)["decision"], "MATCH");
        // Against the newest block it is what it was.
        let v = at(NOW - 60, 200);
        let want = if sequence == 3 { "REJECT" } else { "HOLD" };
        assert_eq!((&v["decision"], &v["tampering"], &v["refresh"]), (&json!(want), &json!(sequence == 3), &Value::Null), "{v}");
    }
    // A lock of time, and another fault next to the lock, are refused at any age.
    for (script, sequence) in [(ALICE_SCRIPT, 3 | 1 << 22), ("00140000000000000000000000000000000000000000", 3)] {
        let (p, f) = make_psbt(0, 0, script, 100_000, sequence, 0);
        let v = app.check(&p, &chain_at(NOW, NOW - 180, 200, 0, &[&f]), NOW, None);
        assert_eq!((&v["decision"], &v["tampering"]), (&json!("REJECT"), &json!(true)), "{v}");
    }
}

/// F-15: a coin at receive address 0/25. The highest used one is 0/1 and the
/// window is 20, so the rules know 0/0 to 0/21. A window of 24 reaches 0/25.
#[test]
fn a_coin_past_the_window_is_named_as_the_owners() {
    let (p, f) = make_psbt(25, 0, ALICE_SCRIPT, 100_000, FINAL, 0);
    let c = chain_at(NOW, NOW, 200, 25, &[&f]);
    let mut app = owner();
    let v = app.check(&p, &c, NOW, None);
    assert_eq!((&v["decision"], &v["tampering"]), (&json!("HOLD"), &json!(false)), "{v}");
    let text = v["findings"].to_string();
    assert!(text.contains("your own receive address 0/25") && text.contains("receive window to 24 or more"), "{text}");
    app.state.window.external = 23;
    assert_eq!(app.check(&p, &c, NOW, None)["decision"], "HOLD");
    app.state.window.external = 24;
    assert_eq!(app.check(&p, &c, NOW, None)["decision"], "MATCH");
}

/// F-27: the signer's result for one approved payment, scanned for another.
#[test]
fn a_result_scanned_for_the_wrong_payment_blames_no_computer() {
    let (p1, f0) = make_psbt(0, 0, ALICE_SCRIPT, 100_000, FINAL, 0);
    let (p2, f1) = make_psbt(1, 1, BOB_SCRIPT, 100_000, FINAL, 0);
    let (p3, _) = make_psbt(1, 2, BOB_SCRIPT, 90_000, FINAL, 0);
    let mut app = owner();
    let c = chain_at(NOW, NOW, 200, 0, &[&f0, &f1]);
    let a = app.confirm_as(&mut Yes, &p1, &c, NOW, "", "MATCH");
    let b = app.confirm_as(&mut Yes, &p2, &c, NOW, "", "MATCH");
    let tx = |p: &[u8]| {
        let DecodeResult::Ok(p) = decode(p) else { panic!("decode") };
        unsigned_tx(&p).serialize_no_witness()
    };
    for returned in [p1.clone(), tx(&p1)] {
        let r = app.check_signed(&mut Yes, &id(&b), &returned, Some(&c), NOW);
        assert_eq!((&r["decision"], &r["tampering"]), (&json!("HOLD"), &json!(false)), "{r}");
        assert!(r["findings"][0].as_str().unwrap().contains("another payment that you approved"), "{r}");
    }
    // For its own payment it is only unsigned, and one that nobody approved is refused.
    let own = app.check_signed(&mut Yes, &id(&a), &p1, Some(&c), NOW);
    assert!(!own["findings"].to_string().contains("another payment"), "{own}");
    let r = app.check_signed(&mut Yes, &id(&b), &tx(&p3), Some(&c), NOW);
    assert_eq!((&r["decision"], &r["tampering"]), (&json!("REJECT"), &json!(true)), "{r}");
}

/// F-24: the median of the last 11 blocks is more than two hours old, so Confirm
/// cannot date a new approval. The summary says so first.
#[test]
fn slow_blocks_are_named_before_confirm() {
    let (p, f) = make_psbt(0, 0, ALICE_SCRIPT, 100_000, FINAL, 0);
    let mut app = owner();
    for (behind, late) in [(7_200, false), (7_201, true)] {
        let mut c = chain_at(NOW, NOW, 200, 0, &[&f]);
        c.chain.mtp = NOW - behind;
        let v = app.check(&p, &c, NOW, None);
        assert_eq!((&v["decision"], v["not_now"].is_string()), (&json!("MATCH"), late), "{v}");
        let r = app.confirm_as(&mut Yes, &p, &c, NOW, "", "MATCH");
        if late {
            // The one confirmed at 7,200 seconds is shown again: it needs no new date.
            assert_eq!(r["result"], "error", "{r}");
            assert_eq!(r["message"], v["not_now"]);
        } else {
            assert_eq!(r["result"], "show", "{r}");
            assert_eq!(app.check(&p, &c, NOW, None)["not_now"], Value::Null);
            app = owner();
        }
    }
}

/// F-06: what stops another account is named, and a payment that is over is
/// forgotten after 30 days also when the chain shows no spend any more.
#[test]
fn another_account_says_what_is_in_its_way() {
    let (p, f) = make_psbt(0, 0, ALICE_SCRIPT, 100_000, FINAL, 0);
    let mut app = owner();
    let why = |app: &mut App| app.enroll(&mut Yes, DESCRIPTOR, Network::Regtest, NOW)["error"].as_str().unwrap_or_default().to_string();
    assert!(why(&mut app).contains("Remove every payee"));
    let r = app.confirm_as(&mut Yes, &p, &chain_at(NOW, NOW, 200, 0, &[&f]), NOW, "", "MATCH");
    assert_eq!(r["result"], "show", "{r}");
    for name in ["Alice", "Bob"] {
        assert_eq!(app.remove_payee(&mut Yes, name, NOW)["result"], "ok");
    }
    assert!(why(&mut app).contains("keeps payments of the enrolled account"));
    app.state.approvals[0].status = Status::Mined;
    for (t, left) in [(NOW + 30 * DAY - 1, 1), (NOW + 30 * DAY, 0)] {
        let mut c = chain_at(t, t, 5_000, 0, &[&f]);
        c.chain.mtp = t;
        assert_eq!(app.observe_chain(&mut Yes, &c, t)["result"], "ok");
        assert_eq!(app.state.approvals.len(), left);
    }
    assert_eq!(why(&mut app), "");
}

/// F-15 when the signing QR is asked for again, after the owner lowered the change window.
#[test]
fn a_shown_payment_with_change_past_a_lowered_window_blames_no_computer() {
    let (p, f) = make_psbt(0, 8, ALICE_SCRIPT, 100_000, FINAL, 0);
    let mut app = owner();
    let at = |t| chain_at(t, t, 200, 0, &[&f]);
    let a = app.confirm_as(&mut Yes, &p, &at(NOW), NOW, "", "MATCH");
    assert_eq!(a["result"], "show", "{a}");
    let lower = aegis_jni::app::parse_setting(r#"{"kind": "window", "chain": "internal", "value": 5}"#).unwrap();
    assert_eq!(app.set_rule(&mut Yes, lower, NOW + 60, NOW - 540)["result"], "ok");
    let check = app.check(&p, &at(NOW + 120), NOW + 120, None);
    let again = app.redisplay(&mut Yes, &id(&a), &at(NOW + 120), NOW + 120);
    for v in [&check, &again] {
        assert_eq!((&v["decision"], &v["tampering"]), (&json!("REJECT"), &json!(false)), "{v}");
    }
    // Both say that the address is the owner's own, and what to do.
    assert_eq!(check["findings"], again["findings"]);
}

/// F-15: change past the window does not excuse another sign of tampering.
#[test]
fn change_past_the_window_excuses_nothing_else() {
    let (p, f) = make_psbt(0, 12, "00140000000000000000000000000000000000000000", 100_000, FINAL, 0);
    let v = owner().check(&p, &chain_at(NOW, NOW, 200, 0, &[&f]), NOW, None);
    assert_eq!((&v["decision"], &v["tampering"]), (&json!("REJECT"), &json!(true)), "{v}");
}
