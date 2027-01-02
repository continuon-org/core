//! One local node, one payment, two equal-work blocks. Check observations after capture.
//! No clock synchronization: one test process numbers each RPC invocation and response.
use super::*;
use core_types::codec::block_id;
use std::sync::atomic::AtomicUsize;

#[derive(Clone, Copy, Debug)]
struct Span {
    start: usize,
    end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum View {
    Included,
    Waiting,
}

#[derive(Debug, PartialEq)]
enum Verdict {
    Possible,
    Impossible,
    Incomplete,
}

/// A single switch must fit inside its call, after the start of every read
/// observing the old state and before the end of every read observing the new.
/// Conversely choose any point in that open interval and place overlapping
/// reads on their observed side. No minimum RPC duration is assumed.
fn check(switch: Span, views: &[(Span, View)]) -> Verdict {
    if views.len() != 6 || switch.start >= switch.end {
        return Verdict::Incomplete;
    }
    let mut lower = switch.start;
    let mut upper = switch.end;
    for &(span, view) in views {
        if span.start >= span.end {
            return Verdict::Incomplete;
        }
        match view {
            View::Included => lower = lower.max(span.start),
            View::Waiting => upper = upper.min(span.end),
        }
    }
    if lower < upper {
        Verdict::Possible
    } else {
        Verdict::Impossible
    }
}

#[test]
fn overlapping_reads_can_disagree_but_cannot_reverse_the_switch() {
    use View::*;
    let switch = Span { start: 5, end: 10 };
    let mut views = [
        (Span { start: 1, end: 2 }, Included),
        (Span { start: 3, end: 4 }, Included),
        (Span { start: 6, end: 8 }, Waiting),
        (Span { start: 7, end: 9 }, Included),
        (Span { start: 11, end: 12 }, Waiting),
        (Span { start: 13, end: 14 }, Waiting),
    ];
    assert_eq!(check(switch, &views), Verdict::Possible);
    assert_eq!(check(switch, &views[..5]), Verdict::Incomplete);
    views[2].0.end = 7;
    views[3].0.start = 8;
    assert_eq!(check(switch, &views), Verdict::Impossible);
    views[3].1 = Waiting;
    assert_eq!(check(switch, &views), Verdict::Possible);
    views[5].1 = Included;
    assert_eq!(check(switch, &views), Verdict::Impossible);
}

#[test]
fn wallet_evidence_across_restart_and_tip_replacement() {
    let dirs = Dir::new();
    let dir = dirs.of("shop");
    let shop = Node::start(&dir, &[]);
    let (owner, pay) = test_payment();
    let blocks = shop.mine(721, &owner);
    let payment = pay(&blocks[0]);
    let parent = shop.tip();
    let template = || {
        let value = shop.call("getblocktemplate", json!({"locking_digest": Hex(owner)}));
        assert_eq!(value["parent"], parent);
        let Hex(mut bytes): Hex<Vec<u8>> = serde_json::from_value(value["block"].clone()).unwrap();
        let Hex(target): Hex<Hash32> = serde_json::from_value(value["target"].clone()).unwrap();
        assert!(solve(&mut bytes, &U256::from_be_bytes(&target), 10_000));
        let block = Block::decode(&bytes).unwrap();
        assert_eq!(json!(Hex(block.header.prev_hash)), parent);
        (bytes, block)
    };
    let (other_bytes, other) = template();
    assert_eq!(other.txs.as_slice().len(), 1);
    let sent = shop.call("sendtransaction", payment.clone());
    assert_eq!(sent["fee_atoms"], 10_000);
    let (paid_bytes, paid) = template();
    assert_eq!(paid.txs.as_slice().len(), 2);
    let tx = &paid.txs.as_slice()[1];
    assert_eq!(json!(Hex(tx.encode())), payment["transaction"]);
    assert_eq!(sent["txid"], json!(Hex(txid(&sha3, tx.base()))));
    let old = json!(Hex(block_id(&sha3, &paid.header)));
    let new = json!(Hex(block_id(&sha3, &other.header)));
    assert_ne!(old, new);
    assert_eq!(
        shop.call("submitblock", json!({"block": Hex(paid_bytes)}))["status"],
        "active"
    );
    assert_eq!(shop.tip(), old);
    assert!(shop.stop().success());

    // Restart before the tie. A preference between tied blocks is not persistent.
    let shop = Node::start(&dir, &[]);
    assert_eq!(shop.tip(), old);
    let clock = AtomicUsize::new(1);
    let tick = || clock.fetch_add(1, Ordering::SeqCst);
    let rpc = shop.rpc;
    let work = || {
        let start = tick();
        let reply: Value = call(rpc, "getworkabove", json!({"block_id": old})).unwrap();
        let end = tick();
        let view = if reply.is_null() {
            View::Waiting
        } else {
            assert_eq!(reply["blocks"], 1);
            View::Included
        };
        (Span { start, end }, view)
    };
    let pending = || {
        let start = tick();
        let reply: Value = call(rpc, "getpending", json!({})).unwrap();
        let end = tick();
        assert_eq!(reply.get("next"), Some(&Value::Null));
        let view = if reply["tip"] == old {
            assert_eq!(reply["transactions"], json!([]));
            View::Included
        } else {
            assert_eq!(reply["tip"], new);
            assert_eq!(reply["transactions"], json!([payment["transaction"]]));
            View::Waiting
        };
        (Span { start, end }, view)
    };
    let before = [work(), pending()];
    let (switch, during) = std::thread::scope(|scope| {
        let a = scope.spawn(work);
        let b = scope.spawn(pending);
        let start = tick();
        let reply = shop.call(
            "submitblock",
            json!({"block": Hex(other_bytes), "prefer":true}),
        );
        let end = tick();
        assert_eq!(reply["status"], "active");
        (Span { start, end }, [a.join().unwrap(), b.join().unwrap()])
    });
    let views = [before, during, [work(), pending()]].concat();
    assert_eq!(shop.tip(), new);
    assert_eq!(
        check(switch, &views),
        Verdict::Possible,
        "{switch:?} {views:?}"
    );
    assert!(shop.stop().success());
}
