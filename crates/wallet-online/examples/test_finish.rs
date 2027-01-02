//! Test & Finish: two fresh wallets, a private in-process regtest node, no external keys.
use core_types::codec::{txid, Block, Transaction, Wire};
use core_types::u256::U256;
use core_types::Hash32;
use devnet::genesis::{genesis_block, GENESIS_ID};
use devnet::rules::regtest;
use node::chain::ChainStore;
use node::fs::DirFs;
use node::index::MemoryIndex;
use node::rules::Rules;
use node::spending::Spending;
use node_rpc::service::Node;
use serde::Deserialize;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use wallet::file::to_hex;
use wallet::tagged_sha3;
use wallet::text::{coins_text, Address};

/// A directory for the test, removed at the end.
struct Dir(PathBuf);

impl Dir {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!("test-finish-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        Dir(dir)
    }
}
impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

type TestNode = Node<DirFs, MemoryIndex, Rules<Spending>>;
fn new_node(dir: &Path) -> TestNode {
    std::fs::create_dir(dir).unwrap();
    let fs = DirFs::open(dir).unwrap();
    let (index, rules) = (MemoryIndex::default(), regtest(Spending::REAL));
    let genesis = genesis_block().unwrap();
    let store = ChainStore::open(fs, 1 << 24, index, rules, GENESIS_ID, &genesis).unwrap();
    Node::new("regtest", GENESIS_ID, store, || 1_798_070_400)
}

#[derive(Deserialize)]
struct Template {
    reward_atoms: u64,
    target: Hex<Hash32>,
    block: Hex<Vec<u8>>,
}

/// Mines one block and returns its reward.
fn mine(node: &TestNode, payee: Hash32) -> u64 {
    let payee = json!({ "locking_digest": Hex(payee) });
    let mut template: Template = call(node, "getblocktemplate", payee).unwrap();
    let target = U256::from_be_bytes(&template.target.0);
    assert!(solve(&mut template.block.0, &target, 10_000));
    let block = json!({ "block": template.block });
    let submitted: Value = call(node, "submitblock", block).unwrap();
    assert_eq!(submitted["status"], "active");
    template.reward_atoms
}
use core_types::codec::{
    block_id, single_sig_locking_digest, BoundedVec, OutPoint, SchemeId, SIGNATURE_BYTES,
};
use node::rules::signature_valid;
use node_rpc::{hex::Hex, mining::solve};
use std::io::{BufRead, Write};
use wallet::{
    file::Wallet,
    keys::{Branch, KeyPath, Network, Seed},
    pay::{pay, Fee, MIN_OUTPUT},
    request::{Outcome, Reviewed},
    scan::{scan, Found},
    text::atoms_from_text,
};

const PATH: KeyPath = KeyPath {
    scheme: SchemeId::Sha2_128s,
    branch: Branch::Receive,
    index: 0,
};
const FEE: u64 = 20_000;
const OTHER: Hash32 = [42; 32];

fn call<T: serde::de::DeserializeOwned>(
    node: &TestNode,
    method: &str,
    params: Value,
) -> Result<T, String> {
    let body = json!({"jsonrpc":"2.0","id":1,"method":method,"params":params});
    let response: Value = serde_json::from_slice(&node_rpc::jsonrpc::handle(
        node,
        &body.to_string().into_bytes(),
    ))
    .map_err(|e| e.to_string())?;
    if let Some(err) = response.get("error") {
        return Err(err.to_string());
    }
    serde_json::from_value(response["result"].clone()).map_err(|e| e.to_string())
}

fn fresh() -> Wallet {
    Wallet {
        network: Network::Regtest,
        genesis_id: GENESIS_ID,
        seed: Seed::random().unwrap(),
    }
}
fn destination(w: &Wallet) -> Address {
    Address {
        network: w.network,
        locking_digest: w.key(&PATH).locking_digest(),
    }
}
#[derive(Deserialize)]
struct At {
    block: Hex<Vec<u8>>,
}
fn at(n: &TestNode, h: u64) -> Result<Option<Vec<u8>>, String> {
    let b: Option<At> = call(n, "getblock", json!({"height":h}))?;
    Ok(b.map(|b| b.block.0))
}
fn funds(n: &TestNode, w: &Wallet) -> Result<Found, String> {
    scan(
        &GENESIS_ID,
        1,
        |p| w.key(p).locking_digest(),
        |h| at(n, h),
        &[],
    )
    .map_err(|_| "scan failed".into())
}
fn included(n: &TestNode, h: u64, t: &Transaction) -> Result<Hash32, String> {
    let block = Block::decode(&at(n, h)?.ok_or("missing block")?).map_err(|_| "block decode")?;
    if !block.txs.as_slice().contains(t) {
        return Err("payment is not in active block".into());
    }
    Ok(block_id(&tagged_sha3, &block.header))
}
fn submit(n: &TestNode, t: &Transaction) -> Result<(), String> {
    #[derive(Deserialize)]
    struct Sent {
        txid: Hex<Hash32>,
    }
    let sent: Sent = call(n, "sendtransaction", json!({"transaction":Hex(t.encode())}))?;
    if sent.txid.0 != txid(&tagged_sha3, t.base()) {
        return Err("different transaction".into());
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct Plan {
    to: Address,
    total: u64,
    test: u64,
    cap: u64,
}
impl Plan {
    fn remainder(&self) -> Result<u64, String> {
        let left = self
            .total
            .checked_sub(self.test)
            .ok_or("test exceeds total")?;
        if self.to.network != Network::Regtest
            || self.test < MIN_OUTPUT
            || left < MIN_OUTPUT
            || self.cap < 2 * FEE
        {
            return Err("wrong network, small payment or insufficient fee budget".into());
        }
        Ok(left)
    }
    fn prepare(
        &self,
        w: &Wallet,
        found: &Found,
        parent: Option<OutPoint>,
    ) -> Result<(Reviewed, u32), String> {
        let left = self.remainder()?;
        let amount = if parent.is_some() { left } else { self.test };
        let [coin] = found.coins.as_slice() else {
            return Err("expected one funding coin".into());
        };
        if parent.is_some_and(|p| p != coin.at)
            || w.network != Network::Regtest
            || w.genesis_id != GENESIS_ID
        {
            return Err("wrong funding coin or network".into());
        }
        let mut request = pay(
            w,
            found,
            &self.to,
            amount,
            Fee::Atoms(FEE),
            PATH.scheme,
            None,
        )
        .map_err(|e| e.to_string())?;
        let [input] = request.spend.inputs.as_slice() else {
            return Err("unexpected inputs".into());
        };
        if input.prevout != coin.at {
            return Err("wrong input".into());
        }
        let mut pinned = *input;
        pinned.min_input_age_blocks = 1;
        request.spend.inputs = BoundedVec::new(vec![pinned]).unwrap();
        let r = request.review(w).map_err(|_| "request refused")?;
        let (paid, value, vout, change) = match r.outcomes() {
            [Outcome::Pays { to, atoms }, Outcome::Change { atoms: c, .. }] => (*to, *atoms, 1, *c),
            [Outcome::Change { atoms: c, .. }, Outcome::Pays { to, atoms }] => (*to, *atoms, 0, *c),
            _ => return Err("need exactly one payment and owned change".into()),
        };
        if paid != self.to
            || value != amount
            || r.fee_atoms() != FEE
            || value.checked_add(change).and_then(|n| n.checked_add(FEE))
                != Some(coin.output.amount.get())
        {
            return Err("unexpected payment, change or fee".into());
        }
        Ok((r, vout))
    }
}

struct Receipt {
    public: Hash32,
    signature: Box<[u8; SIGNATURE_BYTES]>,
}
struct Challenge {
    plan: Plan,
    tx: Hash32,
    block: Hash32,
    nonce: Hash32,
}
impl Challenge {
    fn digest(&self) -> Hash32 {
        let p = self.plan;
        let mut bytes = b"est & Finish/v1/regtest/self-transfer/control-only".to_vec();
        bytes.push(p.to.network.byte());
        for field in [
            GENESIS_ID,
            p.to.locking_digest,
            self.tx,
            self.block,
            self.nonce,
        ] {
            bytes.extend_from_slice(&field);
        }
        for n in [p.total, p.test, p.cap, FEE] {
            bytes.extend_from_slice(&n.to_le_bytes());
        }
        tagged_sha3(b'T', &bytes)
    }
    fn prove(&self, w: &Wallet) -> Result<Receipt, String> {
        if w.genesis_id != GENESIS_ID
            || w.network != Network::Regtest
            || destination(w) != self.plan.to
        {
            return Err("not this receiver".into());
        }
        let k = w.key(&PATH);
        Ok(Receipt {
            public: k.public(),
            signature: k.sign(&self.digest()).ok_or("cannot prove control")?,
        })
    }
    fn verify(&self, r: &Receipt, current: Hash32) -> bool {
        self.plan.remainder().is_ok()
            && current == self.block
            && single_sig_locking_digest(&tagged_sha3, PATH.scheme, &r.public)
                == self.plan.to.locking_digest
            && signature_valid(PATH.scheme, &r.public, &self.digest(), &r.signature)
    }
}

fn approve(reader: &mut impl BufRead, expected: &str) -> Result<(), String> {
    println!("Type {expected} to continue; anything else stops.");
    std::io::stdout().flush().map_err(|e| e.to_string())?;
    let mut line = String::new();
    reader.read_line(&mut line).map_err(|e| e.to_string())?;
    if line.trim() != expected {
        return Err("stopped; no further signature".into());
    }
    Ok(())
}

fn run(reader: &mut impl BufRead, total: u64, test: u64, cap: u64) -> Result<(), String> {
    let (sender, receiver) = (fresh(), fresh());
    let plan = Plan {
        to: destination(&receiver),
        total,
        test,
        cap,
    };
    let left = plan.remainder()?;
    let dir = Dir::new();
    let n = new_node(&dir.0.join("node"));
    let funding = mine(&n, destination(&sender).locking_digest);
    if total
        .checked_add(2 * FEE + MIN_OUTPUT)
        .is_none_or(|v| v > funding)
    {
        return Err("need enough funds for fees and change".into());
    }
    for _ in 1..720 {
        mine(&n, OTHER);
    }
    let (first, vout) = plan.prepare(&sender, &funds(&n, &sender)?, None)?;
    println!("REGTEST ONLY. Fresh local wallets. Address reuse links both payments.\nRecipient {}\nTotal {} = test {} + remainder {}. Fees {} each, cap {} combined.\nTest change {}. Only the test will be signed now.",plan.to,coins_text(total),coins_text(test),coins_text(left),coins_text(FEE),coins_text(cap),coins_text(funding-test-FEE));
    approve(reader, "TEST")?;
    let t = first.sign().map_err(|_| "test signing failed")?;
    submit(&n, &t)?;
    mine(&n, OTHER);
    let tx = txid(&tagged_sha3, t.base());
    let block = included(&n, 721, &t)?;
    let seen = funds(&n, &receiver)?;
    if !matches!(seen.coins.as_slice(),[coin] if coin.at.txid==tx && coin.at.vout==1-vout && coin.output.amount.get()==test && coin.output.locking_digest==plan.to.locking_digest)
    {
        return Err("receiver did not find test".into());
    }
    let c = Challenge {
        plan,
        tx,
        block,
        nonce: *Seed::random().unwrap().as_bytes(),
    };
    println!("Receiver: test {} in block 721, tx {}. Sign a one-session proof of key control only. Not a payment.",coins_text(test),to_hex(&tx));
    approve(reader, "PROVE")?;
    let receipt = c.prove(&receiver)?;
    if !c.verify(&receipt, included(&n, 721, &t)?) {
        return Err("proof refused".into());
    }
    let (second, _) = plan.prepare(
        &sender,
        &funds(&n, &sender)?,
        Some(OutPoint { txid: tx, vout }),
    )?;
    println!("REGTEST: key control checked, NOT identity or exchange credit.\nSend {} to {}. Fee {}, change {}. Total including both fees {}.",coins_text(left),plan.to,coins_text(FEE),coins_text(funding-total-2*FEE),coins_text(total+2*FEE));
    approve(reader, &format!("FINISH {}", coins_text(left)))?;
    if !c.verify(&receipt, included(&n, 721, &t)?) {
        return Err("test changed".into());
    }
    let done = second.sign().map_err(|_| "finish signing failed")?;
    submit(&n, &done)?;
    mine(&n, OTHER);
    included(&n, 722, &done)?;
    included(&n, 721, &t)?;
    #[cfg(test)]
    exercise_reorg(&dir, &n, &t, &done, &c, &receipt);
    let received = funds(&n, &receiver)?;
    if received.coins.len() != 2
        || received
            .coins
            .iter()
            .map(|c| c.output.amount.get())
            .sum::<u64>()
            != total
    {
        return Err("different received balance".into());
    }
    println!(
        "Confirmed two regtest payments totaling {}. Combined fees {}. Demo wallets now discarded.",
        coins_text(total),
        coins_text(2 * FEE)
    );
    Ok(())
}
fn main() -> Result<(), String> {
    let amounts = std::env::args()
        .skip(1)
        .map(|s| atoms_from_text(&s))
        .collect::<Vec<_>>();
    let [Some(total), Some(test), Some(cap)] = amounts.as_slice() else {
        return Err("usage: test_finish TOTAL TEST COMBINED_FEE_CAP (CTN)".into());
    };
    run(&mut std::io::stdin().lock(), *total, *test, *cap)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture() -> (Wallet, Plan) {
        let w = fresh();
        let p = Plan {
            to: destination(&w),
            total: 100_000_000,
            test: 10_000_000,
            cap: 2 * FEE,
        };
        (w, p)
    }
    #[test]
    fn plan_limits() {
        let (_, p) = fixture();
        assert_eq!(p.remainder(), Ok(90_000_000));
        for q in [
            Plan {
                total: p.test - 1,
                ..p
            },
            Plan { total: p.test, ..p },
            Plan {
                test: MIN_OUTPUT - 1,
                ..p
            },
            Plan {
                test: p.total - 1,
                ..p
            },
            Plan {
                cap: 2 * FEE - 1,
                ..p
            },
            Plan {
                to: Address {
                    network: Network::Testnet,
                    ..p.to
                },
                ..p
            },
        ] {
            assert!(q.remainder().is_err())
        }
    }
    #[test]
    fn control_is_for_one_plan_and_inclusion() {
        let (w, p) = fixture();
        let mut c = Challenge {
            plan: p,
            tx: [1; 32],
            block: [2; 32],
            nonce: [3; 32],
        };
        assert!(c.prove(&fresh()).is_err());
        let r = c.prove(&w).unwrap();
        assert!(c.verify(&r, c.block));
        assert!(!c.verify(&r, [9; 32]));
        for q in [
            Plan {
                total: p.total + 1,
                ..p
            },
            Plan {
                test: p.test + 1,
                ..p
            },
            Plan {
                cap: p.cap + 1,
                ..p
            },
            Plan {
                to: destination(&fresh()),
                ..p
            },
        ] {
            c.plan = q;
            assert!(!c.verify(&r, c.block));
        }
        c.plan = p;
        c.tx[0] ^= 1;
        assert!(!c.verify(&r, c.block));
        c.tx[0] ^= 1;
        c.block[0] ^= 1;
        assert!(!c.verify(&r, c.block));
        c.block[0] ^= 1;
        c.nonce[0] ^= 1;
        assert!(!c.verify(&r, c.block));
    }
    #[test]
    fn proof_and_eof_are_not_finish() {
        for text in ["", "PROVE\n", "TEST\n", "FINISH 1.00000000 CTN\n"] {
            assert!(approve(&mut text.as_bytes(), "FINISH 0.90000000 CTN").is_err());
        }
    }
    #[test]
    fn two_confirmed_payments() {
        let mut input = &b"TEST\nPROVE\nFINISH 0.90000000 CTN\n"[..];
        run(&mut input, 100_000_000, 10_000_000, 2 * FEE).unwrap();
        assert!(input.is_empty());
    }
}

/// Exercise the exact signed child against a fork. Both nodes and every key are disposable.
#[cfg(test)]
fn exercise_reorg(
    dir: &Dir,
    n: &TestNode,
    first: &Transaction,
    second: &Transaction,
    c: &Challenge,
    r: &Receipt,
) {
    assert!(
        submit(n, second).is_err(),
        "confirmed payment submitted twice"
    );
    let fork = new_node(&dir.0.join("alternative"));
    let copy = |from: &TestNode, to: &TestNode, h: u64| {
        let bytes = at(from, h).unwrap().unwrap();
        let _: Value = call(to, "submitblock", json!({"block":Hex(bytes)})).unwrap();
    };
    for h in 1..=720 {
        copy(n, &fork, h);
    }
    assert!(submit(&fork, second).is_err(), "child without test");
    for _ in 721..=723 {
        mine(&fork, [99; 32]);
    }
    for h in 721..=723 {
        copy(&fork, n, h);
    }
    assert!(included(n, 721, first).is_err());
    assert!(included(n, 722, second).is_err());
    submit(&fork, first).unwrap();
    mine(&fork, [99; 32]);
    copy(&fork, n, 724);
    assert!(
        !c.verify(r, included(n, 724, first).unwrap()),
        "old proof after new inclusion"
    );
    // An already authorized child can still return, but cannot pay twice.
    submit(&fork, second).unwrap();
    mine(&fork, [99; 32]);
    copy(&fork, n, 725);
    included(n, 725, second).unwrap();
    assert!(submit(n, second).is_err());
}
