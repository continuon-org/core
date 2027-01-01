//! A local, ordinary-use, ten-pair full-turnover rehearsal. Network peers are separate test processes.
//! There is no public network, production key or real money.
//!
//! Run from the repository root:
//! cargo test --locked -p devnet --test payments full_turnover::all_original_nodes_can_leave -- --exact --nocapture
//! Uses the existing manual-clock, regtest quick-signature and header test rules.
//! These test processes are not production node CLI instances, and the receipt
//! checks consistency on this local fixture, not authenticity on a public network.

use super::{coins, created, owner, Peer, TestNode, Time, FEE};
use crate::common::{payment_with_change, Coin};
use core_types::codec::{block_id, Block, Transaction, Wire};
use core_types::Hash32;
use devnet::genesis::GENESIS_ID;
use node::rules::sha3;
use node_rpc::hex::{decode, encode, Hex};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::io::{BufRead, BufReader, Write};
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::Ordering;
use std::sync::mpsc::{self, Receiver};
use std::time::Duration;

const CHILD: &str = "CONTINUON_TEST_FULL_TURNOVER_CHILD";
const TEST: &str = "full_turnover::all_original_nodes_can_leave";
const PREFIX: &str = "turnover-response ";
const PAIR_TURNOVERS: usize = 10;

#[derive(Serialize, Deserialize)]
struct Receipt {
    genesis: Hex<Hash32>,
    height: u64,
    tip: Hex<Hash32>,
    survivor: SocketAddr,
    change_txid: Hex<Hash32>,
    change_vout: u32,
    change_atoms: u64,
}

impl Receipt {
    fn with_survivor(&self, survivor: SocketAddr) -> Self {
        Receipt {
            genesis: self.genesis.clone(),
            height: self.height,
            tip: self.tip.clone(),
            survivor,
            change_txid: self.change_txid.clone(),
            change_vout: self.change_vout,
            change_atoms: self.change_atoms,
        }
    }
}

#[derive(Serialize, Deserialize)]
struct Start {
    chain: Option<PathBuf>,
    seeds: Vec<SocketAddr>,
}

#[derive(Serialize, Deserialize)]
struct Status {
    address: SocketAddr,
    height: u64,
    tip: Hex<Hash32>,
    connections: usize,
}

fn read_lines() -> impl Iterator<Item = Value> {
    std::io::stdin()
        .lock()
        .lines()
        .map(|line| serde_json::from_str(&line.unwrap()).unwrap())
}

fn reply(value: impl Serialize) {
    println!("\n{PREFIX}{}", serde_json::to_string(&value).unwrap());
    std::io::stdout().flush().unwrap();
}

/// Private test transport, not an RPC surface of the node.
fn child() {
    let mut messages = read_lines();
    let start: Start = serde_json::from_value(messages.next().unwrap()).unwrap();
    assert!(start.seeds.iter().all(|seed| seed.ip().is_loopback()));
    let blocks: Option<Vec<Hex<Vec<u8>>>> = start
        .chain
        .as_ref()
        .map(|file| serde_json::from_reader(std::fs::File::open(file).unwrap()).unwrap());
    let blocks = blocks.map(|all| all.into_iter().map(|b| b.0).collect::<Vec<_>>());
    let time = Time::new();
    let peer = Peer::with_sync(
        &time,
        "full-turnover",
        blocks.as_deref().unwrap_or_default(),
        &start.seeds,
        blocks.is_some(),
    );
    drop(blocks);
    reply(json!({"pid": std::process::id(), "dir": peer.dir, "address": peer.address}));
    for msg in messages {
        let op = msg[0].as_str().unwrap();
        match op {
            "tick" => {
                time.0.fetch_add(1_000_000_000, Ordering::SeqCst);
                peer.service.network().tick();
                reply(true);
            }
            "status" => {
                let (height, tip) = {
                    let store = peer.waiting.store.lock().unwrap();
                    (store.height(), store.tip())
                };
                reply(Status {
                    address: peer.address,
                    height,
                    tip: Hex(tip),
                    connections: peer.service.network().connections(),
                });
            }
            "chain" => {
                let store = peer.waiting.store.lock().unwrap();
                let ids: Vec<_> = (0..=store.height())
                    .map(|h| Hex(store.active_block(h).unwrap().unwrap().id))
                    .collect();
                reply(ids);
            }
            "pay" | "has" => {
                let tx = Transaction::decode(&decode(msg[1].as_str().unwrap()).unwrap()).unwrap();
                reply(if op == "pay" {
                    peer.pay(&tx).is_ok()
                } else {
                    peer.has(&tx)
                });
            }
            "submit" => {
                let block = decode(msg[1].as_str().unwrap()).unwrap();
                peer.service.add_block(&block).unwrap().unwrap();
                reply(true);
            }
            "block" => {
                let id: Hash32 = decode(msg[1].as_str().unwrap())
                    .unwrap()
                    .try_into()
                    .unwrap();
                let store = peer.waiting.store.lock().unwrap();
                reply(Hex(store.block(&id).unwrap().unwrap()));
            }
            "stop" => {
                assert_eq!(peer.service.last_failure(), None);
                drop(peer);
                reply(true);
                return;
            }
            _ => panic!("unknown local harness command"),
        }
    }
    panic!("parent disconnected");
}

/// Ensures children are reaped if a test assertion fails.
struct ProcessPeer {
    process: Child,
    to: ChildStdin,
    from: Receiver<Value>,
    dir: PathBuf,
    address: SocketAddr,
}

impl Drop for ProcessPeer {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

impl ProcessPeer {
    fn new(root: &Path, chain: Option<&Path>, seeds: Vec<SocketAddr>) -> Self {
        let mut process = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "--nocapture", TEST])
            .env(CHILD, "1")
            .env("TMPDIR", root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let to = process.stdin.take().unwrap();
        let stdout = process.stdout.take().unwrap();
        let (send, from) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                let line = line.unwrap();
                if let Some(response) = line.strip_prefix(PREFIX) {
                    if send.send(serde_json::from_str(response).unwrap()).is_err() {
                        break;
                    }
                }
            }
        });
        let mut node = ProcessPeer {
            process,
            to,
            from,
            dir: PathBuf::new(),
            address: "127.0.0.1:0".parse().unwrap(),
        };
        let answer = node.ask(&Start {
            chain: chain.map(Path::to_path_buf),
            seeds,
        });
        assert_eq!(
            answer["pid"].as_u64().unwrap(),
            u64::from(node.process.id())
        );
        node.dir = serde_json::from_value(answer["dir"].clone()).unwrap();
        node.address = serde_json::from_value(answer["address"].clone()).unwrap();
        assert!(node.address.ip().is_loopback());
        println!(
            "started pid={} initial_history={}",
            node.process.id(),
            chain.is_some()
        );
        node
    }

    fn ask(&mut self, message: &impl Serialize) -> Value {
        writeln!(self.to, "{}", serde_json::to_string(message).unwrap()).unwrap();
        self.to.flush().unwrap();
        self.from.recv_timeout(Duration::from_secs(30)).unwrap()
    }

    fn status(&mut self) -> Status {
        serde_json::from_value(self.ask(&json!(["status"]))).unwrap()
    }

    fn stop(mut self) {
        assert_eq!(self.ask(&json!(["stop"])), true);
        for _ in 0..500 {
            if let Some(status) = self.process.try_wait().unwrap() {
                assert!(status.success());
                assert!(!self.dir.exists());
                println!("retired pid={}", self.process.id());
                return;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        panic!("peer did not exit");
    }

    fn matches(&mut self, receipt: &Receipt) -> bool {
        let status = self.status();
        status.height == receipt.height && status.tip == receipt.tip
    }
}

struct TestDir(PathBuf);
impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn wait(
    a: &mut ProcessPeer,
    b: &mut ProcessPeer,
    mut check: impl FnMut(&mut ProcessPeer, &mut ProcessPeer) -> bool,
) {
    for _ in 0..1500 {
        if check(a, b) {
            return;
        }
        assert_eq!(a.ask(&json!(["tick"])), true);
        assert_eq!(b.ask(&json!(["tick"])), true);
        std::thread::sleep(Duration::from_millis(10));
    }
    panic!("peer condition did not become true");
}

fn same_chain(a: &mut ProcessPeer, b: &mut ProcessPeer) {
    assert_eq!(a.ask(&json!(["chain"])), b.ask(&json!(["chain"])));
}

fn send_and_confirm(
    a: &mut ProcessPeer,
    b: &mut ProcessPeer,
    tx: &Transaction,
    block: &[u8],
    height: u64,
) -> Receipt {
    wait(a, b, |a, b| {
        a.status().connections > 0 && b.status().connections > 0
    });
    let tx_hex = encode(&tx.encode());
    assert_eq!(a.ask(&json!(["pay", tx_hex])), true);
    wait(a, b, |_, b| b.ask(&json!(["has", tx_hex])) == true);
    let parsed = Block::decode(block).unwrap();
    assert!(parsed.txs.as_slice().iter().any(|t| t == tx));
    let id = block_id(&sha3, &parsed.header);
    let change = created(tx)[1];
    let receipt = Receipt {
        genesis: Hex(GENESIS_ID),
        height,
        tip: Hex(id),
        survivor: b.address,
        change_txid: Hex(change.at.txid),
        change_vout: change.at.vout,
        change_atoms: change.atoms,
    };
    assert_eq!(a.ask(&json!(["submit", encode(block)])), true);
    wait(a, b, |a, b| {
        a.matches(&receipt)
            && b.matches(&receipt)
            && a.ask(&json!(["has", tx_hex])) == false
            && b.ask(&json!(["has", tx_hex])) == false
    });
    same_chain(a, b);
    println!("confirmed payment at height {height}");
    receipt
}

fn persist(root: &Path, receipt: &Receipt) -> Receipt {
    let file = root.join("receipt.json");
    let bytes = serde_json::to_vec(receipt).unwrap();
    println!(
        "handover receipt {} bytes: {}",
        bytes.len(),
        String::from_utf8_lossy(&bytes)
    );
    std::fs::write(&file, bytes).unwrap();
    let restored: Receipt = serde_json::from_slice(&std::fs::read(file).unwrap()).unwrap();
    assert_eq!(restored.genesis, Hex(GENESIS_ID));
    assert!(restored.survivor.ip().is_loopback());
    restored
}

fn recover(owner_node: &mut ProcessPeer, receipt: &Receipt) -> Coin {
    assert!(owner_node.matches(receipt));
    let block: Hex<Vec<u8>> =
        serde_json::from_value(owner_node.ask(&json!(["block", receipt.tip]))).unwrap();
    let decoded = Block::decode(&block.0).unwrap();
    assert_eq!(block_id(&sha3, &decoded.header), receipt.tip.0);
    let coin = decoded
        .txs
        .as_slice()
        .iter()
        .flat_map(created)
        .find(|c| c.at.txid == receipt.change_txid.0 && c.at.vout == receipt.change_vout)
        .unwrap();
    assert_eq!(coin.atoms, receipt.change_atoms);
    coin
}

#[test]
fn all_original_nodes_can_leave() {
    if std::env::var_os(CHILD).is_some() {
        child();
        return;
    }
    let root = TestDir(
        std::env::temp_dir().join(format!("continuon-full-turnover-{}", std::process::id())),
    );
    std::fs::create_dir(&root.0).unwrap();
    let fixture = TestNode::new("full-turnover-fixture");
    let blocks = fixture.grow(&owner(), 730);
    let mut fixture_coin = coins(&blocks)[0];
    let mut confirmations = Vec::new();
    // Only the test oracle retains these deterministic, regtest-only blocks.
    // Each actual post-turnover transaction is rebuilt later from synced change.
    for round in 0..=PAIR_TURNOVERS {
        let recipient = if round == 0 { [0x33; 32] } else { [0x44; 32] };
        let payment = payment_with_change(fixture_coin, FEE, recipient);
        assert!(fixture.send(&payment));
        let (block, _) = fixture.mine(&owner());
        assert_eq!(fixture.submit(&block), "active");
        fixture_coin = created(&payment)[1];
        confirmations.push((payment, block));
    }
    // Fixture producer is gone before ANY network peer starts.
    drop(fixture);
    let fixture_path = root.0.join("initial-chain.json");
    let file = std::fs::File::create(&fixture_path).unwrap();
    serde_json::to_writer(file, &blocks.into_iter().map(Hex).collect::<Vec<_>>()).unwrap();

    let mut payer = ProcessPeer::new(&root.0, Some(&fixture_path), vec![]);
    let mut survivor = ProcessPeer::new(&root.0, Some(&fixture_path), vec![payer.address]);
    std::fs::remove_file(fixture_path).unwrap();
    let (first, block1) = &confirmations[0];
    let mut receipt = persist(
        &root.0,
        &send_and_confirm(&mut payer, &mut survivor, first, block1, 731),
    );

    for (round, (fixture_payment, block)) in confirmations.iter().enumerate().skip(1) {
        // Every round retires BOTH members of the preceding pair. Each new
        // process starts from genesis and has only the current survivor as seed.
        payer.stop();
        let mut next_survivor = ProcessPeer::new(&root.0, None, vec![receipt.survivor]);
        wait(&mut next_survivor, &mut survivor, |a, _| {
            a.matches(&receipt)
        });
        same_chain(&mut next_survivor, &mut survivor);

        receipt = persist(&root.0, &receipt.with_survivor(next_survivor.address));
        survivor.stop();
        payer = ProcessPeer::new(&root.0, None, vec![receipt.survivor]);
        wait(&mut payer, &mut next_survivor, |a, _| a.matches(&receipt));
        same_chain(&mut payer, &mut next_survivor);
        assert!(!payer.matches(&Receipt {
            height: receipt.height - 1,
            ..receipt.with_survivor(receipt.survivor)
        }));
        let change = recover(&mut payer, &receipt);
        // The input comes from the newly recovered on-chain output, not the
        // pre-turnover Coin. The fixture oracle must match the new payment.
        let payment = payment_with_change(change, FEE, [0x44; 32]);
        assert_eq!(&payment, fixture_payment);
        println!("pair turnover {round}: both preceding node processes exited; new owner payment follows");
        receipt = persist(
            &root.0,
            &send_and_confirm(
                &mut payer,
                &mut next_survivor,
                &payment,
                block,
                731 + round as u64,
            ),
        );
        survivor = next_survivor;
    }
    assert_eq!(receipt.height, 731 + PAIR_TURNOVERS as u64);
    println!(
        "completed {PAIR_TURNOVERS} pair turnovers and {} confirmed payments",
        PAIR_TURNOVERS + 1
    );
    payer.stop();
    survivor.stop();
}
