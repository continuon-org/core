//! Disposable localhost regtest node used only by the Test & Finish walkthrough.
use core_types::{u256::U256, Hash32};
use devnet::{
    genesis::{genesis_block, GENESIS_ID},
    rules::regtest,
};
use node::{chain::ChainStore, fs::DirFs, index::MemoryIndex, rules::Rules, spending::Spending};
use node_rpc::jsonrpc::{Params, RpcError, Service};
use node_rpc::{client::call, hex::Hex, mining::solve, server::Server, service::Node};
use serde::Deserialize;
use serde_json::value::RawValue;
use std::sync::atomic::{AtomicU32, Ordering};
struct LostReply(Arc<TestNode>, AtomicU32);
impl Service for LostReply {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        let result = self.0.call(method, params)?;
        if method == "sendtransaction" && self.1.fetch_add(1, Ordering::SeqCst) == 1 {
            return Err(RpcError::new(
                RpcError::INTERNAL,
                "test only: accepted but acknowledgment lost",
            ));
        }
        Ok(result)
    }
}

use serde_json::{json, Value};
use std::{
    net::{Ipv4Addr, SocketAddr},
    path::Path,
    sync::Arc,
    time::Duration,
};
use wallet::{file::to_hex, keys::Network, text::Address};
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
fn mine(node: SocketAddr, payee: Hash32) -> u64 {
    let payee = json!({ "locking_digest": Hex(payee) });
    let mut template: Template = call(node, "getblocktemplate", payee).unwrap();
    let target = U256::from_be_bytes(&template.target.0);
    assert!(solve(&mut template.block.0, &target, 10_000));
    let block = json!({ "block": template.block });
    let submitted: Value = call(node, "submitblock", block).unwrap();
    assert_eq!(submitted["status"], "active");
    template.reward_atoms
}

fn main() {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args == ["--genesis"] {
        println!("{}", to_hex(&GENESIS_ID));
        return;
    }
    let [dir, address, port] = args.as_slice() else {
        panic!("usage: test_finish_node NEW_NODE_DIR REGTEST_ADDRESS PORT")
    };
    let to = Address::parse_for(Network::Regtest, address).expect("regtest address only");
    let addr = SocketAddr::from((Ipv4Addr::LOCALHOST, port.parse::<u16>().unwrap()));
    let n = Arc::new(new_node(Path::new(dir)));
    let server = Server::bind(addr).expect("choose a free localhost port");
    if std::env::var_os("CTN_TEST_LOSE_FINISH_REPLY").is_some() {
        std::thread::spawn(move || server.serve(Arc::new(LostReply(n, AtomicU32::new(0)))));
    } else {
        std::thread::spawn(move || server.serve(n));
    }
    mine(addr, to.locking_digest);
    for _ in 1..721 {
        mine(addr, [42; 32]);
    }
    println!("READY");
    loop {
        std::thread::sleep(Duration::from_secs(2));
        let info: Value = call(addr, "getchaininfo", json!({})).unwrap();
        if info["pending_transactions"].as_u64().unwrap() != 0 {
            mine(addr, [42; 32]);
        }
    }
}
