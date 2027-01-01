//! The program obeys the owner of the computer, also when `continuon-mine` does not start it.

use devnet::genesis::{GENESIS_ID, REGTEST};
use mine::allow::{allow, Wish};
use mine::computer::Computer;
use mine::permit::{self, Permit};
use mine::run::{run, unix_now, Setup};
use mining_pool::book::Rules;
use mining_pool::pool::Pool;
use node::archive::DEFAULT_SEGMENT_BYTES;
use node::fs::DirFs;
use node::index::MemoryIndex;
use node::spending::Spending;
use node_rpc::client::call;
use node_rpc::jsonrpc::Service;
use node_rpc::server::Server;
use node_rpc::service::Node;
use serde_json::{json, Value};
use std::net::SocketAddr;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::AtomicBool;
use std::sync::Arc;
use std::time::Duration;

const MINER: &str = env!("CARGO_BIN_EXE_continuon-gpu-miner");

fn place(name: &str) -> PathBuf {
    let place = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    // An earlier run can have left its files.
    let _ = std::fs::remove_dir_all(&place);
    std::fs::create_dir_all(&place).unwrap();
    place
}

/// The owner says yes to 150 of 400 watts: a load of 37%.
fn allowed(dir: &Path, computer: &Computer, pool: Option<u16>) -> Permit {
    let wish = Wish {
        card_watts: 400,
        max_watts: 150,
        hours_per_day: 8,
        pool,
        ..Wish::default()
    };
    let mut page = Vec::new();
    let now = unix_now();
    allow(
        dir,
        computer,
        &wish,
        now,
        &mut &b"allowed\nyes\n"[..],
        &mut page,
    )
    .or_else(|_| allow(dir, computer, &wish, now, &mut &b"yes\n"[..], &mut page))
    .unwrap();
    permit::check(dir, computer).unwrap()
}

/// This computer, as a person sees it who has none of the variables of a sandbox or an agent.
fn this_computer() -> Computer {
    Computer {
        variables: Default::default(),
        root: "/".into(),
        terminal: true,
    }
}

fn serve<S: Service + Send + 'static>(service: Arc<S>) -> SocketAddr {
    let server = Server::bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let at = server.address().unwrap();
    std::thread::spawn(move || server.serve(service));
    at
}

/// The last thing that the program says, with these variables only.
fn answer(args: &[&str], variables: &[(&str, &str)]) -> (Value, bool) {
    let output = Command::new(MINER)
        .env_clear()
        .envs(variables.iter().copied())
        .args(["mine", "--solo", "--json"])
        .args(args)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    let last = text.lines().last().unwrap();
    (serde_json::from_str(last).unwrap(), output.status.success())
}

/// Each refusal comes before the program looks for a card, so this needs none.
#[test]
fn no_mining_without_the_owner() {
    let place = place("no-mining-without-the-owner");
    let dir = place.join("mine");
    let at = dir.to_str().unwrap();
    let refused = |args: &[&str], variables: &[(&str, &str)], code: &str| {
        let (last, success) = answer(args, variables);
        assert_eq!(last["event"], "error", "{last}");
        assert_eq!(last["code"], code, "{args:?}: {last}");
        assert!(!success);
    };
    // Nobody would keep the hours. One hash more than a test is mining too.
    refused(&["--to", "rctn1x"], &[], "use_continuon_mine");
    let more = ["--to", "rctn1x", "--max-hashes", "16777217"];
    refused(&more, &[], "use_continuon_mine");

    let mine = |to: &str, more: &[&str], variables: &[(&str, &str)], code: &str| {
        let args = [&["--to", to, "--permission", at, "--control"], more].concat();
        refused(&args, variables, code);
    };
    mine("rctn1x", &[], &[], "permission_missing");
    let owner = allowed(&dir, &this_computer(), None).address;
    for name in ["CI", "CLAUDE_CODE_REMOTE"] {
        mine(&owner, &[], &[(name, "true")], "mining_forbidden_here");
    }
    mine("rctn1x", &[], &[], "beyond_permission");
    mine(&owner, &["--load", "38"], &[], "beyond_permission");
    // The same call within the limits gets further: it looks for the device.
    mine(
        &owner,
        &["--load", "37", "--device", "99"],
        &[],
        "no_device",
    );
    // A test needs no permission.
    refused(
        &[
            "--to",
            "rctn1x",
            "--max-hashes",
            "16777216",
            "--device",
            "99",
        ],
        &[],
        "no_device",
    );

    // Without `--permission` it is the directory of `continuon-mine`.
    std::fs::rename(&dir, place.join(".continuon-mine")).unwrap();
    let home = [("HOME", place.to_str().unwrap())];
    let args = ["--to", &owner, "--control", "--device", "99"];
    refused(&args, &home, "no_device");
}

/// `continuon-mine` starts the real program, which finds three blocks on a node of the local test network,
/// and then three shares in a pool.
/// A device that is no graphics card gets only short tests, so a script in between adds the limit.
/// A short test needs no permission, so the miner's own check of it is not part of this.
#[test]
#[ignore = "needs an OpenCL device. A processor with PoCL will do"]
fn both_programs_together() {
    let place = place("both-programs-together");
    let dir = place.join("mine");
    let permit = allowed(&dir, &this_computer(), None);
    let fs = DirFs::open(place.join("chain")).unwrap();
    let index = MemoryIndex::default();
    let store = REGTEST.open(fs, DEFAULT_SEGMENT_BYTES, index, Spending::REAL);
    let node = Node::new("regtest", GENESIS_ID, store.unwrap(), unix_now);
    let at = serve(Arc::new(node));

    let script = place.join("miner.sh");
    let text = format!("#!/bin/sh\nexec {MINER} \"$@\" --max-hashes 1000000\n");
    std::fs::write(&script, text).unwrap();
    std::fs::set_permissions(&script, PermissionsExt::from_mode(0o700)).unwrap();
    let setup = Setup {
        dir: dir.clone(),
        computer: this_computer(),
        node: place.join("no-such-node"),
        node_port: at.port(),
        miner: vec![script.to_str().unwrap().into()],
        device: Some(0),
        count: Some(3),
    };
    run(&setup, std::io::stdout(), &AtomicBool::new(false)).unwrap();
    let status = || -> Value {
        let text = std::fs::read_to_string(dir.join("status.json")).unwrap();
        serde_json::from_str(&text).unwrap()
    };
    let last = status();
    assert_eq!(last["reason"], "count_reached", "{last}");
    assert_eq!(last["blocks"], 3, "{last}");
    let info: Value = call(at, "getchaininfo", json!({})).unwrap();
    assert_eq!(info["height"], 3);
    let block: Value = call(at, "getblock", json!({ "height": 3 })).unwrap();
    let payee: wallet::text::Address = permit.address.parse().unwrap();
    let payee = wallet::file::to_hex(&payee.locking_digest);
    assert!(block["block"].as_str().unwrap().contains(&payee));

    let pool = Arc::new(Pool::open(&place.join("pool"), at, Rules::DEFAULT).unwrap());
    let maker = Arc::downgrade(&pool);
    std::thread::spawn(move || {
        while let Some(pool) = maker.upgrade() {
            if !pool.up_to_date().unwrap_or(true) {
                let _ = pool.refresh();
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    });
    let port = serve(pool).port();
    allowed(&dir, &this_computer(), Some(port));
    run(&setup, std::io::stdout(), &AtomicBool::new(false)).unwrap();
    let last = status();
    assert_eq!(last["reason"], "count_reached", "{last}");
    assert!(last["shares"].as_u64().unwrap() >= 3, "{last}");
    // What the miner remembers of the pool's log.
    assert!(dir.join(format!("pool-seen-{port}.json")).exists());
}
