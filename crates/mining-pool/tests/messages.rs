//! A pool program goes on when nobody can read its messages: the terminal is closed, the disk with the
//! file is full, or the program at the other end has stopped.

#[path = "../../devnet/tests/common/mod.rs"]
mod common;
mod parts;

use core_types::codec::Wire;
use mining_pool::journal::parse;
use mining_pool::ledger::Entry;
use mining_pool::miner::Miner;
use mining_pool::pool::LogPage;
use node_rpc::client::call;
use node_rpc::hex::Hex;
use node_rpc::jsonrpc::{result, Params, RpcError, Service};
use parts::{mine_alone, serve, start_node, Place};
use serde_json::value::RawValue;
use serde_json::{json, Value};
use std::io::{PipeReader, Write};
use std::net::{SocketAddr, TcpListener};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// A node that refuses one method, or answers it with a status of its own.
struct Moody {
    node: SocketAddr,
    says: Mutex<Option<(&'static str, Option<&'static str>)>>,
    said: AtomicUsize,
}

impl Service for Moody {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        let says = *self.says.lock().unwrap();
        if let Some((_, status)) = says.filter(|(about, _)| *about == method) {
            self.said.fetch_add(1, Ordering::SeqCst);
            return match status {
                Some(status) => result(&json!({ "status": status })),
                None => Err(RpcError::new(RpcError::INTERNAL, "not now")),
            };
        }
        let params: Value = params.read()?;
        call(self.node, method, params)
            .map_err(|e| RpcError::new(RpcError::INTERNAL, e.to_string()))
    }
}

/// Who reads the messages.
#[derive(Debug, Clone, Copy)]
enum Reader {
    /// It has gone, so every message fails.
    Gone,
    /// It is there and does not read, so a message waits for ever.
    Asleep,
}

/// `continuon-pool` with such a reader.
struct Program {
    child: Child,
    _reader: Option<PipeReader>,
}

impl Program {
    fn start(args: &[&str], reader: Reader) -> Program {
        let (read, mut write) = std::io::pipe().unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_continuon-pool"));
        command.args(args).stdout(Stdio::null());
        let child = command.stderr(write.try_clone().unwrap()).spawn().unwrap();
        let reader = match reader {
            Reader::Gone => None,
            Reader::Asleep => {
                let written = Arc::new(AtomicUsize::new(0));
                let count = written.clone();
                std::thread::spawn(move || {
                    while write.write(&[b'.'; 512]).is_ok() {
                        count.fetch_add(1, Ordering::SeqCst);
                    }
                });
                // Full as soon as nothing more goes in.
                let mut before = 0;
                eventually("the pipe is full", || {
                    std::thread::sleep(Duration::from_millis(200));
                    let now = written.load(Ordering::SeqCst);
                    std::mem::replace(&mut before, now) == now && now > 0
                });
                Some(read)
            }
        };
        Program {
            child,
            _reader: reader,
        }
    }
}

impl Drop for Program {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn eventually(what: &str, mut done: impl FnMut() -> bool) {
    let start = Instant::now();
    while !done() {
        assert!(start.elapsed() < Duration::from_secs(20), "never: {what}");
        std::thread::sleep(Duration::from_millis(20));
    }
}

fn free_port() -> SocketAddr {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.local_addr().unwrap()
}

struct Net {
    node: SocketAddr,
    moody: Arc<Moody>,
    pool: SocketAddr,
    program: Program,
    place: Place,
}

impl Net {
    fn new(name: &str, reader: Reader) -> Net {
        let place = Place::new(name);
        let node = start_node(&place.0.join("node"));
        let moody = Arc::new(Moody {
            node,
            says: Mutex::new(None),
            said: AtomicUsize::new(0),
        });
        let (pool, between) = (free_port(), serve(moody.clone()));
        let directory = place.0.join("pool");
        let ports = [pool, between].map(|at| at.port().to_string());
        let args = ["run", directory.to_str().unwrap(), &ports[0], &ports[1]];
        let program = Program::start(&args, reader);
        eventually("the pool answers", || {
            call::<Value>(pool, "getpoolinfo", json!({})).is_ok()
        });
        Net {
            node,
            moody,
            pool,
            program,
            place,
        }
    }

    fn says(&self, says: Option<(&'static str, Option<&'static str>)>) {
        *self.moody.says.lock().unwrap() = says;
        self.moody.said.store(0, Ordering::SeqCst);
    }

    /// At level 0, every share is a block.
    fn miner(&self) -> Miner {
        Miner::new(self.pool, [1; 32], 0, [0; 7])
    }

    fn height(&self) -> u64 {
        let info: Value = call(self.node, "getchaininfo", json!({})).unwrap();
        info["height"].as_u64().unwrap()
    }

    /// The height of the last job. Unlike a miner's question for work, this makes no new one.
    fn last_job(&self) -> u64 {
        let page: LogPage = call(self.pool, "getlog", json!({ "from": 0 })).unwrap();
        let entries = page.text.lines().map(|line| parse(line).unwrap());
        let mut heights = entries.filter_map(|entry| match entry {
            Entry::Job { height, .. } => Some(height),
            _ => None,
        });
        heights.next_back().unwrap()
    }

    fn runs(&mut self) -> bool {
        self.program.child.try_wait().unwrap().is_none()
    }
}

/// Its node is away for a moment. Afterwards the pool still makes a job for each new block by itself, as
/// miners on other computers need it.
fn jobs_go_on(reader: Reader) {
    let mut net = Net::new("messages-jobs", reader);
    assert_eq!(net.miner().step().unwrap().block.unwrap(), "active");
    net.says(Some(("getchaininfo", None)));
    eventually("a second look at the node", || {
        net.moody.said.load(Ordering::SeqCst) >= 2
    });
    net.says(None);
    let params = json!({ "block": Hex(mine_alone(net.node).encode()) });
    let _: Value = call(net.node, "submitblock", params).unwrap();
    assert_eq!(net.height(), 2);
    eventually("a job for block 3", || net.last_job() == 3);
    assert!(net.runs());
}

/// A found block comes second, which the pool tells its operator. The next one goes out.
fn blocks_go_on(reader: Reader) {
    let net = Net::new("messages-blocks", reader);
    let mut miner = net.miner();
    net.says(Some(("submitblock", Some("side_branch"))));
    assert_eq!(miner.step().unwrap().block.unwrap(), "side_branch");
    net.says(None);
    assert_eq!(miner.step().unwrap().block.unwrap(), "active");
    assert_eq!(net.height(), 1);
}

/// The disk takes no copy of a found block. It goes out all the same.
fn block_goes_out(reader: Reader) {
    let net = Net::new("messages-copy", reader);
    let folder = net.place.0.join("pool/unsent-blocks");
    std::fs::remove_dir(&folder).unwrap();
    std::fs::write(&folder, "").unwrap();
    assert_eq!(net.miner().step().unwrap().block.unwrap(), "active");
    assert_eq!(net.height(), 1);
}

/// The connection to a pool on another computer breaks. The miner's side tries again.
fn connects_again(reader: Reader) {
    let place = Place::new("messages-connect");
    let far = TcpListener::bind("127.0.0.1:0").unwrap();
    let name = format!("{}@{}", "ab".repeat(32), far.local_addr().unwrap());
    let directory = place.0.join("far");
    let ports = [free_port(), free_port()].map(|at| at.port().to_string());
    let args = ["connect", path(&directory), &name, &ports[0], &ports[1]];
    let _program = Program::start(&args, reader);
    far.set_nonblocking(true).unwrap();
    for _ in 0..3 {
        eventually("another connection", || far.accept().is_ok());
    }
}

fn path(path: &Path) -> &str {
    path.to_str().unwrap()
}

fn with_each(test: fn(Reader)) {
    [Reader::Gone, Reader::Asleep].into_iter().for_each(test);
}

#[test]
fn unread_messages_do_not_stop_jobs() {
    with_each(jobs_go_on);
}

#[test]
fn unread_messages_do_not_stop_later_blocks() {
    with_each(blocks_go_on);
}

#[test]
fn unread_messages_do_not_lose_a_block() {
    with_each(block_goes_out);
}

#[test]
fn unread_messages_do_not_stop_connections() {
    with_each(connects_again);
}
