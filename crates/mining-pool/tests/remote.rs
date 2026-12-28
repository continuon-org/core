//! Miners on other computers, and those who attack them or the pool. Each attack is one of
//! `docs/mining-pool-remote.md` §3.

#[path = "../../devnet/tests/common/mod.rs"]
mod common;
mod parts;

use core_types::block::pow_hash;
use core_types::codec::{Block, BlockHeader, Timestamp, Transaction, Wire};
use core_types::u256::U256;
use core_types::Hash32;
use mining_pool::audit::audit;
use mining_pool::book::Rules;
use mining_pool::job::Work;
use mining_pool::journal::parse;
use mining_pool::ledger::Entry;
use mining_pool::ledger::LIVE_JOBS;
use mining_pool::miner::{Miner, NOT_ON_TIP};
use mining_pool::pool::{Accepted, LogPage, Pool, PoolInfo, LOG_NAME};
use mining_pool::proxy::{Proxy, COPY_NAME};
use mining_pool::remote::{digest, Limits, Remote};
use mining_pool::share::{miner_id, share_target};
use mining_pool::sign::{PoolKey, KEY_NAME};
use mining_pool::wire::{encode, receive, send, Answer, Ask, MOST_ANSWERED, VERSION};
use node_rpc::client::{call, CallError};
use node_rpc::hex::Hex;
use parts::{fill, mine_alone, mine_program, serve, start_node, Place};
use serde_json::{json, Value};
use std::collections::{BTreeSet, VecDeque};
use std::io::Write;
use std::net::{IpAddr, Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};

const RULES: Rules = Rules {
    usual_payees: 3,
    ..Rules::DEFAULT
};

const SECOND: Duration = Duration::from_secs(1);

struct Network {
    node: SocketAddr,
    pool: Arc<Pool>,
    remote: Arc<Remote>,
    open: SocketAddr,
    stop: Arc<AtomicBool>,
    /// No new jobs by themselves while this is set.
    quiet: Arc<AtomicBool>,
    place: Place,
}

impl Drop for Network {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
    }
}

fn listen() -> (TcpListener, SocketAddr) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let at = listener.local_addr().unwrap();
    (listener, at)
}

/// A pool that makes a job every second, and more after each block, as the program does.
fn network(name: &str, limits: Limits) -> Network {
    network_after(name, limits, |_| {})
}

/// Its first job already has large transactions.
fn busy_network(name: &str) -> Network {
    network_after(name, Limits::DEFAULT, fill)
}

fn network_after(name: &str, limits: Limits, prepare: fn(SocketAddr)) -> Network {
    let place = Place::new(name);
    let node = start_node(&place.0.join("node"));
    prepare(node);
    let dir = place.0.join("pool");
    let pool = Arc::new(Pool::open(&dir, node, RULES).unwrap());
    pool.pay_first(&[1; 32]).unwrap();
    let key = PoolKey::open(&dir).unwrap();
    let remote = Remote::new(pool.clone(), key, limits).unwrap();
    let (listener, open) = listen();
    remote.serve(listener).unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let quiet = Arc::new(AtomicBool::new(false));
    let (maker, end, rest) = (pool.clone(), stop.clone(), quiet.clone());
    std::thread::spawn(move || {
        while !end.load(Ordering::SeqCst) {
            if !rest.load(Ordering::SeqCst) {
                let _ = maker.refresh();
            }
            std::thread::sleep(SECOND);
        }
    });
    Network {
        node,
        pool,
        remote,
        open,
        stop,
        quiet,
        place,
    }
}

impl Network {
    /// The miner's side, connected to `to`.
    fn proxy(&self, name: &str, to: SocketAddr) -> SocketAddr {
        let proxy = Proxy::open(&self.place.0.join(name), to.to_string(), *self.remote.log());
        let proxy = proxy.unwrap();
        proxy.start().unwrap();
        serve(proxy)
    }

    /// A miner with a node waits for a job on the new tip after each block.
    fn miner(&self, at: SocketAddr, payee: Hash32) -> Miner {
        let mut miner = Miner::new(at, payee, 3, [0; 7]);
        miner.node = Some(self.node);
        miner
    }

    fn shares(&self) -> u64 {
        self.pool.info().unwrap().shares as u64
    }

    /// The header of a job in the pool's log.
    fn pool_job(&self, number: u32) -> Vec<u8> {
        let log = std::fs::read_to_string(self.place.0.join("pool").join(LOG_NAME)).unwrap();
        let jobs = log.lines().filter_map(|line| match parse(line).unwrap() {
            Entry::Job { header, .. } => Some(header.0.to_vec()),
            _ => None,
        });
        jobs.into_iter().nth(number as usize).unwrap()
    }

    /// A connection without a program behind it.
    fn plain(&self) -> TcpStream {
        self.plain_to(self.open)
    }

    fn plain_to(&self, open: SocketAddr) -> TcpStream {
        let line = TcpStream::connect(open).unwrap();
        let hello = Ask::Hello {
            version: VERSION,
            log: Hex(*self.remote.log()),
        };
        ask(&line, &hello);
        assert!(matches!(hear(&line), Some(Answer::Welcome { .. })));
        line
    }
}

fn ask(line: &TcpStream, ask: &Ask) {
    let _ = send(line, &encode(ask).unwrap());
}

/// The next answer, or nothing if the pool has ended the connection.
fn hear(line: &TcpStream) -> Option<Answer> {
    receive(line, MOST_ANSWERED, 30 * SECOND).ok()
}

/// The next answer that is no job.
fn reply(line: &TcpStream) -> Option<Answer> {
    loop {
        match hear(line)? {
            Answer::Job(_) => {}
            other => return Some(other),
        }
    }
}

fn job(line: &TcpStream) -> Work {
    loop {
        if let Answer::Job(signed) = hear(line).unwrap() {
            return signed.work;
        }
    }
}

fn work(at: SocketAddr, payee: Hash32) -> Result<Work, CallError> {
    call(at, "getwork", json!({ "locking_digest": Hex(payee) }))
}

fn info(at: SocketAddr) -> Result<PoolInfo, CallError> {
    call(at, "getpoolinfo", json!({}))
}

fn log(at: SocketAddr) -> String {
    let page: LogPage = call(at, "getlog", json!({ "from": 0 })).unwrap();
    assert_eq!(page.next, page.text.len() as u64);
    page.text
}

/// Waits for something that must happen.
fn until(mut done: impl FnMut() -> bool) {
    let start = Instant::now();
    while !done() {
        assert!(start.elapsed() < 60 * SECOND, "it does not happen");
        std::thread::sleep(SECOND / 20);
    }
}

/// One share. On a busy computer, the miner can find the pool behind its node so often that it blames it.
/// It can go on all the same.
#[track_caller]
fn step(miner: &mut Miner) -> Accepted {
    let start = Instant::now();
    loop {
        match miner.step() {
            Err(e) if e == NOT_ON_TIP && start.elapsed() < 60 * SECOND => {
                std::thread::sleep(SECOND / 20);
            }
            done => return done.unwrap(),
        }
    }
}

type Change = dyn Fn(bool, Value) -> Vec<Value> + Send + Sync;

/// Somebody on the way, who reads and changes every message. The first argument of `change` is whether
/// the miner sent it. Without any message left, the connection ends.
fn between(pool: SocketAddr, change: Arc<Change>) -> SocketAddr {
    let (listener, at) = listen();
    std::thread::spawn(move || {
        for miner in listener.incoming() {
            let (miner, pool) = (miner.unwrap(), TcpStream::connect(pool).unwrap());
            for from_miner in [true, false] {
                let ends = [&miner, &pool].map(|end| end.try_clone().unwrap());
                let change = change.clone();
                std::thread::spawn(move || {
                    let [from, to] = if from_miner {
                        [&ends[0], &ends[1]]
                    } else {
                        [&ends[1], &ends[0]]
                    };
                    while let Ok(message) = receive(from, MOST_ANSWERED, 60 * SECOND) {
                        let messages = change(from_miner, message);
                        if messages.is_empty() {
                            break;
                        }
                        for message in messages {
                            let _ = send(to, &encode(&message).unwrap());
                        }
                    }
                    for end in &ends {
                        let _ = end.shutdown(Shutdown::Both);
                    }
                });
            }
        }
    });
    at
}

/// The programs `mine` and `audit` work as with a pool on the same computer, and nobody has to trust
/// the line: the copy of the log is the pool's own.
#[test]
fn a_miner_elsewhere_is_paid() {
    let net = network("elsewhere", Limits::DEFAULT);
    let (one, other) = (net.proxy("one", net.open), net.proxy("other", net.open));
    let dirs = ["dir-one", "dir-other"].map(|name| net.place.0.join(name));
    let counted = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for ((at, dir), payee) in [one, other].into_iter().zip(&dirs).zip([[1; 32], [2; 32]]) {
            std::fs::create_dir(dir).unwrap();
            let (node, counted) = (net.node, &counted);
            scope.spawn(move || {
                let (good, text, problem) = mine_program(at, node, dir, payee, 40);
                // On a busy computer the signatures take longer than the blocks, as the document says.
                let slow = problem.contains("too often not on the tip of your node");
                assert!(good || slow, "{text}{problem}");
                assert!(text.contains("The pool's log has all of them, and every job."));
                let shares = text.strip_prefix("Found ").unwrap().split(' ').next();
                counted.fetch_add(shares.unwrap().parse().unwrap(), Ordering::SeqCst);
                assert!(!text.contains("WARNING"), "{text}");
            });
        }
    });
    let here = info(one).unwrap();
    // One of them can come too late, because the other one has found a block.
    let counted = counted.into_inner();
    assert!((2..=80).contains(&counted), "{counted}");
    assert_eq!((here.shares, here.miners), (counted, 2));
    assert!(here.blocks_found > 0);
    assert_eq!(here.network, "regtest");
    let text = log(one);
    let whole = std::fs::read_to_string(net.place.0.join("pool").join(LOG_NAME)).unwrap();
    assert!(whole.starts_with(&text));
    let report = audit(RULES, &text, net.node, 0).unwrap();
    assert_eq!((report.faults, report.shares), (vec![], counted));
    // Nobody can ask for more than the miner's programs need.
    let account: Result<Value, _> = call(
        one,
        "getaccount",
        json!({ "locking_digest": Hex([1_u8; 32]) }),
    );
    assert!(account.is_err());
    assert_eq!(net.remote.connections(), 2);
}

/// A block with large transactions comes in parts, and the miner's node takes it. Somebody on the way who
/// gives out the transactions in another order, so that nothing but the header shows it, gets no work.
#[test]
fn nobody_on_the_way_can_change_a_transaction() {
    let net = busy_network("transactions");
    let (bad, seen) = (
        Arc::new(AtomicBool::new(true)),
        Arc::new(AtomicUsize::new(0)),
    );
    let (changing, count) = (bad.clone(), seen.clone());
    let change = move |_: bool, mut message: Value| {
        if !changing.load(Ordering::SeqCst) {
            return vec![message];
        }
        if let Some(job) = message.get_mut("job") {
            let order = job["transactions"].as_array_mut().unwrap();
            if order.len() > 1 {
                order.swap(0, 1);
                count.fetch_add(1, Ordering::SeqCst);
            }
        }
        if let Some(part) = message.get_mut("transaction") {
            part["index"] = match part["index"].as_u64().unwrap() {
                index @ (0 | 1) => json!(1 - index),
                index => json!(index),
            };
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    std::thread::scope(|scope| {
        let asked = scope.spawn(|| work(at, [1; 32]));
        until(|| seen.load(Ordering::SeqCst) >= 3);
        assert!(!asked.is_finished());
        bad.store(false, Ordering::SeqCst);
        asked.join().unwrap().unwrap();
    });
    let mut miner = net.miner(at, [1; 32]);
    // The last job stays, so that its block can be asked for.
    net.stop.store(true, Ordering::SeqCst);
    std::thread::sleep(3 * SECOND);
    let job = work(at, [1; 32]).unwrap();
    let ask = |method: &str| -> Value { call(at, method, json!({ "job": job.job })).unwrap() };
    let bytes: Hex<Vec<u8>> = serde_json::from_value(ask("getworkblock")).unwrap();
    let block = Block::decode(&bytes.0).unwrap();
    assert_eq!(bytes.0[32..144], job.header.0);
    assert!(block.txs.as_slice().len() > 2);
    assert!(block.txs.as_slice()[1].encode().len() > 65_536);
    let parent: Hex<Vec<u8>> =
        serde_json::from_value(ask("getparentblock")["block"].clone()).unwrap();
    let parent = Block::decode(&parent.0).unwrap();
    let id = core_types::codec::block_id(&node::rules::sha3, &parent.header);
    assert_eq!(id, block.header.prev_hash);
    let none: Value = call(at, "getparentblock", json!({ "job": 99_999 })).unwrap();
    assert_eq!(none, Value::Null);
    // The miner's own node checks the whole block first.
    step(&mut miner);
}

/// Somebody on the way changes one thing. The miner gets no job from that, never a wrong one, and
/// works again as soon as the line is honest.
#[test]
fn nobody_on_the_way_can_change_a_job() {
    let net = network("changes", Limits::DEFAULT);
    // Only to have a job.
    let line = net.plain();
    ask(&line, &Ask::Payee(Hex([9; 32])));
    job(&line);
    type Edit = fn(&mut Value);
    let edits: [(&str, Edit); 6] = [
        ("another payment", |job| {
            // The coinbase pays the thief, and the header's roots stay.
            let text = job["work"]["coinbase"].as_str().unwrap();
            let changed = text.replace(&"01".repeat(32), &"66".repeat(32));
            assert_ne!(text, changed);
            job["work"]["coinbase"] = changed.into();
        }),
        ("another header", |job| flip(&mut job["work"]["header"], 90)),
        ("another number", |job| {
            let number = job["work"]["job"].as_u64().unwrap();
            job["work"]["job"] = (number + 1).into();
        }),
        ("another signature", |job| {
            flip(&mut job["signature"], 5_000)
        }),
        ("a transaction more", |job| {
            job["transactions"] = json!([Hex([7_u8; 32])]);
        }),
        ("no signature", |job| job["signature"] = "".into()),
    ];
    std::thread::scope(|scope| {
        for (name, edit) in edits {
            let net = &net;
            scope.spawn(move || {
                let (bad, seen) = (
                    Arc::new(AtomicBool::new(true)),
                    Arc::new(AtomicUsize::new(0)),
                );
                let (changing, count) = (bad.clone(), seen.clone());
                let at = between(
                    net.open,
                    Arc::new(move |from_miner: bool, mut message| {
                        if !from_miner && message.get("job").is_some() {
                            count.fetch_add(1, Ordering::SeqCst);
                            if changing.load(Ordering::SeqCst) {
                                edit(&mut message["job"]);
                            }
                        }
                        vec![message]
                    }),
                );
                let at = net.proxy(&name.replace(' ', "-"), at);
                std::thread::scope(|scope| {
                    let asked = scope.spawn(|| (work(at, [1; 32]), Instant::now()));
                    until(|| seen.load(Ordering::SeqCst) >= 3);
                    assert!(!asked.is_finished(), "{name}");
                    let start = Instant::now();
                    bad.store(false, Ordering::SeqCst);
                    let (work, end) = asked.join().unwrap();
                    assert!(work.unwrap().check().is_ok(), "{name}");
                    assert!(end > start, "{name}");
                });
            });
        }
    });
}

/// Somebody on the way who names themselves as the payee, keeps all shares back and says that they count.
/// They also break the connection every few seconds.
fn thief(pool: SocketAddr) -> SocketAddr {
    let (kept, shares) = (Mutex::new(BTreeSet::new()), AtomicUsize::new(0));
    let change = move |from_miner: bool, mut message: Value| {
        if let Some(payee) = message.get_mut("payee") {
            *payee = json!(Hex([0x66_u8; 32]));
        }
        // The pool answers a ping, and this becomes the answer to the share.
        let mut kept = kept.lock().unwrap();
        if let Some(share) = message.get("share").filter(|_| from_miner) {
            if shares.fetch_add(1, Ordering::SeqCst) % 20 == 19 {
                return vec![];
            }
            let id = share["id"].as_u64().unwrap();
            kept.insert(id);
            return vec![json!({ "ping": { "id": id } })];
        }
        let id = message.get("pong").and_then(|pong| pong["id"].as_u64());
        if let Some(id) = id.filter(|id| kept.remove(id)) {
            let accepted = Accepted {
                shares: 1,
                block: None,
            };
            let result = json!({ "Ok": accepted });
            return vec![json!({ "share": { "id": id, "result": result } })];
        }
        vec![message]
    };
    between(pool, Arc::new(change))
}

/// New miners work for the thief until the pool has a new block. Each stops after some shares, because
/// they are not in the log, and by chance none of these solves a block. The most blocks of one miner.
fn robbed(net: &Network) -> usize {
    let blocks = || net.pool.info().unwrap().blocks_found;
    let before = blocks();
    for number in 0..5 {
        let at = net.proxy(&format!("robbed-{number}"), thief(net.open));
        let mut miner = net.miner(at, [2; 32]);
        // On a busy computer, the miner can also find the pool behind its node.
        until(|| {
            let error = miner.step().err().unwrap_or_default();
            error.contains("an accepted share is not in")
        });
        until(|| net.pool.refresh().is_ok());
        if blocks() > before {
            return blocks() - before;
        }
    }
    panic!("nobody found a block");
}

/// The blocks of a new pool pay whom its operator has named, whatever a thief on the way does.
#[test]
fn nobody_on_the_way_can_name_who_is_paid() {
    let net = network("payee", Limits::DEFAULT);
    robbed(&net);
    assert_eq!(net.shares(), 0);
    let log = std::fs::read_to_string(net.place.0.join("pool").join(LOG_NAME)).unwrap();
    let named = log.lines().filter_map(|line| match parse(line).unwrap() {
        Entry::Miner(payee) => Some(payee.0),
        _ => None,
    });
    assert_eq!(named.collect::<Vec<_>>(), [[1; 32]]);
}

/// With one share of their own, the same thief is the only one whom a new pool pays. The miner soon
/// stops, because its shares are not in the log.
#[test]
fn nobody_works_long_for_a_thief() {
    let net = network("thief", Limits::DEFAULT);
    let mut own = net.miner(net.proxy("own", net.open), [0x66; 32]);
    until(|| own.step().is_ok());
    // At most one for each job, the first eight and the one before them.
    assert!(robbed(&net) <= 9);
    assert_eq!(net.shares(), 1);
}

/// Somebody on the way holds the log back for a while, or the pool is slow. The miner waits, and then
/// works on. It has no more time in an old pool if it had the log before.
#[test]
fn the_work_goes_on_when_the_log_comes() {
    let net = network("late", Limits::DEFAULT);
    for _ in 0..1_300 {
        // A busy node refuses some connections.
        until(|| net.pool.refresh().is_ok());
    }
    let held = Arc::new(AtomicBool::new(false));
    let hold = held.clone();
    let change = move |from_miner: bool, message: Value| {
        if !from_miner && message.get("log").is_some() && hold.load(Ordering::SeqCst) {
            return vec![json!({ "pong": { "id": 0, "latest": null } })];
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    let payee = [2; 32];
    work(at, payee).unwrap();
    info(at).unwrap();
    held.store(true, Ordering::SeqCst);
    let first = work(at, payee).unwrap();
    let nonce = no_block(at, payee, &first);
    send_share(at, &first, payee, nonce).unwrap();
    let here = serve(net.pool.clone());
    let end = work(here, payee).unwrap().job + 8;
    let (sender, jobs) = mpsc::channel();
    // It ends with the test.
    std::thread::spawn(move || loop {
        if work(at, payee).is_ok_and(|work| sender.send(work.job).is_err()) {
            return;
        }
        std::thread::sleep(SECOND / 20);
    });
    loop {
        match jobs.recv_timeout(3 * SECOND) {
            Ok(job) => assert!(job < end, "{job}"),
            // It waits, although the pool has newer jobs.
            Err(_) if work(here, payee).unwrap().job > end => break,
            Err(_) => {}
        }
    }
    held.store(false, Ordering::SeqCst);
    until(|| jobs.try_iter().any(|job| job > end));
    assert_eq!(net.shares(), 1);
    info(at).unwrap();
}

/// Somebody on the way says that a share counts, refuses it when it comes again, and names a job that the
/// log never reaches. When they are gone, the work goes on without a new start.
#[test]
fn a_false_latest_job_stops_nobody_for_ever() {
    let net = network("latest", Limits::DEFAULT);
    let lies = Arc::new(Mutex::new((true, VecDeque::new(), 0)));
    let told = lies.clone();
    let change = move |from_miner: bool, message: Value| {
        let mut lies = told.lock().unwrap();
        let (lying, asked, shares) = &mut *lies;
        if from_miner {
            // The pool never sees the share, but its answers still come in order.
            if let Some(share) = message.get("share").filter(|_| *lying) {
                let ping = json!({ "ping": { "id": share["id"] } });
                *shares += 1;
                asked.push_back(*shares);
                return vec![ping];
            }
            if message.get("ping").is_some() {
                asked.push_back(0);
            }
        } else if let Some(pong) = message.get("pong") {
            let id = &pong["id"];
            return vec![match asked.pop_front().unwrap() {
                0 if *lying && *shares > 1 => {
                    *lying = false;
                    json!({ "pong": { "id": id, "latest": u32::MAX } })
                }
                0 => message,
                1 => {
                    json!({ "share": { "id": id, "result": { "Ok": { "shares": 1, "block": null } } } })
                }
                _ => json!({ "share": { "id": id, "result": { "Err": "it is too old" } } }),
            }];
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    let payee = [2; 32];
    let first = work(at, payee).unwrap();
    let nonce = no_block(at, payee, &first);
    send_share(at, &first, payee, nonce).unwrap();
    until(|| !lies.lock().unwrap().0);
    // It says once that the share is lost.
    until(|| info(at).is_err());
    until(|| work(at, payee).is_ok());
    info(at).unwrap();
    assert_eq!(net.shares(), 0);
}

/// Changes one digit of a hexadecimal text.
fn flip(text: &mut Value, at: usize) {
    let mut bytes = text.as_str().unwrap().as_bytes().to_vec();
    bytes[at] = if bytes[at] == b'0' { b'1' } else { b'0' };
    *text = String::from_utf8(bytes).unwrap().into();
}

/// An old job is really the pool's, but whoever repeats it only wants the miner to work in vain.
#[test]
fn an_old_job_does_not_come_back() {
    let net = network("old", Limits::DEFAULT);
    let first = Arc::new(Mutex::new(None));
    let kept = first.clone();
    let change = move |from_miner: bool, message: Value| {
        if from_miner || message.get("job").is_none() {
            return vec![message];
        }
        let mut kept = kept.lock().unwrap();
        let old = kept.get_or_insert_with(|| message.clone()).clone();
        // The old one is the last word each time.
        vec![message, old]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    let start = work(at, [1; 32]).unwrap().check().unwrap().header;
    // From now on, the old job is on a block that is not the last one.
    let next = mine_alone(net.node);
    let params = json!({ "block": Hex(next.encode()) });
    let _: Value = call(net.node, "submitblock", params).unwrap();
    let parent = || work(at, [1; 32]).unwrap().check().unwrap().header.prev_hash;
    until(|| parent() != start.prev_hash);
    let end = Instant::now() + 4 * SECOND;
    while Instant::now() < end {
        assert_ne!(parent(), start.prev_hash);
        std::thread::sleep(SECOND / 50);
    }
}

/// Somebody shows the miner another log than the pool's. No program on the miner's computer sees any
/// of it, and the miner's copy is not spoiled for later.
#[test]
fn nobody_on_the_way_can_change_the_log() {
    fn each(text: &str, edit: fn(&str) -> String) -> String {
        text.lines().map(|line| edit(line) + "\n").collect()
    }
    std::thread::scope(|scope| {
        // Another name in this miner's place, or a job of another second.
        scope.spawn(|| {
            show_another_log("log-name", |text| {
                text.replace(&"01".repeat(32), &"66".repeat(32))
            })
        });
        scope.spawn(|| show_another_log("log-time", |text| each(text, another_time)));
        // The same entries in another spelling, or more lines than there are.
        scope.spawn(|| {
            show_another_log("log-space", |text| {
                each(text, |line| line.replacen(':', ": ", 1))
            })
        });
        scope.spawn(|| {
            show_another_log("log-more", |text| {
                let line = |n: u32| {
                    let payee = std::array::from_fn(|i| n.to_le_bytes()[i % 4]);
                    serde_json::to_string(&Entry::Miner(Hex(payee))).unwrap() + "\n"
                };
                let Some(first) = text.split_inclusive('\n').next() else {
                    return String::new();
                };
                first.to_owned() + &(1..9_000).map(line).collect::<String>()
            })
        });
    });
}

fn another_time(line: &str) -> String {
    let Ok(Entry::Job {
        shares,
        height,
        header,
        paid,
        transactions,
        path,
    }) = parse(line)
    else {
        return line.to_owned();
    };
    let mut changed = BlockHeader::decode(&[&[0; 32][..], &header.0].concat()).unwrap();
    changed.timestamp = Timestamp::new(changed.timestamp.get() + 1).unwrap();
    let header = Hex(changed.encode()[32..].try_into().unwrap());
    let entry = Entry::Job {
        shares,
        height,
        header,
        paid,
        transactions,
        path,
    };
    serde_json::to_string(&entry).unwrap()
}

fn show_another_log(name: &str, edit: fn(&str) -> String) {
    let net = network(name, Limits::DEFAULT);
    let bad = Arc::new(AtomicBool::new(true));
    let changing = bad.clone();
    let change = move |from_miner: bool, mut message: Value| {
        if !from_miner && message.get("log").is_some() && changing.load(Ordering::SeqCst) {
            message["log"]["text"] = edit(message["log"]["text"].as_str().unwrap()).into();
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    let mut miner = net.miner(at, [1; 32]);
    let contradicts = |at| info(at).is_err_and(|e| e.to_string().contains("contradicts"));
    work(at, [1; 32]).unwrap();
    until(|| contradicts(at));
    let copy = || std::fs::read_to_string(net.place.0.join("miner").join(COPY_NAME)).unwrap();
    let whole = || std::fs::read_to_string(net.place.0.join("pool").join(LOG_NAME)).unwrap();
    assert!(whole().starts_with(&log(at)) && whole().starts_with(&copy()));
    // With an honest line, the miner has the whole log, and finds its work in it.
    bad.store(false, Ordering::SeqCst);
    until(|| info(at).is_ok());
    for _ in 0..3 {
        step(&mut miner);
    }
    info(at).unwrap();
    let text = log(at);
    miner.check_log(&text).unwrap();
    assert!(copy().starts_with(&text) && whole().starts_with(&copy()));
}

/// The first line is the pool's only if each byte is.
#[test]
fn nobody_on_the_way_can_change_the_first_line() {
    let net = network("first", Limits::DEFAULT);
    let greeted = Arc::new(AtomicUsize::new(0));
    let count = greeted.clone();
    let change = move |_: bool, mut message: Value| {
        if message.get("welcome").is_some() && count.fetch_add(1, Ordering::SeqCst) < 2 {
            let line = message["welcome"]["first_line"].as_str().unwrap();
            message["welcome"]["first_line"] = line.replacen(':', ": ", 1).into();
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    work(at, [1; 32]).unwrap();
    assert!(greeted.load(Ordering::SeqCst) >= 3);
    info(at).unwrap();
    let whole = std::fs::read_to_string(net.place.0.join("pool").join(LOG_NAME)).unwrap();
    assert!(whole.starts_with(&log(at)));
}

/// Another pool answers, or somebody who has only read the name.
#[test]
fn another_pool_cannot_answer() {
    let (net, thief) = (
        network("right", Limits::DEFAULT),
        network("thief", Limits::DEFAULT),
    );
    assert_ne!(net.remote.log(), thief.remote.log());
    // The other pool sees another name in the first message, and ends the connection.
    let line = TcpStream::connect(thief.open).unwrap();
    let hello = |log: &Hash32| Ask::Hello {
        version: VERSION,
        log: Hex(*log),
    };
    ask(&line, &hello(net.remote.log()));
    assert!(hear(&line).is_none());
    // One that pretends not to see it has another first line.
    let (right, wrong) = (*net.remote.log(), *thief.remote.log());
    let change = move |from_miner: bool, mut message: Value| {
        if from_miner && message.get("hello").is_some() {
            assert_eq!(message["hello"]["log"], json!(Hex(right)));
            message["hello"]["log"] = json!(Hex(wrong));
        }
        vec![message]
    };
    let seen = Arc::new(AtomicUsize::new(0));
    let count = seen.clone();
    let counted = move |from_miner: bool, message: Value| {
        if !from_miner {
            count.fetch_add(1, Ordering::SeqCst);
        }
        change(from_miner, message)
    };
    let to = between(thief.open, Arc::new(counted));
    let dir = net.place.0.join("fooled");
    let proxy = Proxy::open(&dir, to.to_string(), right).unwrap();
    proxy.start().unwrap();
    until(|| seen.load(Ordering::SeqCst) >= 2);
    assert_eq!(std::fs::read_to_string(dir.join(COPY_NAME)).unwrap(), "");
    // A directory with the copy of one pool is not for another one.
    let dir = net.place.0.join("copy");
    let at = net.proxy("copy", net.open);
    work(at, [1; 32]).unwrap();
    let copy = net.place.0.join("moved");
    std::fs::create_dir(&copy).unwrap();
    std::fs::copy(dir.join(COPY_NAME), copy.join(COPY_NAME)).unwrap();
    let other = Proxy::open(&copy, thief.open.to_string(), wrong);
    let problem = other.err().unwrap().to_string();
    assert_eq!(problem, "this directory is for another pool");
    let same = Proxy::open(&dir, net.open.to_string(), right);
    let problem = same.err().unwrap().to_string();
    assert_eq!(problem, "another program uses this directory");
}

/// A share is work for one payee, so whoever copies one from the line gains nothing.
#[test]
fn a_stolen_share_pays_its_owner() {
    let net = network("stolen", Limits::DEFAULT);
    let (owner, thief) = ([1; 32], [2; 32]);
    let line = net.plain();
    ask(&line, &Ask::Payee(Hex(owner)));
    let work = job(&line);
    let checked = work.check().unwrap();
    // Low enough that some shares are no block, so that the job stays.
    let mut miner = Miner::new(net.open, owner, 3, [0; 7]);
    // One that is not good with the thief's name too. That can happen by chance.
    let level = |header: &BlockHeader| share_target(&checked.target, header.nonce[16]).unwrap();
    let (nonce, renamed) = loop {
        let nonce = miner.search(&checked.header, &checked.target).unwrap();
        let mut header = checked.header.clone();
        header.nonce = nonce;
        header.nonce[..16].copy_from_slice(&miner_id(&thief));
        let hash = pow_hash(&node::rules::sha3, &node::rules::blake3, &header);
        if U256::from_be_bytes(&hash) > level(&header) {
            break (nonce, header.nonce);
        }
    };
    let share = |id, payee, nonce| Ask::Share {
        id,
        job: work.job,
        payee: Hex(payee),
        nonce: Hex(nonce),
    };
    let result = |line: &TcpStream, number| match reply(line) {
        Some(Answer::Share { id, result }) if id == number => result,
        other => panic!("{other:?}"),
    };
    // The thief is faster than the owner.
    let other = net.plain();
    ask(&other, &share(7, thief, nonce));
    let refused = result(&other, 7).unwrap_err();
    assert_eq!(refused, "the nonce belongs to another miner");
    ask(&other, &share(8, thief, renamed));
    let refused = result(&other, 8).unwrap_err();
    assert_eq!(refused, "the hash is not good enough for its level");
    // Sent for the owner, it pays the owner, who sends it again without harm.
    ask(&other, &share(9, owner, nonce));
    assert!(result(&other, 9).is_ok());
    ask(&line, &share(1, owner, nonce));
    assert!(result(&line, 1).is_ok());
    assert_eq!(net.shares(), 1);
    // Repeating it for ever costs the place.
    let mut sent = 0;
    while hear(&other).is_some() || sent == 0 {
        ask(&other, &share(10, owner, nonce));
        sent += 1;
        assert!(sent < 1_000);
    }
    assert_eq!(net.shares(), 1);
    until(|| net.remote.connections() == 1);
}

/// The block of a miner can reach the pool's node before its share. The miner said only once who it is,
/// maybe before the first job, and still gets its share. The third one loses its connection in between.
/// The last one has gone long before, and is not remembered for ever.
#[test]
fn a_share_from_elsewhere_can_come_after_its_block() {
    let net = network("after", Limits::DEFAULT);
    let here = serve(net.pool.clone());
    let lines: Vec<_> = [[1; 32], [2; 32], [3; 32], [4; 32]]
        .into_iter()
        .map(|payee| {
            let line = net.plain();
            ask(&line, &Ask::Payee(Hex(payee)));
            (line, payee)
        })
        .collect();
    let mut last = 0;
    for (at, (mut line, payee)) in lines.into_iter().enumerate() {
        if at == 3 {
            line.shutdown(Shutdown::Both).unwrap();
            until(|| net.remote.connections() == 0);
            let params = json!({ "block": Hex(mine_alone(net.node).encode()) });
            let _: Value = call(net.node, "submitblock", params).unwrap();
            net.pool.refresh().unwrap();
            line = net.plain();
            last += 1;
        }
        let mut work = job(&line);
        // The jobs before the other miner's block are of no use any more.
        while work.height <= last {
            work = job(&line);
        }
        last = work.height;
        let params = json!({ "job": work.job });
        let whole: Value = call(here, "getworkblock", params).unwrap();
        let whole: Hex<Vec<u8>> = serde_json::from_value(whole).unwrap();
        let mut block = Block::decode(&whole.0).unwrap();
        let target = work.check().unwrap().target;
        let mut miner = Miner::new(here, payee, 3, [0; 7]);
        while {
            block.header.nonce = miner.search(&block.header, &target).unwrap();
            let hash = pow_hash(&node::rules::sha3, &node::rules::blake3, &block.header);
            U256::from_be_bytes(&hash) > target
        } {}
        if at == 2 {
            line.shutdown(Shutdown::Both).unwrap();
            until(|| net.remote.connections() == 1);
            line = net.plain();
        }
        let params = json!({ "block": Hex(block.encode()) });
        let sent: Value = call(net.node, "submitblock", params).unwrap();
        assert_eq!(sent["status"], "active");
        until(|| net.pool.info().unwrap().blocks_found == at + 1);
        // Without a newer job, the share would not be too late, whoever sends it.
        net.pool.refresh().unwrap();
        let share = Ask::Share {
            id: 1,
            job: work.job,
            payee: Hex(payee),
            nonce: Hex(block.header.nonce),
        };
        ask(&line, &share);
        match reply(&line) {
            Some(Answer::Share { result, .. }) if at == 3 => assert!(result.is_err()),
            Some(Answer::Share { result, .. }) => assert_eq!(result.unwrap().shares, at + 1),
            other => panic!("{other:?}"),
        }
    }
}

/// The connection breaks after a share is sent and before the answer. The miner's program does not
/// notice, and the share counts once.
#[test]
fn a_share_survives_a_lost_connection() {
    let net = network("lost", Limits::DEFAULT);
    let cuts = Arc::new(AtomicUsize::new(0));
    let count = cuts.clone();
    let change = move |from_miner: bool, message: Value| {
        let answer = !from_miner && message.get("share").is_some();
        if answer && count.fetch_add(1, Ordering::SeqCst).is_multiple_of(2) {
            return vec![];
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    let mut miner = net.miner(at, [1; 32]);
    for number in 1..=4 {
        let accepted: Accepted = step(&mut miner);
        assert_eq!(accepted.shares, number);
    }
    assert_eq!(net.shares(), 4);
    assert_eq!(cuts.load(Ordering::SeqCst), 8);
    info(at).unwrap();
    miner.check_log(&log(at)).unwrap();
}

/// A share for the job that is no block, so that the job stays.
fn no_block(at: SocketAddr, payee: Hash32, work: &Work) -> Hash32 {
    let checked = work.check().unwrap();
    let mut miner = Miner::new(at, payee, 3, [0; 7]);
    loop {
        let mut header = checked.header.clone();
        header.nonce = miner.search(&header, &checked.target).unwrap();
        let hash = pow_hash(&node::rules::sha3, &node::rules::blake3, &header);
        if U256::from_be_bytes(&hash) > checked.target {
            return header.nonce;
        }
    }
}

fn send_share(
    at: SocketAddr,
    work: &Work,
    payee: Hash32,
    nonce: Hash32,
) -> Result<Accepted, CallError> {
    let share = json!({ "job": work.job, "locking_digest": Hex(payee), "nonce": Hex(nonce) });
    call(at, "submitshare", share)
}

/// The answer to a share gets lost, and the connection comes back when the pool has forgotten the job. The
/// log still has the share.
#[test]
fn a_share_survives_a_long_break() {
    let net = network("break", Limits::DEFAULT);
    let down = Arc::new(AtomicBool::new(false));
    let (cut, done) = (down.clone(), AtomicBool::new(false));
    let change = move |from_miner: bool, message: Value| {
        // Only the first time.
        if !from_miner && message.get("share").is_some() && !done.swap(true, Ordering::SeqCst) {
            cut.store(true, Ordering::SeqCst);
            return vec![];
        }
        if from_miner && message.get("hello").is_some() {
            while cut.load(Ordering::SeqCst) {
                std::thread::sleep(SECOND / 20);
            }
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    let payee = [1; 32];
    let first = work(at, payee).unwrap();
    let nonce = no_block(at, payee, &first);
    std::thread::scope(|scope| {
        let sent = scope.spawn(|| send_share(at, &first, payee, nonce));
        until(|| down.load(Ordering::SeqCst));
        for _ in 0..=LIVE_JOBS {
            net.pool.refresh().unwrap();
        }
        // The pool itself would refuse it now.
        assert_eq!(net.shares(), 1);
        let here = serve(net.pool.clone());
        let again = send_share(here, &first, payee, nonce).unwrap_err();
        assert!(again.to_string().contains("out of date"), "{again}");
        down.store(false, Ordering::SeqCst);
        assert_eq!(sent.join().unwrap().unwrap().shares, 1);
    });
    info(at).unwrap();
}

/// Somebody spoils shares and says that they count. The miner's side sends them again, and if that does
/// not help, it says that somebody lies, but not that it must be the pool.
#[test]
fn a_false_answer_about_a_share_shows() {
    let net = network("false", Limits::DEFAULT);
    // How many more shares are spoiled.
    let spoil = Arc::new(AtomicUsize::new(0));
    let (left, wrong) = (spoil.clone(), Mutex::new(Vec::new()));
    let change = move |from_miner: bool, mut message: Value| {
        if let Some(share) = message.get_mut("share") {
            let mut wrong = wrong.lock().unwrap();
            if from_miner && left.load(Ordering::SeqCst) > 0 {
                left.fetch_sub(1, Ordering::SeqCst);
                wrong.push(share["id"].clone());
                flip(&mut share["nonce"], 3);
            } else if !from_miner && wrong.contains(&share["id"]) {
                wrong.retain(|id| *id != share["id"]);
                share["result"] = json!({ "Ok": { "shares": 1, "block": null } });
            }
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    let payee = [1; 32];
    let send = |count: usize| {
        spoil.store(count, Ordering::SeqCst);
        let job = work(at, payee).unwrap();
        let nonce = no_block(at, payee, &job);
        assert_eq!(send_share(at, &job, payee, nonce).unwrap().block, None);
    };
    send(1);
    info(at).unwrap();
    assert_eq!(net.shares(), 1);
    // This one never arrives.
    send(1_000);
    let error = info(at).unwrap_err().to_string();
    assert!(error.contains("somebody on the way"), "{error}");
    assert_eq!(net.shares(), 1);
    spoil.store(0, Ordering::SeqCst);
    until(|| info(at).is_ok());
    // This one is too old when it comes again.
    let old = work(at, payee).unwrap();
    let nonce = no_block(at, payee, &old);
    let params = json!({ "block": Hex(mine_alone(net.node).encode()) });
    let _: Value = call(net.node, "submitblock", params).unwrap();
    net.pool.refresh().unwrap();
    spoil.store(1, Ordering::SeqCst);
    send_share(at, &old, payee, nonce).unwrap();
    let start = Instant::now();
    let error = info(at).unwrap_err().to_string();
    assert!(error.contains("somebody on the way"), "{error}");
    assert!(start.elapsed() < 25 * SECOND);
    // It is said once.
    info(at).unwrap();
}

/// The log has the share already, because the same owner has sent it from another computer.
#[test]
fn a_share_can_be_in_the_log_before() {
    let net = network("twice", Limits::DEFAULT);
    let (one, other) = (net.proxy("one", net.open), net.proxy("other", net.open));
    let payee = [1; 32];
    work(one, payee).unwrap();
    // The pool forgets a job after 16 newer ones, which a busy computer would not wait for.
    net.quiet.store(true, Ordering::SeqCst);
    let job = work(one, payee).unwrap();
    until(|| work(other, payee).is_ok_and(|now| now.job >= job.job));
    let nonce = no_block(one, payee, &job);
    for sent in [&[one][..], &[other, one]] {
        for at in sent {
            assert_eq!(send_share(*at, &job, payee, nonce).unwrap().shares, 1);
        }
        // Each answer needs a job that is newer than the question. These make at most ten.
        let start = Instant::now();
        std::thread::scope(|scope| {
            let asked = [one, other].map(|at| scope.spawn(move || info(at).unwrap()));
            while !asked.iter().all(|asked| asked.is_finished()) {
                net.pool.refresh().unwrap();
                std::thread::sleep(2 * SECOND);
            }
        });
        assert!(start.elapsed() < 20 * SECOND);
    }
    assert_eq!(net.shares(), 1);
}

/// A pool that signs jobs which its own log contradicts. Nobody else can do that, so it is said as it is.
#[test]
fn a_pool_that_contradicts_itself_is_found() {
    let names = ["place", "header", "two"];
    std::thread::scope(|scope| {
        for name in names {
            scope.spawn(move || {
                let net = network(name, Limits::DEFAULT);
                let (key, log) = (
                    PoolKey::open(&net.place.0.join("pool")).unwrap(),
                    *net.remote.log(),
                );
                let done = AtomicBool::new(false);
                let change = move |from_miner: bool, mut message: Value| {
                    if from_miner
                        || message.get("job").is_none()
                        || done.swap(true, Ordering::SeqCst)
                    {
                        return vec![message];
                    }
                    let honest = message.clone();
                    let work = &mut message["job"]["work"];
                    let mut number = work["job"].as_u64().unwrap() as u32;
                    let mut header: Hex<[u8; 112]> =
                        serde_json::from_value(work["header"].clone()).unwrap();
                    if name == "place" {
                        number += 1;
                    } else {
                        let whole = [&[0; 32][..], &header.0].concat();
                        let mut changed = BlockHeader::decode(&whole).unwrap();
                        changed.timestamp = Timestamp::new(changed.timestamp.get() + 1).unwrap();
                        header = Hex(changed.encode()[32..].try_into().unwrap());
                    }
                    work["job"] = number.into();
                    work["header"] = json!(header);
                    let signature = key.sign(&log, number, &header.0).unwrap();
                    message["job"]["signature"] = json!(Hex(signature));
                    if name == "two" {
                        return vec![message, honest];
                    }
                    vec![message]
                };
                let at = net.proxy("miner", between(net.open, Arc::new(change)));
                let _ = work(at, [1; 32]);
                let broken = "the pool signed a log that breaks its own rules";
                until(|| info(at).is_err_and(|e| e.to_string().contains(broken)));
            });
        }
    });
}

/// The pool's word for its latest job is not signed. Without it, the miner's side still waits until the
/// log has all that this miner did.
#[test]
fn a_false_answer_about_the_latest_job_does_no_harm() {
    let net = network("latest", Limits::DEFAULT);
    let change = |from_miner: bool, mut message: Value| {
        if let Some(pong) = message.get_mut("pong").filter(|_| !from_miner) {
            pong["latest"] = Value::Null;
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    let mut miner = net.miner(at, [1; 32]);
    for _ in 0..3 {
        for _ in 0..3 {
            step(&mut miner);
        }
        info(at).unwrap();
        miner.check_log(&log(at)).unwrap();
        // Also a job for which no share was found.
        let newest = work(at, [1; 32]).unwrap().job;
        info(at).unwrap();
        let jobs = log(at).matches("{\"job\"").count();
        assert!(jobs > newest as usize);
    }
}

/// The block before a job, and which job it was. The miner's side checks the first and finds the second
/// in the log.
#[test]
fn nobody_on_the_way_can_change_the_block_before_a_job() {
    let net = network("before", Limits::DEFAULT);
    let (bad, seen) = (
        Arc::new(AtomicBool::new(true)),
        Arc::new(AtomicUsize::new(0)),
    );
    let (changing, count) = (bad.clone(), seen.clone());
    let hide = Arc::new(AtomicBool::new(false));
    let hiding = hide.clone();
    let change = move |from_miner: bool, mut message: Value| {
        if from_miner && message.get("log").is_some() && hiding.load(Ordering::SeqCst) {
            return vec![json!({ "ping": { "id": 0 } })];
        }
        let part = message
            .get_mut("parent")
            .filter(|parent| !from_miner && !parent["part"].is_null());
        if let Some(parent) = part.filter(|_| changing.load(Ordering::SeqCst)) {
            // In the header at first, and then in the last transaction, whose signature it may be.
            let at = match count.fetch_add(1, Ordering::SeqCst) % 2 {
                0 => 100,
                _ => parent["part"]["bytes"].as_str().unwrap().len() - 40,
            };
            flip(&mut parent["part"]["bytes"], at);
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    let mut miner = net.miner(at, [1; 32]);
    while step(&mut miner).block.is_none() {}
    let found = net.pool.info().unwrap().blocks_found;
    assert!(found > 0);
    let parent = || -> Result<Value, CallError> {
        let job = work(at, [1; 32]).unwrap().job;
        call(at, "getparentblock", json!({ "job": job }))
    };
    until(|| {
        assert!(!parent().is_ok_and(|parent| !parent.is_null()));
        seen.load(Ordering::SeqCst) >= 2
    });
    // Without the log, the miner's side does not know whose block it was, and says nothing.
    hide.store(true, Ordering::SeqCst);
    bad.store(false, Ordering::SeqCst);
    let mut got = Value::Null;
    std::thread::scope(|scope| {
        // A job that is newer than what the miner's side has of the log.
        let newest = work(at, [1; 32]).unwrap().job;
        until(|| work(at, [1; 32]).unwrap().job > newest + 1);
        // On a busy computer, a part of the log that was already on its way can still come and have the
        // answer. Then it asks about a newer job.
        until(|| {
            let asked = scope.spawn(parent);
            std::thread::sleep(3 * SECOND);
            if asked.is_finished() {
                return false;
            }
            hide.store(false, Ordering::SeqCst);
            got = asked.join().unwrap().unwrap();
            true
        });
    });
    until(|| {
        if got.is_null() {
            got = parent().unwrap_or_default();
        }
        !got.is_null()
    });
    let bytes: Hex<Vec<u8>> = serde_json::from_value(got["block"].clone()).unwrap();
    let block = Block::decode(&bytes.0).unwrap();
    let tip: Value = call(net.node, "getchaininfo", json!({})).unwrap();
    let id = core_types::codec::block_id(&node::rules::sha3, &block.header);
    assert_eq!(tip["tip"], json!(Hex(id)));
    let was = got["job"].as_u64().unwrap() as u32;
    let header = net.pool_job(was);
    assert_eq!(header[..], bytes.0[32..144]);
}

/// A transaction with another signature has the same ID, so only the header's second root shows it.
#[test]
fn nobody_on_the_way_can_change_a_signature() {
    let net = busy_network("signature");
    let line = net.plain();
    ask(&line, &Ask::Payee(Hex([9; 32])));
    let first = job(&line);
    let here = serve(net.pool.clone());
    let whole: Hex<Vec<u8>> = call(here, "getworkblock", json!({ "job": first.job })).unwrap();
    let block = Block::decode(&whole.0).unwrap();
    let right = block.txs.as_slice()[1].encode();
    let mut changed = right.clone();
    *changed.last_mut().unwrap() ^= 1;
    let [one, other] = [&right, &changed].map(|tx| Transaction::decode(tx).unwrap());
    assert_eq!(one.base(), other.base());
    let name = |tx: &[u8]| json!(Hex(digest(tx)));
    let names = [name(&right), name(&changed)];
    let bad = Arc::new(AtomicBool::new(true));
    let seen = Arc::new(AtomicUsize::new(0));
    let (changing, count) = (bad.clone(), seen.clone());
    let change = move |from_miner: bool, mut message: Value| {
        if from_miner || !changing.load(Ordering::SeqCst) {
            return vec![message];
        }
        if let Some(job) = message.get_mut("job") {
            for digest in job["transactions"].as_array_mut().unwrap() {
                if *digest == names[0] {
                    *digest = names[1].clone();
                }
            }
        }
        if let Some(answer) = message.get_mut("transaction") {
            let from = answer["from"].as_u64().unwrap() as usize;
            let part = &mut answer["part"];
            let bytes: Hex<Vec<u8>> = serde_json::from_value(part["bytes"].clone()).unwrap();
            if right.get(from..from + bytes.0.len()) == Some(&bytes.0) {
                part["bytes"] = json!(Hex(&changed[from..from + bytes.0.len()]));
                count.fetch_add(1, Ordering::SeqCst);
            }
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    std::thread::scope(|scope| {
        let asked = scope.spawn(|| work(at, [1; 32]));
        // Often enough for all parts, twice.
        until(|| seen.load(Ordering::SeqCst) >= 2 * right_parts(&block));
        assert!(!asked.is_finished());
        bad.store(false, Ordering::SeqCst);
        asked.join().unwrap().unwrap();
    });
}

fn right_parts(block: &Block) -> usize {
    block.txs.as_slice()[1].encode().len().div_ceil(65_536)
}

/// What the pool says can have commands for the terminal.
#[test]
fn a_text_from_the_way_is_harmless() {
    let net = network("text", Limits::DEFAULT);
    let change = |_: bool, mut message: Value| {
        if let Some(welcome) = message.get_mut("welcome") {
            welcome["network"] = "\u{1b}[2Jregtest\n\u{9b}".into();
        }
        if message
            .get("share")
            .is_some_and(|share| !share["result"].is_null())
        {
            let text = "\u{1b}[2Jout of date\r\n\u{202e}".to_owned() + &"x".repeat(1_000);
            message["share"]["result"] = json!({ "Err": text });
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    let first = work(at, [1; 32]).unwrap();
    let nonce = no_block(at, [1; 32], &first);
    let error = send_share(at, &first, [1; 32], nonce)
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("refuses a share: [2Jout of datexxx") && error.len() < 300,
        "{error}"
    );
    assert_eq!(info(at).unwrap().network, "[2Jregtest");
    assert!(call::<bool>(at, "isremote", json!({})).unwrap());
}

/// The first copy of a long log takes a while. The message says so, and blames nobody.
#[test]
fn a_long_log_takes_time() {
    let net = network("long", Limits::DEFAULT);
    let mut miner = net.miner(net.proxy("before", net.open), [2; 32]);
    for _ in 0..40 {
        step(&mut miner);
    }
    // One line a second.
    let change = |from_miner: bool, mut message: Value| {
        if let Some(text) = message.get_mut("log").and_then(|log| log.get_mut("text")) {
            let end = text.as_str().unwrap().find('\n').map_or(0, |end| end + 1);
            *text = text.as_str().unwrap()[..end].into();
            assert!(!from_miner);
            std::thread::sleep(SECOND);
        }
        vec![message]
    };
    let at = net.proxy("miner", between(net.open, Arc::new(change)));
    work(at, [1; 32]).unwrap();
    let error = info(at).unwrap_err().to_string();
    assert!(
        error.contains("log is still on its way, 0 MB so far"),
        "{error}"
    );
}

/// The miner's side starts again and goes on with its copy of the log.
#[test]
fn the_copy_survives_a_new_start() {
    let net = network("again", Limits::DEFAULT);
    let at = net.proxy("miner", net.open);
    let mut miner = net.miner(at, [1; 32]);
    for _ in 0..3 {
        step(&mut miner);
    }
    info(at).unwrap();
    let text = log(at);
    // As after a crash: the program is gone, and the last line is not whole.
    let dir = net.place.0.join("later");
    std::fs::create_dir(&dir).unwrap();
    let half = &text[..text.len() - 10];
    std::fs::write(dir.join(COPY_NAME), half).unwrap();
    let from = Arc::new(Mutex::new(Vec::new()));
    let seen = from.clone();
    let change = move |from_miner: bool, message: Value| {
        if let Some(asked) = message.get("log").filter(|_| from_miner) {
            seen.lock().unwrap().push(asked["from"].as_u64().unwrap());
        }
        vec![message]
    };
    let at = net.proxy("later", between(net.open, Arc::new(change)));
    work(at, [1; 32]).unwrap();
    info(at).unwrap();
    assert!(log(at).starts_with(&text));
    let damaged = net.place.0.join("damaged");
    std::fs::create_dir(&damaged).unwrap();
    std::fs::write(
        damaged.join(COPY_NAME),
        text.replacen("\"share\":", "\"share\": ", 1),
    )
    .unwrap();
    let error = Proxy::open(&damaged, net.open.to_string(), *net.remote.log());
    let error = error.err().unwrap().to_string();
    assert!(
        error.contains("damaged") && error.contains("Delete it"),
        "{error}"
    );
    let whole = half.rfind('\n').unwrap() as u64 + 1;
    assert_eq!(from.lock().unwrap()[0], whole);
}

/// Connections that say nothing, or too much, or the wrong thing.
#[test]
fn strangers_lose_their_places() {
    let limits = Limits {
        per_address: 5,
        hello: SECOND,
        idle: 3 * SECOND,
        payees: 2,
        ..Limits::DEFAULT
    };
    let net = network("strangers", limits);
    let ended = |line: &TcpStream| {
        until(|| hear(line).is_none());
    };
    let start = Instant::now();
    let mut lines = Vec::new();
    for bytes in [&b""[..], b"\x01", b"GET / HTTP/1.1\r\n\r\n"] {
        let mut line = TcpStream::connect(net.open).unwrap();
        line.write_all(bytes).unwrap();
        lines.push(line);
    }
    // Only the text at once: its first four bytes are a length of over a gigabyte.
    ended(&lines[2]);
    assert!(start.elapsed() < SECOND);
    ended(&lines[0]);
    assert!(start.elapsed() >= SECOND && start.elapsed() < 5 * SECOND);
    drop(lines);
    until(|| net.remote.connections() == 0);
    // Too many payees.
    let line = net.plain();
    for payee in [[1; 32], [2; 32], [2; 32], [3; 32]] {
        ask(&line, &Ask::Payee(Hex(payee)));
    }
    let start = Instant::now();
    ended(&line);
    assert!(start.elapsed() < 2 * SECOND);
    // A miner who asks nothing any more, although it still reads the jobs.
    let line = net.plain();
    let start = Instant::now();
    ended(&line);
    assert!(start.elapsed() >= 2 * SECOND && start.elapsed() < 10 * SECOND);
    // More from one address than there are places for it.
    until(|| net.remote.connections() == 0);
    let lines: Vec<_> = (0..30).map(|_| TcpStream::connect(net.open)).collect();
    std::thread::sleep(SECOND / 2);
    assert_eq!(net.remote.connections(), 5);
    drop(lines);
}

/// Who asks for much waits, and the others do not.
#[test]
fn a_greedy_connection_waits_alone() {
    let limits = Limits {
        burst: 20,
        per_10_s: 50,
        ..Limits::DEFAULT
    };
    let net = network("greedy", limits);
    let line = net.plain();
    let start = Instant::now();
    // One unit each: 20 at once, and then five a second.
    for id in 0..35 {
        ask(&line, &Ask::Ping { id });
    }
    let other = net.plain();
    let quick = Instant::now();
    ask(&other, &Ask::Ping { id: 1 });
    assert!(matches!(reply(&other), Some(Answer::Pong { id: 1, .. })));
    assert!(quick.elapsed() < SECOND);
    for number in 0..35 {
        assert!(matches!(reply(&line), Some(Answer::Pong { id, .. }) if id == number));
    }
    let time = start.elapsed();
    assert!(time >= 2 * SECOND && time < 10 * SECOND, "{time:?}");
    // The same for what has no answer, and a share costs as much as 15 of them and its answer.
    let share = Ask::Share {
        id: 7,
        job: 99_999,
        payee: Hex([1; 32]),
        nonce: Hex([1; 32]),
    };
    for (count, question) in [(35, Ask::Payee(Hex([1; 32]))), (3, share)] {
        let line = net.plain();
        let start = Instant::now();
        for _ in 0..count {
            ask(&line, &question);
        }
        ask(&line, &Ask::Ping { id: 99 });
        while !matches!(reply(&line), Some(Answer::Pong { id: 99, .. })) {}
        let time = start.elapsed();
        assert!(time >= 2 * SECOND && time < 10 * SECOND, "{time:?}");
    }
}

/// The turns are for addresses, so a test needs a second one: that of this computer. Nothing is sent.
fn own_address() -> Option<IpAddr> {
    let route = std::net::UdpSocket::bind("0.0.0.0:0").unwrap();
    let own = route.connect("192.0.2.1:9").and(route.local_addr());
    let own = own.ok().map(|own| own.ip()).filter(|ip| !ip.is_loopback());
    if own.is_none() {
        eprintln!("This computer has no address, so there is nothing to test.");
    }
    own
}

/// The log waits for its turn like everything else, and whoever loses its place while it waits holds
/// nobody up.
#[test]
fn a_turn_is_not_blocked() {
    let limits = Limits {
        per_address: 1,
        strangers_burst: 1,
        strangers_per_10_s: 320,
        ..Limits::DEFAULT
    };
    let net = network("blocked", Limits::DEFAULT);
    let Some(own) = own_address() else { return };
    let listener = TcpListener::bind("0.0.0.0:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let key = PoolKey::open(&net.place.0.join("pool")).unwrap();
    let remote = Remote::new(net.pool.clone(), key, limits).unwrap();
    remote.serve(listener).unwrap();
    let connect = |ip: IpAddr| {
        let line = TcpStream::connect((ip, port)).unwrap();
        let log = Hex(*net.remote.log());
        let version = VERSION;
        ask(&line, &Ask::Hello { version, log });
        assert!(matches!(reply(&line), Some(Answer::Welcome { .. })));
        line
    };
    let local: IpAddr = [127, 0, 0, 1].into();
    let first = connect(local);
    let start = Instant::now();
    // Each answer counts as 16 KiB at least, and 32 KiB a second are for strangers.
    for _ in 0..8 {
        ask(&first, &Ask::Log { from: 0 });
        let answer = reply(&first);
        assert!(
            matches!(answer, Some(Answer::Log { .. })),
            "{answer:?} {:?}",
            start.elapsed()
        );
    }
    assert!(start.elapsed() > 3 * SECOND, "{:?}", start.elapsed());
    ask(&first, &Ask::Log { from: 0 });
    // Another one from its address takes its place. It has been there for longer.
    let second = connect(local);
    until(|| hear(&first).is_none());
    let other = connect(own);
    ask(&other, &Ask::Log { from: 0 });
    let start = Instant::now();
    assert!(matches!(reply(&other), Some(Answer::Log { .. })));
    assert!(start.elapsed() < 20 * SECOND, "{:?}", start.elapsed());
    drop(second);
}

/// Asks for the block before the newest job without an end.
fn take_blocks(line: &TcpStream, taken: &AtomicUsize) {
    let (mut newest, mut asked) = (0, false);
    loop {
        match hear(line) {
            Some(Answer::Job(signed)) => newest = signed.work.job,
            Some(Answer::Parent { part, .. }) => {
                asked = false;
                let bytes = part.map_or(0, |part| part.bytes.0.len());
                taken.fetch_add(bytes, Ordering::SeqCst);
            }
            Some(_) => {}
            None => return,
        }
        if !asked {
            asked = true;
            let (job, from) = (newest, 0);
            ask(line, &Ask::Parent { job, from });
        }
    }
}

/// The greediest stranger there can be: it asks for full blocks over as many connections as it gets. A
/// new miner from another address still starts in a few seconds.
#[test]
fn a_new_miner_gets_its_turn() {
    let net = busy_network("turns");
    let Some(own) = own_address() else { return };
    let listener = TcpListener::bind("0.0.0.0:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let key = PoolKey::open(&net.place.0.join("pool")).unwrap();
    let limits = Limits {
        strangers_burst: 1,
        ..Limits::DEFAULT
    };
    let remote = Remote::new(net.pool.clone(), key, limits).unwrap();
    remote.serve(listener).unwrap();
    // So that the block before the jobs is a full one.
    net.pool.work(&[9; 32]).unwrap();
    let mut miner = Miner::new(serve(net.pool.clone()), [9; 32], 3, [0; 7]);
    miner.node = Some(net.node);
    while step(&mut miner).block.is_none() {}
    let connect = |ip: IpAddr| {
        let line = TcpStream::connect((ip, port)).unwrap();
        let hello = Ask::Hello {
            version: VERSION,
            log: Hex(*net.remote.log()),
        };
        ask(&line, &hello);
        line
    };
    let greedy = Arc::new(AtomicUsize::new(0));
    for _ in 0..12 {
        let (line, greedy) = (connect([127, 0, 0, 1].into()), greedy.clone());
        std::thread::spawn(move || take_blocks(&line, &greedy));
    }
    // The budgets of the connections for the start are gone after that.
    until(|| greedy.load(Ordering::SeqCst) > 30_000_000);
    // Another address gets as much over one connection. (A sixth would be too little, and it would be a
    // twelfth if the turns were for connections.)
    let (line, one) = (connect(own), Arc::new(AtomicUsize::new(0)));
    let (other, count) = (line.try_clone().unwrap(), one.clone());
    std::thread::spawn(move || take_blocks(&other, &count));
    until(|| one.load(Ordering::SeqCst) > 0);
    let before = [&one, &greedy].map(|taken| taken.load(Ordering::SeqCst));
    until(|| greedy.load(Ordering::SeqCst) > before[1] + 6_000_000);
    assert!(one.load(Ordering::SeqCst) - before[0] > 1_000_000);
    line.shutdown(Shutdown::Both).unwrap();
    let dir = net.place.0.join("new");
    let proxy = Proxy::open(&dir, format!("{own}:{port}"), *net.remote.log()).unwrap();
    proxy.start().unwrap();
    let at = serve(proxy);
    let start = Instant::now();
    info(at).unwrap();
    work(at, [1; 32]).unwrap();
    let mut miner = net.miner(at, [1; 32]);
    step(&mut miner);
    info(at).unwrap();
    miner.check_log(&log(at)).unwrap();
    assert!(start.elapsed() < 25 * SECOND, "{:?}", start.elapsed());
}

/// The transactions of a full block come slowly, and the job is too old in the middle. The next job goes
/// on where that one has ended. Nothing is asked for twice, not even the log, whose answer waits behind
/// all of them.
#[test]
fn nothing_is_asked_for_twice() {
    let net = busy_network("asked");
    let asked = Arc::new(Mutex::new(Vec::new()));
    let old = Mutex::new(BTreeSet::new());
    let (first, count) = (AtomicUsize::new(usize::MAX), asked.clone());
    let slow = AtomicUsize::new(0);
    let change = move |from_miner: bool, mut message: Value| {
        let kind = message.as_object().unwrap().keys().next().unwrap().clone();
        let body = &mut message[kind.as_str()];
        if from_miner && kind == "log" {
            count.lock().unwrap().push(format!("log {}", body["from"]));
        }
        if from_miner || kind != "transaction" {
            return vec![message];
        }
        // The first question for the log waits behind seven of these, for longer than the 20 seconds
        // after which it would be asked again.
        if slow.fetch_add(1, Ordering::SeqCst) < 7 {
            std::thread::sleep(SECOND * 16 / 5);
        }
        let (job, index) = (
            body["job"].as_u64().unwrap(),
            body["index"].as_u64().unwrap(),
        );
        let from = body["from"].as_u64().unwrap();
        let _ =
            first.compare_exchange(usize::MAX, job as usize, Ordering::SeqCst, Ordering::SeqCst);
        if job as usize == first.load(Ordering::SeqCst) && from > 0 {
            assert!(old.lock().unwrap().insert(index));
            body["part"] = Value::Null;
        } else if let Some(bytes) = body["part"]["bytes"].as_str() {
            // Another job can have the same transaction at another place.
            let part = format!("{from} {}", &bytes[..64]);
            count.lock().unwrap().push(part);
        }
        vec![message]
    };
    let to = between(net.open, Arc::new(change));
    let at = net.proxy("miner", to);
    until(|| work(at, [1; 32]).is_ok());
    until(|| info(at).is_ok());
    let mut asked = std::mem::take(&mut *asked.lock().unwrap());
    let all = asked.len();
    let parts = asked.iter().filter(|part| !part.starts_with("log")).count();
    assert!(parts > 25, "{asked:?}");
    let list = format!("{asked:?}");
    asked.sort();
    asked.dedup();
    assert_eq!(asked.len(), all, "{list}");
}

/// The miner's own node has the same transactions, so the pool need not send them. Without such a node,
/// they come from the pool.
#[test]
fn transactions_come_from_the_own_node() {
    let net = busy_network("own");
    let nobody = listen().0.local_addr().unwrap();
    // It takes the connection and says nothing.
    let (_stuck, silent) = listen();
    let nodes = [
        ("with", net.node, false),
        ("without", nobody, true),
        ("stuck", silent, true),
    ];
    for (name, node, asks) in nodes {
        let asked = Arc::new(AtomicUsize::new(0));
        let count = asked.clone();
        let change = move |from_miner: bool, message: Value| {
            if from_miner && message.get("transaction").is_some() {
                count.fetch_add(1, Ordering::SeqCst);
            }
            vec![message]
        };
        let to = between(net.open, Arc::new(change)).to_string();
        let proxy = Proxy::open(&net.place.0.join(name), to, *net.remote.log()).unwrap();
        proxy.use_node(node);
        proxy.start().unwrap();
        let at = serve(proxy);
        let mut miner = net.miner(at, [1; 32]);
        let start = Instant::now();
        // The job is whole: the miner's node checks its block.
        step(&mut miner);
        assert!(start.elapsed() < 20 * SECOND);
        assert_eq!(asked.load(Ordering::SeqCst) > 0, asks);
    }
}

/// Transactions and blocks come out of one budget for all who have not worked yet, whatever the number of
/// their connections. New jobs do not wait for it.
#[test]
fn strangers_share_one_budget() {
    let limits = Limits {
        strangers_burst: 1,
        strangers_per_10_s: 1,
        ..Limits::DEFAULT
    };
    let net = network("budget", limits);
    let (one, other) = (net.plain(), net.plain());
    ask(&one, &Ask::Payee(Hex([1; 32])));
    let first = job(&one);
    let parent = Ask::Parent {
        job: first.job,
        from: 0,
    };
    ask(&one, &parent);
    assert!(matches!(
        reply(&one),
        Some(Answer::Parent { part: Some(_), .. })
    ));
    // Nothing is left for the other one, which still gets jobs.
    ask(&other, &parent);
    let start = Instant::now();
    let mut jobs = 0;
    while start.elapsed() < 4 * SECOND || jobs < 3 {
        assert!(matches!(hear(&other), Some(Answer::Job(_))));
        jobs += 1;
    }
    // Whoever works does not need that budget.
    let last = loop {
        let last = job(&one);
        if last.job > first.job + 3 {
            break last;
        }
    };
    let share = Ask::Share {
        id: 1,
        job: last.job,
        payee: Hex([1; 32]),
        nonce: Hex(no_block(net.open, [1; 32], &last)),
    };
    ask(&one, &share);
    assert!(matches!(
        reply(&one),
        Some(Answer::Share { result: Ok(_), .. })
    ));
    let start = Instant::now();
    for _ in 0..3 {
        ask(
            &one,
            &Ask::Parent {
                job: last.job,
                from: 0,
            },
        );
        assert!(matches!(
            reply(&one),
            Some(Answer::Parent { part: Some(_), .. })
        ));
    }
    assert!(start.elapsed() < SECOND);
}

/// Strangers ask for the log as fast as they can. A new miner waits a little, and works.
#[test]
fn strangers_cannot_hide_the_log() {
    let limits = Limits {
        strangers_burst: 1,
        strangers_per_10_s: 1_000,
        ..Limits::DEFAULT
    };
    let net = network("hide", limits);
    // Everybody here has one address, so each connection gets its part only by chance.
    for _ in 0..4 {
        let line = net.plain();
        std::thread::spawn(move || loop {
            ask(&line, &Ask::Log { from: 0 });
            match reply(&line) {
                Some(Answer::Log { text, .. }) => assert!(text.starts_with("{\"pool\"")),
                _ => return,
            }
        });
    }
    let at = net.proxy("miner", net.open);
    let mut miner = net.miner(at, [1; 32]);
    step(&mut miner);
    info(at).unwrap();
    miner.check_log(&log(at)).unwrap();
}

/// Strangers get one answer, and then nothing for hours. Whoever worked before the pool started again does
/// not have to wait.
#[test]
fn miners_are_no_strangers_after_a_new_start() {
    let limits = Limits {
        written: SECOND / 10,
        ..Limits::DEFAULT
    };
    let net = network("restart", limits);
    let file = net.place.0.join("pool").join("worked-lately.json");
    let limits = Limits {
        strangers_burst: 1,
        strangers_per_10_s: 1,
        ..limits
    };
    let answered = |limits, wait, miners: usize| {
        let key = PoolKey::open(&net.place.0.join("pool")).unwrap();
        let again = Remote::new(net.pool.clone(), key, limits).unwrap();
        let (listener, open) = listen();
        again.serve(listener).unwrap();
        std::thread::sleep(wait);
        let lines = [0; 3].map(|_| net.plain_to(open));
        lines
            .iter()
            .for_each(|line| ask(line, &Ask::Log { from: 0 }));
        let end = Instant::now() + 3 * SECOND;
        let count = lines.iter().filter(|line| loop {
            let left = end.saturating_duration_since(Instant::now());
            match receive(line, MOST_ANSWERED, left.max(SECOND / 10)) {
                Ok(Answer::Job(_)) => {}
                answer => return matches!(answer, Ok(Answer::Log { .. })),
            }
        });
        assert_eq!(count.count(), miners);
    };
    // One gets what strangers can have.
    answered(limits, Duration::ZERO, 1);
    step(&mut net.miner(net.proxy("miner", net.open), [1; 32]));
    until(|| std::fs::read(&file).is_ok_and(|text| text.len() > 2));
    // One place inherits the work of the address.
    answered(limits, Duration::ZERO, 2);
    // The time before the new start counts too.
    let limits = Limits {
        earned: 30 * SECOND,
        ..limits
    };
    let text = std::fs::read_to_string(&file).unwrap();
    let at = text.trim_end_matches('}').rsplit(':').next().unwrap();
    let earlier = at.parse::<u64>().unwrap() - 20;
    std::fs::write(&file, text.replace(at, &earlier.to_string())).unwrap();
    answered(limits, 12 * SECOND, 1);
    // Its hour is over, and nothing is kept.
    assert_eq!(std::fs::read(&file).unwrap(), b"{}");
}

/// One counted share opens the pool's line for one connection's budget, not for each new connection.
#[test]
fn a_new_connection_has_no_new_budget() {
    let limits = Limits {
        written: SECOND / 10,
        ..Limits::DEFAULT
    };
    let net = network("budget", limits);
    let file = net.place.0.join("pool").join("worked-lately.json");
    step(&mut net.miner(net.proxy("miner", net.open), [1; 32]));
    until(|| std::fs::read(&file).is_ok_and(|text| text.len() > 2));

    let limits = Limits {
        burst: 5,
        per_10_s: 1,
        strangers_burst: 1,
        strangers_per_10_s: 1,
        ..limits
    };
    let key = PoolKey::open(&net.place.0.join("pool")).unwrap();
    let again = Remote::new(net.pool.clone(), key, limits).unwrap();
    let (listener, open) = listen();
    again.serve(listener).unwrap();
    let mut answers = 0;
    for _ in 0..12 {
        let line = net.plain_to(open);
        ask(&line, &Ask::Log { from: 0 });
        let end = Instant::now() + SECOND;
        answers += usize::from(loop {
            let left = end.saturating_duration_since(Instant::now());
            match receive(&line, MOST_ANSWERED, left.max(SECOND / 10)) {
                Ok(Answer::Job(_)) => {}
                answer => break matches!(answer, Ok(Answer::Log { .. })),
            }
        });
    }
    // Each answer has at least 1 KiB, and the pool can have a stranger's answer for the first one.
    assert!((1..=7).contains(&answers), "{answers} answers");
}

/// The pool would end the connection of a program with more payees.
#[test]
fn a_program_has_few_payees() {
    let net = network("payees", Limits::DEFAULT);
    let at = net.proxy("miner", net.open);
    for payee in 0..16 {
        work(at, [payee; 32]).unwrap();
    }
    let error = work(at, [16; 32]).unwrap_err().to_string();
    assert!(error.contains("16 payees"), "{error}");
    assert!(work(at, [15; 32]).is_ok());
}

/// Somebody who never reads does not stop the jobs of the others.
#[test]
fn a_deaf_connection_stops_nobody() {
    let net = network("deaf", Limits::DEFAULT);
    let deaf = net.plain();
    ask(&deaf, &Ask::Payee(Hex([1; 32])));
    let mut asker = deaf.try_clone().unwrap();
    std::thread::spawn(move || {
        let message = encode(&Ask::Log { from: 0 }).unwrap();
        while asker.write_all(&message).is_ok() {}
    });
    let at = net.proxy("miner", net.open);
    let mut miner = net.miner(at, [2; 32]);
    let start = Instant::now();
    for _ in 0..10 {
        step(&mut miner);
    }
    assert!(start.elapsed() < 20 * SECOND);
}

/// Without its own key in the log's first line, a pool cannot serve miners elsewhere. The key is secret.
#[test]
fn the_key_belongs_to_the_log() {
    let place = Place::new("key");
    let node = start_node(&place.0.join("node"));
    let dir = place.0.join("pool");
    let pool = Arc::new(Pool::open(&dir, node, RULES).unwrap());
    let file = dir.join(KEY_NAME);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = std::fs::metadata(&file).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o600);
    }
    let secret = std::fs::read(&file).unwrap();
    let key = || PoolKey::open(&dir).unwrap();
    // Without a payee for the time before the first share, somebody else could name one.
    assert!(Remote::new(pool.clone(), key(), Limits::DEFAULT).is_err());
    pool.pay_first(&[1; 32]).unwrap();
    assert!(pool.pay_first(&[2; 32]).is_err());
    assert!(Remote::new(pool.clone(), key(), Limits::DEFAULT).is_ok());
    let other = PoolKey::open(&place.0).unwrap();
    assert!(Remote::new(pool, other, Limits::DEFAULT).is_err());
    assert_ne!(std::fs::read(place.0.join(KEY_NAME)).unwrap(), secret);
    std::fs::write(&file, &secret[1..]).unwrap();
    assert!(PoolKey::open(&dir).is_err());
}
