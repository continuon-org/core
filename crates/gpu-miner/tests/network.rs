//! The miner on a local test network, through real connections. A slow stand-in on the CPU takes the
//! place of the card. It hashes at most a fixed number of times, so this is safe on a hosted machine.

use core_types::asert::expand;
use core_types::codec::{Block, BlockHeader, BoundedVec, Wire};
use core_types::emission::subsidy_at_height;
use core_types::weight::W_MAX;
use core_types::Hash32;
use devnet::genesis::{genesis_block, GENESIS_ID};
use devnet::rules::regtest;
use gpu_miner::engine::{connect, run, Control, Settings, Shared, LOG_CHECK};
use gpu_miner::event::{Activity, Event};
use gpu_miner::hasher::{hash_at, nonce_at, Hasher, Header, PROBE};
use gpu_miner::source::{self, check_pool, Nonces, Sent, Source, LONGEST_WAIT};
use mining_pool::book::Rules;
use mining_pool::job::{read_coinbase, with_payments};
use mining_pool::ledger::Mark;
use mining_pool::miner::Problem;
use mining_pool::pool::{Pool, NOT_READY, SHARE_REFUSED};
use node::chain::ChainStore;
use node::fs::DirFs;
use node::index::MemoryIndex;
use node::spending::Spending;
use node_rpc::client::{call, CallError};
use node_rpc::jsonrpc::{result, Params, RpcError, Service};
use node_rpc::server::Server;
use node_rpc::service::Node;
use serde_json::value::RawValue;
use serde_json::{json, Value};
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, Once};
use std::time::{Duration, Instant};

/// More than any test here needs. The easiest target takes 16 hashes for a block.
const MOST_HASHES: u64 = 1 << 20;

const PAYEE: Hash32 = [7; 32];

fn address() -> String {
    wallet::text::Address {
        network: wallet::keys::Network::Regtest,
        locking_digest: PAYEE,
    }
    .to_string()
}

struct Cpu {
    hashes: Arc<AtomicU64>,
    /// Gives this answer instead of a search, if there is one.
    lie: fn(Vec<u64>) -> Vec<u64>,
    /// The same, but the checks of the card with [`PROBE`] hashes stay right.
    search_lie: fn(Vec<u64>) -> Vec<u64>,
    /// Leaves out the hits that are blocks, so that the tip stays.
    no_blocks: bool,
    /// The tip that the last search was on.
    parent: Arc<Mutex<Hash32>>,
    /// How long a search takes at least.
    time: Duration,
}

impl Cpu {
    fn new() -> Self {
        Cpu {
            hashes: Arc::default(),
            lie: |found| found,
            search_lie: |found| found,
            no_blocks: false,
            parent: Arc::default(),
            time: Duration::ZERO,
        }
    }
}

impl Hasher for Cpu {
    fn search(
        &mut self,
        header: &Header,
        target: &[u8; 32],
        first: u64,
        count: u32,
    ) -> Result<Vec<u64>, String> {
        let before = self.hashes.fetch_add(count.into(), Ordering::SeqCst);
        assert!(
            before + u64::from(count) <= MOST_HASHES,
            "a test must be short"
        );
        std::thread::sleep(self.time);
        let counters = (0..u64::from(count)).map(|i| first.wrapping_add(i));
        let good = |at: &u64| hash_at(header, *at).unwrap().to_be_bytes() <= *target;
        let found = (self.lie)(counters.filter(good).collect());
        if count == PROBE {
            return Ok(found);
        }
        let decoded = BlockHeader::decode(header).unwrap();
        *self.parent.lock().unwrap() = decoded.prev_hash;
        let mut found = (self.search_lie)(found);
        if self.no_blocks {
            let target = expand(decoded.n_bits.get()).unwrap();
            found.retain(|at| hash_at(header, *at).unwrap() > target);
        }
        Ok(found)
    }

    fn check(&mut self) -> Result<(), String> {
        Ok(())
    }
}

/// Midnight on 2026-12-24, and a second later at each look, so that no two jobs are of one second.
fn ticking() -> u64 {
    static SECONDS: AtomicU64 = AtomicU64::new(1_798_070_400);
    SECONDS.fetch_add(1, Ordering::SeqCst)
}

fn serve<S: Service + Send + 'static>(service: Arc<S>) -> SocketAddr {
    let server = Server::bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let at = server.address().unwrap();
    std::thread::spawn(move || server.serve(service));
    at
}

/// The miner remembers the pool's log in the current directory.
fn place(name: &str) -> PathBuf {
    static ONCE: Once = Once::new();
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("gpu-miner-{}", std::process::id()));
    ONCE.call_once(|| {
        // An earlier process with the same number can have left its files.
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir(&root).unwrap();
        std::env::set_current_dir(&root).unwrap();
    });
    let place = root.join(name);
    std::fs::create_dir(&place).unwrap();
    place
}

fn node(name: &str) -> SocketAddr {
    node_of(name, GENESIS_ID)
}

/// One that says it is on the network with this genesis ID.
fn node_of(name: &str, id: Hash32) -> SocketAddr {
    let place = place(name);
    let genesis = genesis_block().unwrap();
    let (fs, index) = (DirFs::open(&place).unwrap(), MemoryIndex::default());
    let rules = regtest(Spending::REAL);
    let store = ChainStore::open(fs, 1 << 24, index, rules, GENESIS_ID, &genesis).unwrap();
    serve(Arc::new(Node::new("regtest", id, store, ticking)))
}

/// Tells the threads of a test that it has ended.
struct Ended(Arc<AtomicBool>);

impl Drop for Ended {
    fn drop(&mut self) {
        self.0.store(true, Ordering::SeqCst);
    }
}

thread_local! {
    /// Each test has a thread of its own, which drops this at its end.
    static ENDED: Ended = Ended(Arc::default());
}

/// A pool that makes a job at each new tip, like the program. It stops with the test: it would open hundreds
/// of connections a second for as long as the other tests run, until the system has no room for more.
fn pool(name: &str, node: SocketAddr) -> Arc<Pool> {
    let pool = Arc::new(Pool::open(&place(name), node, Rules::DEFAULT).unwrap());
    let maker = pool.clone();
    let ended = ENDED.with(|ended| ended.0.clone());
    std::thread::spawn(move || {
        while !ended.load(Ordering::SeqCst) {
            if !maker.up_to_date().unwrap_or(true) {
                let _ = maker.refresh();
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    });
    pool
}

fn height(node: SocketAddr) -> u64 {
    let info: Value = call(node, "getchaininfo", json!({})).unwrap();
    info["height"].as_u64().unwrap()
}

fn block(node: SocketAddr, height: u64) -> Block {
    let at: Value = call(node, "getblock", json!({ "height": height })).unwrap();
    Block::decode(&node_rpc::hex::decode(at["block"].as_str().unwrap()).unwrap()).unwrap()
}

fn settings(node: SocketAddr) -> Settings {
    Settings {
        node,
        network: Some(GENESIS_ID),
        speed: 1e6,
        load: 100,
        most_load: 100,
        paused: false,
        count: None,
        max_hashes: None,
        log_check: LOG_CHECK,
        log_wait: LONGEST_WAIT,
    }
}

type Events = Arc<Mutex<Vec<Event>>>;

struct Running {
    shared: Arc<Shared>,
    events: Events,
    thread: std::thread::JoinHandle<bool>,
}

impl Running {
    fn start(work: (Source, Nonces), mut cpu: Cpu, settings: Settings) -> Self {
        let shared = Arc::new(Shared::new(&settings, Arc::new(AtomicBool::new(false))));
        let events = Events::default();
        let (inner, said) = (shared.clone(), events.clone());
        let thread = std::thread::spawn(move || {
            let say = |event| said.lock().unwrap().push(event);
            run(&mut cpu, work.0, &work.1, &settings, &inner, &say)
        });
        Running {
            shared,
            events,
            thread,
        }
    }

    fn wait_for(&self, what: impl Fn(&Event) -> bool) {
        let start = Instant::now();
        while !self.events.lock().unwrap().iter().any(&what) {
            assert!(
                start.elapsed() < Duration::from_secs(60),
                "{:?}",
                self.events
            );
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    fn end(self) -> (bool, Vec<Event>) {
        // A miner that never ends fails here, with a message.
        assert!(ends(&self), "{:?}", self.events);
        let clean = self.thread.join().unwrap();
        let events = std::mem::take(&mut *self.events.lock().unwrap());
        (clean, events)
    }
}

fn code(events: &[Event]) -> Option<&'static str> {
    match events.last() {
        Some(Event::Error { code, .. }) => Some(code),
        _ => None,
    }
}

fn work<T>(made: Result<T, Problem>) -> T {
    made.unwrap_or_else(|e| panic!("{e}"))
}

fn is_state(event: &Event, wanted: Activity) -> bool {
    matches!(event, Event::Status { state, .. } if *state == wanted)
}

#[test]
fn it_mines_blocks_alone() {
    let node = node("alone");
    let source = work(source::solo(node, &address()));
    let settings = Settings {
        count: Some(5),
        ..settings(node)
    };
    let (clean, events) = Running::start(source, Cpu::new(), settings).end();
    assert!(clean, "{events:?}");
    // It can find one more before it reads the node's answer.
    assert!(height(node) >= 5);
    // The coinbase pays the address, and no two blocks have the same nonce.
    for height in 1..=5 {
        let block = block(node, height);
        let bytes = block.txs.as_slice()[0].encode();
        assert!(bytes.windows(32).any(|part| part == PAYEE));
        let said = Event::Block {
            height,
            status: "active".into(),
        };
        assert!(events.contains(&said), "{events:?}");
    }
    assert!(events.contains(&Event::Stopping));
    assert!(matches!(events.last(), Some(Event::Stopped { .. })));
}

#[test]
fn it_mines_in_a_pool_and_checks_its_log() {
    let node = node("pool-node");
    let pool = pool("pool", node);
    let at = serve(pool.clone());
    let source = work(source::pool(at, node, &address()));
    let settings = Settings {
        count: Some(5),
        ..settings(node)
    };
    let (clean, events) = Running::start(source, Cpu::new(), settings).end();
    assert!(clean, "{events:?}");
    let info = pool.info().unwrap();
    assert!(info.shares >= 5 && height(node) >= 5, "{events:?}");
    assert!(std::path::Path::new(&format!("pool-seen-{}.json", at.port())).exists());
}

/// Shares that are no blocks. A slow miner may send them at the easiest level: half of all hashes.
#[test]
fn small_shares_count_too() {
    let node = node("small-node");
    let pool = pool("small", node);
    let source = work(source::pool(serve(pool.clone()), node, &address()));
    let settings = Settings {
        speed: 0.0,
        count: Some(30),
        ..settings(node)
    };
    // The pool has time for the shares of one run before the next one finds a block.
    let cpu = Cpu {
        time: Duration::from_millis(20),
        ..Cpu::new()
    };
    let (clean, events) = Running::start(source, cpu, settings).end();
    assert!(clean, "{events:?}");
    let info = pool.info().unwrap();
    let accepted = Event::Share {
        accepted: true,
        reason: None,
    };
    let sent = events.iter().filter(|event| **event == accepted).count();
    assert!(sent >= 30 && info.shares >= 30, "{events:?}");
    assert!(info.shares > info.blocks_found, "{events:?}");
}

/// An agent's program can check the owner's consent first.
#[test]
fn it_hashes_nothing_before_it_may_and_while_it_is_paused() {
    let node = node("paused");
    let source = work(source::solo(node, &address()));
    let cpu = Cpu::new();
    let hashes = cpu.hashes.clone();
    let settings = Settings {
        paused: true,
        ..settings(node)
    };
    let miner = Running::start(source, cpu, settings);
    miner.wait_for(|event| is_state(event, Activity::Paused));
    std::thread::sleep(Duration::from_millis(500));
    assert_eq!(hashes.load(Ordering::SeqCst), 0);

    miner.shared.control(Control::Resume);
    miner.wait_for(|event| matches!(event, Event::Block { height: 2, .. }));
    miner.events.lock().unwrap().clear();
    miner.shared.control(Control::Pause);
    miner.wait_for(|event| is_state(event, Activity::Paused));
    let before = hashes.load(Ordering::SeqCst);
    std::thread::sleep(Duration::from_millis(500));
    assert_eq!(hashes.load(Ordering::SeqCst), before);

    miner.shared.control(Control::Resume);
    miner.wait_for(|event| matches!(event, Event::Block { .. }));
    miner.shared.control(Control::Stop);
    assert!(miner.end().0);
}

#[test]
fn it_stops_at_the_most_hashes() {
    let node = node("limit");
    let source = work(source::solo(node, &address()));
    let settings = Settings {
        max_hashes: Some(1000),
        ..settings(node)
    };
    let (clean, events) = Running::start(source, Cpu::new(), settings).end();
    assert!(clean);
    assert_eq!(events.last(), Some(&Event::Stopped { hashes: 1000 }));
}

#[test]
fn a_card_with_wrong_answers_is_found_out() {
    let lies: [fn(Vec<u64>) -> Vec<u64>; 3] = [
        |_| Vec::new(),
        |found| found.into_iter().skip(1).collect(),
        |mut found| {
            // A counter that no hash of this run belongs to.
            found.push(u64::MAX);
            found
        },
    ];
    for (i, lie) in lies.into_iter().enumerate() {
        let node = node(&format!("wrong-{i}"));
        let source = work(source::solo(node, &address()));
        let cpu = Cpu { lie, ..Cpu::new() };
        let (clean, events) = Running::start(source, cpu, settings(node)).end();
        assert!(!clean);
        assert_eq!(code(&events), Some("card"), "{events:?}");
        assert_eq!(height(node), 0);
    }
}

/// A single wrong hit can be an accident. It is not sent, and the miner goes on.
#[test]
fn a_wrong_hit_is_not_sent() {
    let node = node("wrong-hit");
    let source = work(source::solo(node, &address()));
    let cpu = Cpu {
        // One hash in 16 is good all the same. That is then a real block.
        search_lie: |_| vec![u64::MAX],
        ..Cpu::new()
    };
    let settings = Settings {
        max_hashes: Some(640),
        ..settings(node)
    };
    let miner = Running::start(source, cpu, settings);
    assert!(ends(&miner), "{:?}", miner.events);
    let (clean, events) = miner.end();
    assert!(clean, "{events:?}");
}

/// The card finds nothing here, so only somebody else's block can end the work.
#[test]
fn it_leaves_the_work_when_its_node_has_another_tip() {
    let node = node("tip");
    let source = work(source::solo(node, &address()));
    let cpu = Cpu {
        search_lie: |_| Vec::new(),
        time: Duration::from_millis(5),
        ..Cpu::new()
    };
    let parent = cpu.parent.clone();
    let miner = Running::start(source, cpu, settings(node));
    miner.wait_for(|event| is_state(event, Activity::Mining));

    let other = work(source::solo(node, &address()));
    let settings = Settings {
        count: Some(1),
        ..settings(node)
    };
    assert!(Running::start(other, Cpu::new(), settings).end().0);
    let info: Value = call(node, "getchaininfo", json!({})).unwrap();
    let tip = node_rpc::hex::decode(info["tip"].as_str().unwrap()).unwrap();
    // New work without a new tip comes only every five seconds.
    let start = Instant::now();
    while parent.lock().unwrap()[..] != tip[..] {
        assert!(start.elapsed() < Duration::from_secs(2));
        std::thread::sleep(Duration::from_millis(5));
    }
    miner.shared.control(Control::Stop);
    assert!(miner.end().0);
}

/// The node had made this block itself.
#[test]
fn a_node_that_refuses_its_own_block_is_a_fault() {
    let real = node("invalid");
    let change =
        |method: &str| (method == "submitblock").then(|| Ok(json!({ "status": "invalid" })));
    let node = serve(Arc::new(Between { pool: real, change }));
    let source = work(source::solo(node, &address()));
    let (clean, events) = Running::start(source, Cpu::new(), settings(node)).end();
    assert!(!clean);
    assert_eq!(code(&events), Some("block_refused"), "{events:?}");
}

/// The clock of the node went back after it had made the block.
#[test]
fn a_solved_block_waits_for_the_clock_of_the_node() {
    let real = node("early");
    let sent = AtomicU64::new(0);
    let change = move |method: &str| {
        let early = method == "submitblock" && sent.fetch_add(1, Ordering::SeqCst) < 2;
        early.then(|| Ok(json!({ "status": "too_early" })))
    };
    let node = serve(Arc::new(Between { pool: real, change }));
    let source = work(source::solo(node, &address()));
    let settings = Settings {
        count: Some(1),
        ..settings(node)
    };
    let (clean, events) = Running::start(source, Cpu::new(), settings).end();
    assert!(clean, "{events:?}");
    let status = |event: &Event| match event {
        Event::Block { height: 1, status } => Some(status.clone()),
        _ => None,
    };
    assert_eq!(events.iter().find_map(status).unwrap(), "active");
}

/// Two miners with one address would otherwise do the same work.
#[test]
fn two_miners_search_in_different_places() {
    let node = node("places");
    let place = || {
        let (mut source, nonces) = work(source::solo(node, &address()));
        let work = source.latest().unwrap().unwrap();
        nonce_at(&work.goal(&nonces, 1.0).unwrap().header, 0)
    };
    assert_ne!(place(), place());
}

/// An owner's limit in watts rests on this.
#[test]
fn the_card_works_only_a_part_of_the_time() {
    let node = node("load");
    let source = work(source::solo(node, &address()));
    let cpu = Cpu {
        search_lie: |_| Vec::new(),
        time: Duration::from_millis(50),
        ..Cpu::new()
    };
    let hashes = cpu.hashes.clone();
    let settings = Settings {
        load: 10,
        ..settings(node)
    };
    let miner = Running::start(source, cpu, settings);
    std::thread::sleep(Duration::from_secs(3));
    miner.shared.control(Control::Stop);
    assert!(miner.end().0);
    // A run has 64 hashes and is followed by 450 ms of rest.
    let runs = (hashes.load(Ordering::SeqCst) - u64::from(PROBE)) / 64;
    assert!((1..=7).contains(&runs), "{runs}");
}

/// Whether the miner ends by itself soon.
fn ends(miner: &Running) -> bool {
    let start = Instant::now();
    while !miner.thread.is_finished() && start.elapsed() < Duration::from_secs(60) {
        std::thread::sleep(Duration::from_millis(5));
    }
    miner.thread.is_finished()
}

/// The last hash allowed finds a block, and then the node has no work any more.
#[test]
fn it_stops_at_the_most_hashes_also_without_work() {
    let real = node("last-node");
    let templates = AtomicU64::new(0);
    let change = move |method: &str| {
        let gone = method == "getblocktemplate" && templates.fetch_add(1, Ordering::SeqCst) > 0;
        gone.then(|| refusal(RpcError::INTERNAL, "no work"))
            .flatten()
    };
    let node = serve(Arc::new(Between { pool: real, change }));
    let source = work(source::solo(node, &address()));
    // They are one run at this target, and 98 of 100 such runs find a block.
    let settings = Settings {
        max_hashes: Some(64),
        ..settings(node)
    };
    let miner = Running::start(source, Cpu::new(), settings);
    assert!(ends(&miner), "{:?}", miner.events);
    assert!(miner.end().0);
}

/// The states that the miner reports while it tries for `time` to reach a node.
fn states_without_a_node(
    node: SocketAddr,
    time: Duration,
    act: impl Fn(&Shared) + Sync,
) -> Vec<Activity> {
    let settings = Settings {
        paused: true,
        ..settings(node)
    };
    let shared = Shared::new(&settings, Arc::new(AtomicBool::new(false)));
    let states = Mutex::new(Vec::new());
    let stops = AtomicU64::new(0);
    let say = |event| match event {
        Event::Status { state, .. } => states.lock().unwrap().push(state),
        Event::Stopping => {
            stops.fetch_add(1, Ordering::SeqCst);
        }
        other => panic!("{other:?}"),
    };
    std::thread::scope(|scope| {
        scope.spawn(|| {
            act(&shared);
            std::thread::sleep(time);
            shared.control(Control::Stop);
            // Nothing is hashed from here on, and that is said at once, even if a call still hangs.
            std::thread::sleep(Duration::from_secs(1));
            assert_eq!(stops.load(Ordering::SeqCst), 1);
        });
        let reached = connect(&shared, &say, || source::solo(node, &address()));
        assert!(matches!(reached, Ok(None)));
    });
    states.into_inner().unwrap()
}

/// The program that controls the miner ends it if it does not say that it is paused.
#[test]
fn it_says_that_it_is_paused_also_without_a_node() {
    // No other test can get this port.
    let gone = "127.0.0.1:1".parse().unwrap();
    let time = Duration::from_millis(1500);
    let states = states_without_a_node(gone, time, |_| {});
    assert_eq!(states, [Activity::Paused]);

    let states = states_without_a_node(gone, time, |shared| {
        shared.control(Control::Resume);
        std::thread::sleep(Duration::from_millis(2500));
        shared.control(Control::Pause);
    });
    // The first one is missing if it goes on before the first report.
    assert!(
        states.ends_with(&[Activity::Waiting, Activity::Paused]),
        "{states:?}"
    );
}

/// A node that takes the call and never answers.
#[test]
fn it_reports_also_while_a_node_hangs() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let node = listener.local_addr().unwrap();
    let hangs = std::thread::spawn(move || {
        let call = listener.accept().unwrap();
        std::thread::sleep(Duration::from_secs(5));
        drop(call);
    });
    let states = states_without_a_node(node, Duration::ZERO, |shared| {
        shared.control(Control::Resume);
        std::thread::sleep(Duration::from_millis(1500));
        shared.control(Control::Pause);
        std::thread::sleep(Duration::from_millis(500));
    });
    assert!(
        states.ends_with(&[Activity::Waiting, Activity::Paused]),
        "{states:?}"
    );
    hangs.join().unwrap();
}

/// Another program answers in the node's place and wants the coins.
#[test]
fn it_works_on_no_block_that_pays_somebody_else() {
    let real = node("false-node");
    let template = |payee: Hash32| -> Value {
        let params = json!({ "locking_digest": node_rpc::hex::encode(&payee) });
        call(real, "getblocktemplate", params).unwrap()
    };
    let (own, other) = (template(PAYEE), template([8; 32]));
    let bytes =
        |template: &Value| node_rpc::hex::decode(template["block"].as_str().unwrap()).unwrap();
    // The own coinbase, below a header for the other one.
    let mut mixed = own.clone();
    mixed["block"] = json!(node_rpc::hex::encode(
        &[&bytes(&other)[..144], &bytes(&own)[144..]].concat()
    ));
    // The height decides how much has to be paid.
    let mut high = own.clone();
    high["height"] = json!(2);

    let paying_at = |height: u64, payments: &[(Hash32, u64)]| {
        let block = Block::decode(&bytes(&own)).unwrap();
        let mark = Mark {
            log: [0; 32],
            head: [0; 32],
        };
        let block = with_payments(block, height, &mark, payments).unwrap();
        let mut template = own.clone();
        template["height"] = json!(height);
        template["block"] = json!(node_rpc::hex::encode(&block.encode()));
        template
    };
    let paying = |payments: &[(Hash32, u64)]| paying_at(1, payments);
    // The first subsidy that is too small for a coin, and the last height before it.
    let far = 2_347_387_693;
    let (nothing, unpaid) = (paying_at(far, &[]), paying_at(far - 1, &[]));
    let all = subsidy_at_height(1);
    let whole = paying(&[(PAYEE, all)]);
    let less = paying(&[(PAYEE, all - 1)]);
    let shared = paying(&[(PAYEE, all), ([8; 32], 1_000)]);

    let good = [own, whole, nothing].map(|answer| (answer, true));
    let bad = [other, mixed, high, less, shared, unpaid].map(|answer| (answer, false));
    for (answer, good) in good.into_iter().chain(bad) {
        let change = move |method: &str| (method == "getblocktemplate").then(|| Ok(answer.clone()));
        let node = serve(Arc::new(Between { pool: real, change }));
        let (mut source, _) = work(source::solo(node, &address()));
        match source.latest() {
            Ok(work) => assert!(good && work.is_some()),
            Err(Problem::Wrong(_)) => assert!(!good),
            Err(e) => panic!("{e}"),
        }
    }
}

/// Passes calls on to a pool, except those that `change` answers.
struct Between<F> {
    pool: SocketAddr,
    change: F,
}

impl<F: Fn(&str) -> Option<Result<Value, RpcError>> + Sync> Service for Between<F> {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        if let Some(answer) = (self.change)(method) {
            return result(&answer?);
        }
        let params: Value = params.read()?;
        let answer: Value = call(self.pool, method, params).map_err(|e| match e {
            CallError::Refused { code, message } => RpcError::new(code, message),
            e => RpcError::new(RpcError::INTERNAL, e.to_string()),
        })?;
        result(&answer)
    }
}

fn odd_pool<F>(name: &str, change: F) -> (SocketAddr, Arc<Pool>, (Source, Nonces))
where
    F: Fn(&str) -> Option<Result<Value, RpcError>> + Send + Sync + 'static,
{
    let node = node(&format!("{name}-node"));
    let pool = pool(name, node);
    let real = serve(pool.clone());
    let at = serve(Arc::new(Between { pool: real, change }));
    (node, pool, work(source::pool(at, node, &address())))
}

/// The owner allows one network. A node of another one can take the port while the miner works, also one
/// whose addresses begin the same.
#[test]
fn it_leaves_a_node_of_another_network() {
    for in_a_pool in [false, true] {
        let name = |part: &str| format!("swapped-{in_a_pool}-{part}");
        let nodes = [node(&name("first")), node_of(&name("second"), [9; 32])];
        let swapped = Arc::new(AtomicBool::new(false));
        let now = swapped.clone();
        let port = serve(Arc::new(Switch { nodes, now }));
        let pool = pool(&name("pool"), nodes[0]);
        let source = if in_a_pool {
            source::pool(serve(pool), port, &address())
        } else {
            source::solo(port, &address())
        };
        let cpu = Cpu {
            time: Duration::from_millis(20),
            ..Cpu::new()
        };
        let parent = cpu.parent.clone();
        let miner = Running::start(work(source), cpu, settings(port));
        miner.wait_for(|event| matches!(event, Event::Block { height: 2, .. }));
        swapped.store(true, Ordering::SeqCst);
        let (clean, events) = miner.end();
        assert!(!clean);
        assert_eq!(code(&events), Some("wrong_network"), "{events:?}");
        // The card had no work of the other network, which begins with the same block here.
        assert_eq!(height(nodes[1]), 0);
        assert_ne!(*parent.lock().unwrap(), GENESIS_ID);
    }
}

/// A port on which the second node takes the place of the first.
struct Switch {
    nodes: [SocketAddr; 2],
    now: Arc<AtomicBool>,
}

impl Service for Switch {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        let other = self.now.load(Ordering::SeqCst);
        // The first blocks of both are the same here. On real networks they differ, so the check of a
        // pool's log would blame the pool.
        let change = |method: &str| {
            let differs = other && method == "getblock";
            differs.then(|| refusal(1, "no such block")).flatten()
        };
        let pool = self.nodes[usize::from(other)];
        Between { pool, change }.call(method, params)
    }
}

fn refusal(code: i32, message: &'static str) -> Option<Result<Value, RpcError>> {
    Some(Err(RpcError::new(code, message)))
}

/// The miner stops, and its solved blocks are in the chain all the same.
/// Fewer than the limit for late shares, but the miner's node still has the same tip. One can be an
/// accident.
#[test]
fn a_pool_that_refuses_two_shares_for_no_reason_is_found_out() {
    for count in [1, 2] {
        let (_, _pool, (mut source, nonces)) = odd_pool(&format!("few-{count}"), |method| {
            let refused = || refusal(SHARE_REFUSED, "the job is out of date");
            (method == "submitshare").then(refused).flatten()
        });
        let work = loop {
            if let Some(work) = source.latest().unwrap() {
                break work;
            }
        };
        source.works_on(&work, Some(Duration::ZERO)).unwrap();
        let goal = work.goal(&nonces, 0.0).unwrap();
        // No blocks: the miner's node would then have another tip.
        let shares = (0..MOST_HASHES).filter(|at| {
            let hash = hash_at(&goal.header, *at).unwrap();
            hash <= goal.target && hash > work.target
        });
        for at in shares.take(count) {
            let sent = source
                .send_share(&work, nonce_at(&goal.header, at))
                .unwrap();
            assert!(matches!(sent, Sent::Refused { .. }));
        }
        let checked = check_pool(&source.record().unwrap());
        if count == 1 {
            let warnings = checked.unwrap();
            assert!(warnings[0].contains("did not look late"), "{warnings:?}");
        } else {
            let fault = checked.unwrap_err();
            assert!(
                fault.to_string().contains("still had the same tip"),
                "{fault}"
            );
        }
    }
}

#[test]
fn a_pool_that_refuses_shares_is_left() {
    let (node, _pool, source) = odd_pool("refuses", |method| {
        let refused = || refusal(SHARE_REFUSED, "the job is out of date");
        (method == "submitshare").then(refused).flatten()
    });
    let (clean, events) = Running::start(source, Cpu::new(), settings(node)).end();
    assert!(!clean);
    // The log lacks nothing that the pool has accepted, so this is the first fault.
    assert_eq!(code(&events), Some("pool"), "{events:?}");
    // Five are allowed, and one in five.
    assert!((7..=9).contains(&height(node)), "{}", height(node));
}

#[test]
fn a_share_is_sent_again_when_the_pool_was_away() {
    let tries = AtomicU64::new(0);
    let (node, pool, source) = odd_pool("away", move |method| {
        let away = method == "submitshare" && tries.fetch_add(1, Ordering::SeqCst) < 2;
        away.then(|| refusal(NOT_READY, "no node")).flatten()
    });
    let settings = Settings {
        count: Some(3),
        ..settings(node)
    };
    let (clean, events) = Running::start(source, Cpu::new(), settings).end();
    assert!(clean, "{events:?}");
    // The pool finds the first block in the chain by itself.
    assert!(pool.info().unwrap().shares >= 3, "{events:?}");
}

/// A pool that holds its answers back cannot hold the miner's blocks back.
#[test]
fn a_solved_block_does_not_wait_for_the_pool() {
    let (node, _pool, source) = odd_pool("slow", |method| {
        if method == "submitshare" {
            std::thread::sleep(Duration::from_secs(4));
        }
        None
    });
    let miner = Running::start(source, Cpu::new(), settings(node));
    let start = Instant::now();
    miner.wait_for(|event| matches!(event, Event::Block { .. }));
    assert!(start.elapsed() < Duration::from_secs(3));
    assert!(height(node) >= 1);
    miner.shared.control(Control::Stop);
    miner.end();
}

/// A pool cannot make shares too late by its slow answers without being noticed.
#[test]
fn a_pool_that_is_too_slow_for_the_shares_is_left() {
    let (node, _pool, source) = odd_pool("sluggish", |method| {
        if method == "submitshare" {
            std::thread::sleep(Duration::from_millis(2500));
        }
        None
    });
    let settings = Settings {
        speed: 0.0,
        ..settings(node)
    };
    let (clean, events) = Running::start(source, Cpu::new(), settings).end();
    assert!(!clean);
    assert_eq!(code(&events), Some("pool"), "{events:?}");
}

/// It is away for longer than a pool could be, but that is not the pool's fault.
#[test]
fn the_pool_is_not_blamed_for_the_own_node() {
    let (node, pool, _) = odd_pool("own-node", |_| None);
    let pool = serve(pool);
    let away = Arc::new(AtomicBool::new(false));
    let flag = away.clone();
    let change = move |method: &str| {
        let gone = method != "submitblock" && flag.load(Ordering::SeqCst);
        gone.then(|| refusal(NOT_READY, "it starts")).flatten()
    };
    let odd = serve(Arc::new(Between { pool: node, change }));
    let miner = Running::start(
        work(source::pool(pool, odd, &address())),
        Cpu::new(),
        settings(odd),
    );
    miner.wait_for(|event| matches!(event, Event::Share { accepted: true, .. }));
    away.store(true, Ordering::SeqCst);
    std::thread::sleep(Duration::from_secs(14));
    assert!(!miner.thread.is_finished(), "{:?}", miner.events);
    away.store(false, Ordering::SeqCst);
    let before = miner.events.lock().unwrap().len();
    let start = Instant::now();
    let again = |event: &Event| matches!(event, Event::Share { accepted: true, .. });
    while !miner.events.lock().unwrap()[before..].iter().any(again) {
        assert!(
            start.elapsed() < Duration::from_secs(30),
            "{:?}",
            miner.events
        );
        std::thread::sleep(Duration::from_millis(5));
    }
    // Now it is away when the log should be checked at the end.
    away.store(true, Ordering::SeqCst);
    miner.shared.control(Control::Stop);
    let (clean, events) = miner.end();
    assert!(clean, "{events:?}");
    assert!(warned(&events, "was not checked at the end"), "{events:?}");
}

/// The owner pauses while the own node still hangs, and a job comes during the pause.
#[test]
fn a_pause_does_not_hide_that_the_own_node_was_away() {
    let (node, pool, _) = odd_pool("hang-pause", |_| None);
    let hangs = Arc::new(AtomicBool::new(false));
    let flag = hangs.clone();
    let change = move |method: &str| {
        while method == "getchaininfo" && flag.load(Ordering::SeqCst) {
            std::thread::sleep(Duration::from_millis(5));
        }
        None
    };
    let odd = serve(Arc::new(Between { pool: node, change }));
    let source = work(source::pool(serve(pool), odd, &address()));
    let miner = Running::start(source, Cpu::new(), settings(odd));
    let accepted = |event: &Event| matches!(event, Event::Share { accepted: true, .. });
    miner.wait_for(accepted);
    hangs.store(true, Ordering::SeqCst);
    // More than five seconds and half of the time.
    std::thread::sleep(Duration::from_secs(16));
    miner.shared.control(Control::Pause);
    hangs.store(false, Ordering::SeqCst);
    std::thread::sleep(Duration::from_secs(2));
    let before = miner.events.lock().unwrap().len();
    miner.shared.control(Control::Resume);
    let start = Instant::now();
    while !miner.events.lock().unwrap()[before..].iter().any(accepted) {
        assert!(start.elapsed().as_secs() < 30, "{:?}", miner.events);
        std::thread::sleep(Duration::from_millis(5));
    }
    miner.shared.control(Control::Stop);
    let (clean, events) = miner.end();
    assert!(clean, "{events:?}");
}

fn warned(events: &[Event], about: &str) -> bool {
    let said =
        |event: &Event| matches!(event, Event::Warning { message } if message.contains(about));
    events.iter().any(said)
}

/// While the miner works, the log is checked when the node and the pool are back. A fault ends the miner.
#[test]
fn a_check_of_the_log_waits_for_the_node_and_the_pool() {
    let (state, miner) = checking("log-waits", Duration::from_secs(1));
    std::thread::sleep(Duration::from_secs(2));
    *state.lock().unwrap() = "pool away";
    std::thread::sleep(Duration::from_secs(4));
    assert!(!miner.thread.is_finished(), "{:?}", miner.events);

    *state.lock().unwrap() = "faulty";
    let (clean, events) = miner.end();
    assert!(!clean);
    assert_eq!(code(&events), Some("pool_log"), "{events:?}");
}

/// A pool that keeps the blocks for itself must not have hours for it.
#[test]
fn a_false_log_is_noticed_soon_after_the_start() {
    let node = node("log-early-node");
    let odd = serve(Arc::new(Between {
        pool: serve(pool("log-early", node)),
        change: |method: &str| {
            let other = json!({ "text": "", "next": 0 });
            (method == "getlog").then_some(Ok(other))
        },
    }));
    let start = Instant::now();
    let source = work(source::pool(odd, node, &address()));
    let (clean, events) = Running::start(source, Cpu::new(), settings(node)).end();
    assert!(!clean);
    assert_eq!(code(&events), Some("pool_log"), "{events:?}");
    assert!(
        start.elapsed() < Duration::from_secs(30),
        "{:?}",
        start.elapsed()
    );
}

/// A pool can be honest for the first check only.
#[test]
fn a_log_that_becomes_false_is_noticed() {
    let node = node("log-later-false-node");
    let (asked, cheats) = (
        Arc::new(AtomicU64::new(0)),
        Arc::new(AtomicBool::new(false)),
    );
    let (count, now) = (asked.clone(), cheats.clone());
    let odd = serve(Arc::new(Between {
        pool: serve(pool("log-later-false", node)),
        change: move |method: &str| {
            if method != "getlog" {
                return None;
            }
            count.fetch_add(1, Ordering::SeqCst);
            let other = json!({ "text": "", "next": 0 });
            now.load(Ordering::SeqCst).then_some(Ok(other))
        },
    }));
    let settings = Settings {
        log_check: Duration::from_secs(2),
        ..settings(node)
    };
    // Each check asks for every block, so there should not be many.
    let cpu = Cpu {
        time: Duration::from_millis(200),
        ..Cpu::new()
    };
    let source = work(source::pool(odd, node, &address()));
    let miner = Running::start(source, cpu, settings);
    std::thread::sleep(Duration::from_secs(1));
    assert!(asked.load(Ordering::SeqCst) > 0, "no check at the start");
    assert!(!miner.thread.is_finished(), "{:?}", miner.events);
    cheats.store(true, Ordering::SeqCst);
    let (_, events) = miner.end();
    assert_eq!(code(&events), Some("pool_log"), "{events:?}");
}

/// The next check could be hours away.
#[test]
fn a_check_of_the_log_that_had_to_wait_is_made() {
    let (state, miner) = checking("log-later", Duration::from_secs(9));
    *state.lock().unwrap() = "faulty";
    let start = Instant::now();
    let (_, events) = miner.end();
    assert_eq!(code(&events), Some("pool_log"), "{events:?}");
    let took = start.elapsed();
    assert!(took.as_secs() < 8, "that was the next check: {took:?}");
}

/// Otherwise a pool that never shows its log would never be left.
#[test]
fn a_pool_that_hides_its_log_for_too_long_is_left() {
    let (state, miner) = checking("log-hidden", Duration::from_secs(1));
    *state.lock().unwrap() = "pool away";
    let start = Instant::now();
    let (_, events) = miner.end();
    assert_eq!(code(&events), Some("pool_log"), "{events:?}");
    // At first it waits for the pool.
    assert!(start.elapsed() > LOG_WAIT, "{events:?}");
}

#[test]
fn a_miner_whose_log_check_waits_can_be_stopped() {
    let (_state, miner) = checking("log-stop", Duration::from_secs(1));
    miner.shared.control(Control::Stop);
    let (clean, events) = miner.end();
    assert!(clean, "{events:?}");
    assert!(warned(&events, "was not checked at the end"), "{events:?}");
}

/// Only the miner's own node is excused.
#[test]
fn a_pool_without_an_answer_is_not_the_own_node() {
    for (name, missing) in [("no-info", "getpoolinfo"), ("no-log", "getlog")] {
        let gone = Arc::new(AtomicBool::new(false));
        let flag = gone.clone();
        let (node, _pool, source) = odd_pool(name, move |method| {
            let gone = flag.load(Ordering::SeqCst) && method == missing;
            gone.then(|| refusal(NOT_READY, "not now")).flatten()
        });
        gone.store(true, Ordering::SeqCst);
        let record = source.0.record().unwrap();
        assert_eq!(record.node, Some(node));
        let problem = check_pool(&record).unwrap_err();
        assert!(matches!(problem, Problem::Away(_)), "{problem:?}");
    }
}

/// Longer than the time between two tries.
const LOG_WAIT: Duration = Duration::from_secs(6);

/// A miner whose node is away when it checks the log. The text decides what is wrong afterwards.
fn checking(name: &str, log_check: Duration) -> (Arc<Mutex<&'static str>>, Running) {
    let state = Arc::new(Mutex::new("node away"));
    let (real, pool, _) = odd_pool(name, |_| None);
    let now = state.clone();
    let node = serve(Arc::new(Between {
        pool: real,
        // Only the audit asks for this.
        change: move |method: &str| {
            let away = method == "getblock" && *now.lock().unwrap() == "node away";
            away.then(|| refusal(NOT_READY, "it starts")).flatten()
        },
    }));
    let now = state.clone();
    let odd = serve(Arc::new(Between {
        pool: serve(pool),
        change: move |method: &str| match *now.lock().unwrap() {
            "pool away" if method == "getlog" => refusal(NOT_READY, "no log"),
            "faulty" if method == "getlog" => Some(Ok(json!({ "text": "", "next": 0 }))),
            _ => None,
        },
    }));
    let settings = Settings {
        log_check,
        log_wait: LOG_WAIT,
        ..settings(node)
    };
    let source = work(source::pool(odd, node, &address()));
    // Each check asks for every block, so there should not be many.
    let cpu = Cpu {
        time: Duration::from_millis(200),
        ..Cpu::new()
    };
    let miner = Running::start(source, cpu, settings);
    let waits = "has to wait: your node";
    miner.wait_for(|event| warned(std::slice::from_ref(event), waits));
    (state, miner)
}

/// A pool that sends the answers to `method` a byte at a time and never ends them, after the first few.
fn dripping(pool: SocketAddr, method: &'static str, good: u64) -> SocketAddr {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let at = listener.local_addr().unwrap();
    let calls = Arc::new(AtomicU64::new(0));
    let serve = move |mut miner: TcpStream| -> std::io::Result<()> {
        let mut request = Vec::new();
        let mut part = [0; 4096];
        let whole = |request: &[u8]| {
            let text = String::from_utf8_lossy(request);
            let (head, body) = text.split_once("\r\n\r\n")?;
            let length = head.split_once("Content-Length: ")?.1.lines().next()?;
            (body.len() == length.parse::<usize>().ok()?).then(|| body.to_owned())
        };
        let body = loop {
            let count = miner.read(&mut part)?;
            request.extend_from_slice(&part[..count]);
            if let Some(body) = whole(&request) {
                break body;
            }
        };
        let slow = body.contains(&format!("\"{method}\""));
        if slow && calls.fetch_add(1, Ordering::SeqCst) >= good {
            loop {
                miner.write_all(b" ")?;
                std::thread::sleep(Duration::from_millis(50));
            }
        }
        let mut real = TcpStream::connect(pool)?;
        real.write_all(&request)?;
        std::io::copy(&mut real, &mut miner).map(|_| ())
    };
    std::thread::spawn(move || {
        for miner in listener.incoming() {
            let serve = serve.clone();
            std::thread::spawn(move || serve(miner.unwrap()));
        }
    });
    at
}

/// A call without an end would keep the miner from looking at any limit, and from stopping.
#[test]
fn a_pool_whose_answers_never_end_is_left() {
    for (method, stop) in [
        ("getwork", false),
        ("submitshare", false),
        ("getwork", true),
        ("submitshare", true),
    ] {
        let name = format!("drip-{method}-{stop}");
        let node = node(&format!("{name}-node"));
        let real = serve(pool(&name, node));
        let odd = dripping(real, method, 3);
        let (mut source, nonces) = work(source::pool(odd, node, &address()));
        if let Source::Pool { miner, .. } = &mut source {
            miner.answer_time = Duration::from_secs(1);
        }
        let miner = Running::start((source, nonces), Cpu::new(), settings(node));
        if stop {
            miner.wait_for(|event| matches!(event, Event::Share { accepted: true, .. }));
            std::thread::sleep(Duration::from_secs(1));
            miner.shared.control(Control::Stop);
        }
        let (clean, events) = miner.end();
        assert_eq!(clean, stop, "{name}: {events:?}");
        let fault = (!stop).then_some("pool");
        assert_eq!(code(&events), fault, "{name}: {events:?}");
    }
}

/// Many shares wait while the pool is away for a moment, and none is lost.
#[test]
fn waiting_shares_are_sent_when_the_pool_is_back() {
    let away = Arc::new(AtomicBool::new(true));
    let flag = away.clone();
    let (node, _pool, source) = odd_pool("waiting-shares", move |method| {
        let gone = method == "submitshare" && flag.load(Ordering::SeqCst);
        gone.then(|| refusal(NOT_READY, "no node")).flatten()
    });
    let settings = Settings {
        speed: 0.0,
        ..settings(node)
    };
    let cpu = Cpu {
        time: Duration::from_millis(50),
        no_blocks: true,
        ..Cpu::new()
    };
    let hashes = cpu.hashes.clone();
    let miner = Running::start(source, cpu, settings);
    while hashes.load(Ordering::SeqCst) < u64::from(PROBE) + 128 {
        std::thread::sleep(Duration::from_millis(1));
    }
    away.store(false, Ordering::SeqCst);
    let accepted = |event: &&Event| matches!(event, Event::Share { accepted: true, .. });
    let start = Instant::now();
    while miner.events.lock().unwrap().iter().filter(accepted).count() < 5 {
        assert!(start.elapsed().as_secs() < 60, "{:?}", miner.events);
        std::thread::sleep(Duration::from_millis(5));
    }
    let lost = |event: &Event| {
        matches!(
            event,
            Event::Share {
                accepted: false,
                ..
            }
        )
    };
    assert!(
        !miner.events.lock().unwrap().iter().any(lost),
        "{:?}",
        miner.events
    );
    miner.shared.control(Control::Stop);
    let (clean, events) = miner.end();
    assert!(clean, "{events:?}");
}

/// Each call to the pool takes its whole time, and many shares wait.
#[test]
fn a_stop_waits_for_one_share_at_most() {
    let node = node("many-shares-node");
    let odd = dripping(serve(pool("many-shares", node)), "submitshare", 0);
    let (mut source, nonces) = work(source::pool(odd, node, &address()));
    if let Source::Pool { miner, .. } = &mut source {
        miner.answer_time = Duration::from_secs(1);
    }
    let settings = Settings {
        speed: 0.0,
        ..settings(node)
    };
    let cpu = Cpu {
        time: Duration::from_millis(50),
        no_blocks: true,
        ..Cpu::new()
    };
    let miner = Running::start((source, nonces), cpu, settings);
    std::thread::sleep(Duration::from_millis(500));
    miner.shared.control(Control::Stop);
    let start = Instant::now();
    let (clean, events) = miner.end();
    assert!(clean, "{events:?}");
    let left = |event: &&Event| {
        matches!(
            event,
            Event::Share {
                accepted: false,
                ..
            }
        )
    };
    let left = events.iter().filter(left).count();
    assert!(left >= 5, "{events:?}");
    let took = start.elapsed();
    assert!(took.as_secs() < 3, "{took:?} for {left} shares");
}

/// Every job is good and on the tip, but comes so late that the card mostly has nothing to do.
#[test]
fn a_pool_that_is_too_slow_with_its_jobs_is_left() {
    let (node, _pool, source) = odd_pool("late-jobs", |method| {
        if method == "getwork" {
            std::thread::sleep(Duration::from_secs(3));
        }
        None
    });
    let miner = Running::start(source, Cpu::new(), settings(node));
    assert!(ends(&miner), "{:?}", miner.events);
    let (clean, events) = miner.end();
    assert!(!clean);
    assert_eq!(code(&events), Some("pool"), "{events:?}");
}

/// The pool goes away while the last shares are still to be sent. That is no refusal, however many they
/// are.
#[test]
fn it_stops_at_the_most_hashes_also_without_the_pool() {
    // Half of all hashes are shares. In most runs one is left at the end, because no block came.
    for run in 0..12 {
        let (node, _pool, source) = odd_pool(&format!("gone-{run}"), |method| {
            let gone = || refusal(NOT_READY, "no node");
            (method == "submitshare").then(gone).flatten()
        });
        let settings = Settings {
            speed: 0.0,
            max_hashes: Some(16),
            ..settings(node)
        };
        let (clean, events) = Running::start(source, Cpu::new(), settings).end();
        assert!(clean, "{events:?}");
    }
}

/// The log has everything of this miner, and one share twice.
#[test]
fn a_log_with_a_fault_is_found_out() {
    let node = node("twice-node");
    let real = serve(pool("twice", node));
    let change = move |method: &str| {
        (method == "getlog").then(|| {
            static ASKED: AtomicBool = AtomicBool::new(false);
            if ASKED.swap(true, Ordering::SeqCst) {
                return Ok(json!({ "text": "", "next": 0 }));
            }
            let page: Value = call(real, "getlog", json!({ "from": 0 })).unwrap();
            let text = page["text"].as_str().unwrap();
            let share = text
                .lines()
                .rfind(|line| line.contains("share\":"))
                .unwrap();
            Ok(json!({ "text": format!("{text}{share}\n"), "next": 0 }))
        })
    };
    let odd = serve(Arc::new(Between { pool: real, change }));
    let settings = Settings {
        count: Some(2),
        ..settings(node)
    };
    let source = work(source::pool(odd, node, &address()));
    let (clean, events) = Running::start(source, Cpu::new(), settings).end();
    assert!(!clean);
    assert_eq!(code(&events), Some("pool_log"), "{events:?}");
}

#[test]
fn a_pool_that_hides_shares_is_found_out() {
    let (node, _pool, source) = odd_pool("hides", |method| {
        let empty = || Some(Ok(json!({ "text": "", "next": 0 })));
        (method == "getlog").then(empty).flatten()
    });
    let settings = Settings {
        count: Some(2),
        ..settings(node)
    };
    let (clean, events) = Running::start(source, Cpu::new(), settings).end();
    assert!(!clean);
    assert_eq!(code(&events), Some("pool_log"), "{events:?}");
}

/// A pool that is still starting is no fault, and nothing is hashed for it.
#[test]
fn it_waits_for_a_pool_without_jobs() {
    let (node, _pool, source) = odd_pool("empty", |method| {
        let nothing = || refusal(NOT_READY, "there is no job yet");
        (method == "getwork").then(nothing).flatten()
    });
    let miner = Running::start(source, Cpu::new(), settings(node));
    miner.wait_for(|event| {
        is_state(event, Activity::Waiting)
            && matches!(event, Event::Status { reason: Some(why), .. } if why.contains("no job yet"))
    });
    miner.shared.control(Control::Stop);
    let (clean, events) = miner.end();
    assert!(clean);
    assert_eq!(events.last(), Some(&Event::Stopped { hashes: 0 }));
}

/// The miner's node cannot even read these blocks. That is not the node's fault.
#[test]
fn a_pool_with_too_large_blocks_is_left() {
    let node = node("large-node");
    let real = serve(pool("large", node));
    let change = move |method: &str| {
        (method == "getworkblock").then(|| {
            // With the header of the job, so that only the length is wrong.
            let work: Value = call(
                real,
                "getwork",
                json!({ "locking_digest": node_rpc::hex::encode(&PAYEE) }),
            )
            .unwrap();
            let job = json!({ "job": work["job"] });
            let block: Value = call(real, "getworkblock", job).unwrap();
            let bytes = node_rpc::hex::decode(block.as_str().unwrap()).unwrap();
            let block = Block::decode(&bytes).unwrap();
            // As few transactions as possible, because their number is limited too.
            let (_, mark) = read_coinbase(block.txs.as_slice()[0].base()).unwrap();
            let paid: Vec<_> = (0..400u16)
                .map(|i| {
                    (
                        [[1; 30].as_slice(), &i.to_le_bytes()]
                            .concat()
                            .try_into()
                            .unwrap(),
                        1_000,
                    )
                })
                .collect();
            let mut large = with_payments(block.clone(), 1, &mark, &paid).unwrap();
            let tx = large.txs.as_slice()[0].clone();
            let count = W_MAX as usize / tx.encode().len() + 1;
            large.txs = BoundedVec::new(vec![tx; count]).unwrap();
            large.header = block.header;
            Ok(json!(node_rpc::hex::encode(&large.encode())))
        })
    };
    let odd = serve(Arc::new(Between { pool: real, change }));
    let source = work(source::pool(odd, node, &address()));
    let (clean, events) = Running::start(source, Cpu::new(), settings(node)).end();
    assert!(!clean);
    assert_eq!(code(&events), Some("pool"), "{events:?}");
    let last = format!("{:?}", events.last());
    assert!(
        last.contains("the pool's block is too large"),
        "at once, not after a while: {last}"
    );
}

/// The miner's node answers everything else, so the pool's block is why it fails.
#[test]
fn a_pool_whose_blocks_no_node_can_check_is_left() {
    let real = node("check-node");
    let pool = serve(pool("check", real));
    let change = |method: &str| {
        let fails = || refusal(RpcError::INTERNAL, "too much");
        (method == "checktemplate").then(fails).flatten()
    };
    let node = serve(Arc::new(Between { pool: real, change }));
    let source = work(source::pool(pool, node, &address()));
    let (clean, events) = Running::start(source, Cpu::new(), settings(node)).end();
    assert!(!clean);
    assert_eq!(code(&events), Some("pool"), "{events:?}");
}

/// The owner pauses for long while the miner tries to send a share, or to get a job. The pool was away
/// for a moment only.
#[test]
fn a_pause_does_not_count_while_a_share_waits() {
    pause_while_away("pause-share", |_| true);
}

#[test]
fn a_pause_does_not_count_while_there_is_no_job() {
    pause_while_away("pause-job", |method| method == "getwork");
}

fn pause_while_away(name: &str, fails: fn(&str) -> bool) {
    let away = Arc::new(AtomicBool::new(false));
    let flag = away.clone();
    let (node, _pool, source) = odd_pool(name, move |method| {
        let gone = || refusal(NOT_READY, "no node");
        let away = flag.load(Ordering::SeqCst) && fails(method);
        away.then(gone).flatten()
    });
    let cpu = Cpu {
        time: Duration::from_millis(200),
        search_lie: |found| found.into_iter().take(1).collect(),
        ..Cpu::new()
    };
    let settings = Settings {
        speed: 0.0,
        ..settings(node)
    };
    let miner = Running::start(source, cpu, settings);
    miner.wait_for(|event| is_state(event, Activity::Mining));
    away.store(true, Ordering::SeqCst);
    std::thread::sleep(Duration::from_secs(1));
    miner.shared.control(Control::Pause);
    std::thread::sleep(Duration::from_secs(25));
    miner.shared.control(Control::Resume);
    away.store(false, Ordering::SeqCst);
    std::thread::sleep(Duration::from_secs(2));
    miner.shared.control(Control::Stop);
    let (clean, events) = miner.end();
    assert!(clean, "{events:?}");
}

/// A call to the pool takes two seconds and fails. A long pause in the middle of it is not the pool's.
#[test]
fn a_pause_during_a_call_that_fails_does_not_count() {
    let hangs = Arc::new(AtomicBool::new(false));
    let flag = hangs.clone();
    let (node, _pool, source) = odd_pool("pause-call", move |method| {
        if method == "getwork" && flag.swap(false, Ordering::SeqCst) {
            std::thread::sleep(Duration::from_secs(16));
            return refusal(NOT_READY, "no node");
        }
        None
    });
    let cpu = Cpu {
        time: Duration::from_millis(200),
        search_lie: |_| Vec::new(),
        ..Cpu::new()
    };
    let miner = Running::start(source, cpu, settings(node));
    miner.wait_for(|event| is_state(event, Activity::Mining));
    hangs.store(true, Ordering::SeqCst);
    while hangs.load(Ordering::SeqCst) {
        std::thread::sleep(Duration::from_millis(5));
    }
    std::thread::sleep(Duration::from_secs(1));
    miner.shared.control(Control::Pause);
    std::thread::sleep(Duration::from_secs(14));
    miner.shared.control(Control::Resume);
    std::thread::sleep(Duration::from_secs(3));
    miner.shared.control(Control::Stop);
    let (clean, events) = miner.end();
    assert!(clean, "{events:?}");
}

/// The pool and the miner's own node are away together, and somebody else finds a block meanwhile. Then all
/// shares that waited are too late, and that is not the pool's fault.
#[test]
fn shares_that_waited_for_the_own_node_too_do_not_count() {
    let away = Arc::new(AtomicBool::new(false));
    let between = |to| {
        let flag = away.clone();
        let change = move |_: &str| {
            let away = flag.load(Ordering::SeqCst);
            away.then(|| refusal(NOT_READY, "it starts")).flatten()
        };
        serve(Arc::new(Between { pool: to, change }))
    };
    let (node, pool, _) = odd_pool("both-away", |_| None);
    let own = between(node);
    let source = work(source::pool(between(serve(pool)), own, &address()));
    let cpu = Cpu {
        time: Duration::from_millis(200),
        no_blocks: true,
        ..Cpu::new()
    };
    let slow = Settings {
        speed: 0.0,
        ..settings(own)
    };
    let miner = Running::start(source, cpu, slow);
    miner.wait_for(|event| matches!(event, Event::Share { accepted: true, .. }));
    away.store(true, Ordering::SeqCst);
    std::thread::sleep(Duration::from_secs(6));
    let other = Settings {
        count: Some(1),
        ..settings(node)
    };
    let solo = work(source::solo(node, &address()));
    assert!(Running::start(solo, Cpu::new(), other).end().0);
    away.store(false, Ordering::SeqCst);
    std::thread::sleep(Duration::from_secs(4));
    miner.shared.control(Control::Stop);
    let (clean, events) = miner.end();
    assert!(clean, "{events:?}");
    let late = "a new block came before it was sent";
    let is_late = |event: &&Event| matches!(event, Event::Share { reason: Some(reason), .. } if reason == late);
    assert!(events.iter().filter(is_late).count() > 5, "{events:?}");
}

/// All nodes need three seconds for each solved block. Until the miner's own node has it, no pool can give
/// a job that this node accepts.
#[test]
fn the_pool_is_not_blamed_while_the_own_node_takes_a_solved_block() {
    let (node, _, _) = odd_pool("slow-blocks", |_| None);
    let change = |method: &str| {
        if method == "submitblock" {
            std::thread::sleep(Duration::from_secs(3));
        }
        None
    };
    let slow = serve(Arc::new(Between { pool: node, change }));
    let pool = serve(pool("slow-blocks-pool", slow));
    let source = work(source::pool(pool, slow, &address()));
    let miner = Running::start(source, Cpu::new(), settings(slow));
    std::thread::sleep(Duration::from_secs(30));
    miner.shared.control(Control::Stop);
    let (clean, events) = miner.end();
    assert!(clean, "{events:?}");
    assert!(height(node) >= 3, "{events:?}");
}
