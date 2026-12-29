//! Puts the parts of a node together, and takes them apart again.
//!
//! In the directory: the block archive with its lock, `index.redb` (unspent coins), `headers.redb`,
//! `bodies/` (blocks that wait for their parent, emptied at every start), `waiting` (transactions),
//! `peers.dat` (addresses of other nodes) and `synced` (empty, there once a first sync has ended).
//! The archive is the only file that cannot be made again.

use crate::args::{Choice, Options};
use crate::link::{refusal, Link, Methods, Shared, Store};
use crate::testnet::{utc, Testnet, PUBLIC};
use crate::{local, Result, VERSION};
use core_types::codec::{BlockHeader, Reader, Wire};
use devnet::genesis::REGTEST;
use devnet::launch;
use node::archive::DEFAULT_SEGMENT_BYTES;
use node::error::StoreError;
use node::fs::DirFs;
use node::genesis::{NetworkConfig, OpenError};
use node::header_rules::RealHeaders;
use node::index::{OutPoint, UtxoIndex};
use node::mempool::{Mempool, MAX_LOST_BLOCKS};
use node::p2p::finder::{self, Finder, Now, Seed};
use node::p2p::header_store::{HeaderStore, HEADER_CACHE_BYTES};
use node::p2p::headers::HeaderTree;
use node::p2p::message::{FULL_HISTORY, RECENT_BLOCKS, RECENT_SERVED};
use node::p2p::network::{Clock, Config};
use node::p2p::service::Service;
use node::p2p::storage::{load_headers, Bodies, Storage, StoreAndPool};
use node::p2p::sync::{HeaderSync, MAX_FUTURE};
use node::redb_index::RedbIndex;
use node::rules::sha3;
use node::spending::Spending;
use node_rpc::hex::encode;
use node_rpc::server::Server;
use node_rpc::service::Node;
use signal_hook::consts::{SIGINT, SIGTERM};
use signal_hook::flag;
use std::fs::{self, File};
use std::io::{self, Write};
use std::net::TcpListener;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

const INDEX_CACHE_BYTES: usize = 64 << 20;
/// A node whose last block is not older than this, in seconds, needs no other first sync after the
/// one that has ended.
const RECENT: u64 = 2 * 3_600;
/// How often the addresses of other nodes are written to disk. A crash loses the news since then.
const SAVE_PEERS_EVERY: Duration = Duration::from_secs(600);
/// How often the node looks at itself, and tells the operator at most.
const LOOK_EVERY: Duration = Duration::from_secs(5);
/// How soon it notices that it should stop.
const STEP: Duration = Duration::from_millis(100);

/// With `--drop-signatures`: how many of the last blocks keep them, or 15 days. A day more than the
/// node promises to others, for a branch that overtakes.
const KEEP_SIGNATURES: u64 = 10_800;
const _: () = assert!(KEEP_SIGNATURES > RECENT_SERVED && KEEP_SIGNATURES > MAX_LOST_BLOCKS as u64);
/// How long the node waits after it could not drop any, for example because the disk is full.
const DROP_AGAIN: Duration = Duration::from_secs(600);

const INDEX_FILE: &str = "index.redb";
const PEERS_FILE: &str = "peers.dat";
/// Without it a restart could end a first sync for which the seeds have not answered.
const SYNCED_FILE: &str = "synced";

/// Tells the operator something. Nothing happens if nobody can read it.
fn say(text: impl std::fmt::Display) {
    let _ = writeln!(io::stdout(), "{text}");
}

fn unix_now() -> u64 {
    Clock::system().unix()
}

/// Adds the name of the file or address to an error.
fn at<E: std::fmt::Display>(what: impl std::fmt::Display) -> impl FnOnce(E) -> String {
    move |e| format!("{what}: {e}")
}

/// The network that the node runs.
struct Network {
    config: NetworkConfig,
    /// For people.
    name: String,
    /// What the interface for programs calls it. It decides the prefix of the addresses.
    kind: &'static str,
    /// Its own first nodes.
    seeds: Vec<Seed>,
}

impl Network {
    fn choose(choice: &Choice) -> Result<Network> {
        let read = |file: &Path| fs::read_to_string(file).map_err(at(file.display()));
        let rehearsal = |name: &str, config| Network {
            config,
            name: name.into(),
            // The addresses of a rehearsed launch have the same prefix.
            kind: "regtest",
            seeds: Vec::new(),
        };
        let testnet = match choice {
            Choice::Local => return Ok(rehearsal("local", REGTEST)),
            Choice::Launch(file) => {
                let config = launch::read(&read(file)?).map_err(at(file.display()))?;
                return Ok(rehearsal("rehearsed launch", config));
            }
            Choice::File(file) => Testnet::read(&read(file)?).map_err(at(file.display()))?,
            Choice::Public => Testnet::read(PUBLIC.ok_or(
                "The public test network is not open yet. Add --local to run the local test network \
                 on computers of your own.",
            )?)?,
        };
        Ok(Network {
            name: testnet.name.as_str().into(),
            kind: "testnet",
            seeds: testnet.seeds(),
            config: testnet.config,
        })
    }
}

/// Runs until a signal comes, or until the node cannot go on.
pub fn run(options: &Options) -> Result<()> {
    let network = Network::choose(&options.network)?;
    let stop = Arc::new(AtomicBool::new(false));
    for signal in [SIGINT, SIGTERM] {
        // A second signal ends the program at once. This one must be registered first.
        flag::register_conditional_shutdown(signal, 1, stop.clone())?;
        flag::register(signal, stop.clone())?;
    }

    let parts = Parts::open(options, &network)?;
    let (link, chain) = (parts.link, parts.chain);
    say(format_args!(
        "Test network only: these coins have no value.\nNetwork: {}\nGenesis ID: {}\n\
         Programs on this computer: {}\nOther nodes: {}",
        network.name,
        encode(&network.config.expected_genesis_id),
        parts.rpc.address()?,
        match parts.methods.listening {
            Some(address) => address.to_string(),
            None => "no incoming connections (--listen allows them)".into(),
        }
    ));
    let wait = network.config.genesis_time.saturating_sub(unix_now());
    if wait > 0 {
        say(format_args!(
            "This network opens in {} h {} min, at {}. Nodes accept blocks from {} minutes before.",
            wait / 3_600,
            wait % 3_600 / 60,
            utc(network.config.genesis_time),
            MAX_FUTURE / 60
        ));
    }
    if parts.methods.seeds == 0 {
        say("No seeds, so this node connects only to nodes that it knows already (--seed).");
    }
    let (rpc, methods) = (parts.rpc, Arc::new(parts.methods));
    // It ends with the program.
    thread::Builder::new()
        .name("rpc".into())
        .spawn(move || rpc.serve(methods))?;

    let file = options.dir.join(PEERS_FILE);
    let failure = watch(&link, &chain, options, &stop);
    // A second signal still works while this waits for the block that is being checked.
    save_peers(&link, &file);
    link.stop();
    match failure {
        None => {
            say("Stopped.");
            Ok(())
        }
        Some(failure) => Err(format!("The node cannot go on: {failure}. Start it again.").into()),
    }
}

struct Parts {
    link: Arc<Link>,
    chain: Arc<StoreAndPool<Store>>,
    rpc: Server,
    methods: Methods,
}

impl Parts {
    fn open(options: &Options, network: &Network) -> Result<Parts> {
        let dir = &options.dir;
        // Before the directory is touched. `open` checks it again.
        let genesis = network.config.genesis_block()?;
        let genesis = BlockHeader::read(&mut Reader::new(&genesis))
            .map_err(|e| format!("the genesis block: {e:?}"))?;
        // A port in use should not cost a long start first.
        let rpc = Server::bind(local(options.rpc_port)).map_err(at(local(options.rpc_port)))?;
        let listener = match options.listen {
            Some(address) => Some(TcpListener::bind(address).map_err(at(address))?),
            None => None,
        };

        // This locks the directory, so it comes before every other file.
        let store = open_store(dir, &network.config)?;

        let clock = Clock::system();
        let now = Now::read(&clock);
        let path = dir.join("headers.redb");
        let headers = HeaderStore::open(&path, HEADER_CACHE_BYTES)
            .and_then(|store| HeaderTree::open(store, genesis, sha3))
            .map_err(at(path.display()))?;
        let mut headers = HeaderSync::new(headers, RealHeaders, sha3, now);
        load_headers(&mut headers, &store).map_err(at(path.display()))?;

        let mut mempool = Mempool::new(store.tip());
        let path = dir.join("waiting");
        mempool
            .keep_in(&path, &network.config.expected_genesis_id)
            .map_err(at(path.display()))?;
        // Otherwise they would wait for the next block or call before peers can hear of them.
        mempool
            .follow(&store, now.unix)
            .map_err(at(dir.display()))?;
        let tip = headers.tree().header(&store.tip());
        let is_recent = tip.is_some_and(|tip| now.unix < tip.timestamp.get() + RECENT)
            && dir.join(SYNCED_FILE).exists();
        say(format_args!("Starting at height {}.", store.height()));
        // What is gone stays gone, also without the option.
        let services = match options.drop_signatures || store.has_dropped_signatures() {
            true => RECENT_BLOCKS,
            false => FULL_HISTORY,
        };
        if options.drop_signatures {
            say(format_args!(
                "Only the last {KEEP_SIGNATURES} blocks keep their signatures (--drop-signatures)."
            ));
        } else if services == RECENT_BLOCKS {
            say("The signatures of old blocks are gone, so this node gives others only recent blocks.");
        }

        let chain = Arc::new(StoreAndPool {
            store: Arc::new(Mutex::new(store)),
            mempool: Mutex::new(mempool),
        });
        let path = dir.join("bodies");
        let storage = Storage {
            blocks: chain.store.clone(),
            bodies: Bodies::open(&path).map_err(at(path.display()))?,
            pool: Some(chain.clone()),
            waiting: Some(chain.clone()),
        };
        let config = Config {
            genesis_id: network.config.expected_genesis_id,
            services,
            agent: format!("/continuon-node:{VERSION}/"),
            wants_transactions: true,
        };
        // The operator's own list takes the place of the network's.
        let seeds = match options.seeds.is_empty() {
            true => network.seeds.clone(),
            false => options.seeds.clone(),
        };
        let seed_count = seeds.len();
        let finder = finder(options, seeds, services, now)?;
        // The first node of a network has nobody to wait for.
        let is_first = seed_count == 0 && finder.table().is_empty();
        let service = Service::start(config, finder, headers, Some(storage), sha3, clock)?;
        if is_recent || is_first {
            service.first_sync_done();
        }
        let listening = listener.map(|listener| service.listen(listener));
        let listening = listening.transpose()?;

        let link = Arc::new(Link::new(service));
        let node = Node::sharing(
            network.kind,
            network.config.expected_genesis_id,
            chain.clone(),
            unix_now,
            Some(Box::new(Shared(link.clone()))),
        );
        let methods = Methods {
            node,
            link: link.clone(),
            chain: chain.clone(),
            listening,
            network: network.name.clone(),
            seeds: seed_count,
        };
        Ok(Parts {
            link,
            chain,
            rpc,
            methods,
        })
    }
}

/// Opens the blocks and their index. A damaged index is made again from the blocks.
fn open_store(dir: &Path, config: &NetworkConfig) -> Result<Store> {
    let path = dir.join(INDEX_FILE);
    let open = |anew: bool| -> std::result::Result<Store, OpenError> {
        // Only a program that has locked the directory may touch the index.
        let archive = DirFs::open(dir).map_err(|e| OpenError::Store(e.into()))?;
        if anew {
            fs::remove_file(&path).map_err(|e| OpenError::Store(e.into()))?;
        }
        let index = RedbIndex::open(&path, INDEX_CACHE_BYTES).map_err(OpenError::Store)?;
        config.open(archive, DEFAULT_SEGMENT_BYTES, index, Spending::REAL)
    };
    let store = open_or_heal(open, |why| {
        say(format_args!(
            "{} is damaged: {why}. The node makes it again from the blocks, which takes hours if the \
             chain is long.",
            path.display()
        ));
    });
    Ok(store.map_err(at(dir.display()))?)
}

/// Opens with `false`, and once more with `true` if the index is damaged. The database checks its own
/// pages less than this node checks the rows in them, and it panics on some of the damaged ones.
fn open_or_heal<T>(
    mut open: impl FnMut(bool) -> std::result::Result<T, OpenError>,
    tell: impl FnOnce(&str),
) -> std::result::Result<T, OpenError> {
    // After a panic nothing of the first try is used.
    let why = match catch_unwind(AssertUnwindSafe(|| open(false))) {
        Ok(Err(OpenError::Store(StoreError::IndexCorrupt(why)))) => why,
        Ok(done) => return done,
        Err(_) => "the database cannot read it",
    };
    tell(why);
    open(true)
}

/// Whom the node connects to: the seeds, and the peers it knows from its last run.
fn finder(options: &Options, seeds: Vec<Seed>, services: u64, now: Now) -> Result<Finder> {
    let config = finder::Config {
        seeds,
        own: options.announce.map(|address| (address, services)),
        private: options.private,
    };
    let mut random = [0; 32];
    getrandom::fill(&mut random).map_err(at("no random numbers from the system"))?;
    let path = options.dir.join(PEERS_FILE);
    let saved = match fs::read(&path) {
        Ok(saved) => saved,
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            return Ok(Finder::new(config, sha3, random, now))
        }
        Err(e) => return Err(at(path.display())(e).into()),
    };
    let restored = Finder::restore(config.clone(), sha3, random, now, &saved);
    Ok(restored.unwrap_or_else(|_| {
        // The seeds and the peers will name others.
        say(format_args!(
            "{} is damaged and starts anew.",
            path.display()
        ));
        Finder::new(config, sha3, random, now)
    }))
}

fn save_peers(link: &Link, path: &Path) {
    let Some(peers) = link.with(Service::save) else {
        return;
    };
    // Not the old file, so that a crash leaves one that is whole.
    let new = path.with_extension("new");
    let written = File::create(&new)
        .and_then(|mut file| file.write_all(&peers).and_then(|()| file.sync_all()))
        .and_then(|()| fs::rename(&new, path));
    if let Err(e) = written {
        say(format_args!(
            "Cannot save the known nodes: {}: {e}",
            path.display()
        ));
    }
}

/// Waits for the signal, and tells the operator what happens. Returns why the node cannot go on, if
/// it cannot.
fn watch(
    link: &Link,
    chain: &StoreAndPool<Store>,
    options: &Options,
    stop: &AtomicBool,
) -> Option<String> {
    let dir = &options.dir;
    let (peers, synced) = (dir.join(PEERS_FILE), dir.join(SYNCED_FILE));
    let mut drop_at = options.drop_signatures.then(Instant::now);
    let mut told_of_dropping = None;
    let mut told_of_old = false;
    let mut saved = Instant::now();
    let mut told = (None, None);
    let mut told_of_waiting = None;
    let mut told_of_refusal = None;
    loop {
        // A panic on another thread ends one connection or call, and a stranger must not be able to
        // stop the node with one.
        if !link.with(Service::is_running)? {
            return Some("an error in the program (see above)".into());
        }
        if let Err(e) = check(chain) {
            return Some(e);
        }
        // After a failure, the next look tries again.
        if link.with(|service| service.with_headers(|h| !h.is_first_sync()))? && !synced.exists() {
            let _ = File::create(&synced);
        }
        let (tip, failure, headers) = link.with(|service| {
            let (height, best, failure) = service.with_headers(|headers| {
                let tree = headers.tree();
                let failure = headers.failure().map(ToString::to_string);
                (tree.active_height(), tree.best_height(), failure)
            });
            let others = service.network().connections();
            let tip = (height, best, service.is_synced(), others > 0);
            (tip, service.last_failure(), failure)
        })?;
        if let Some(failure) = headers {
            return Some(format!("the headers: {failure}"));
        }
        let refusal = refusal(chain);
        let tip = (tip, refusal.is_some());
        if told.0 != Some(tip) {
            let ((height, best, synced, has_others), refuses) = tip;
            let state = match (synced, has_others) {
                _ if refuses => "but not on the chain with the most work",
                (_, false) => "not connected to other nodes",
                (true, _) => "up to date",
                (false, _) => "syncing",
            };
            say(format_args!("Height {height} of {best}, {state}."));
            told.0 = Some(tip);
        }
        if told_of_refusal != refusal {
            refusal.iter().for_each(say);
            told_of_refusal = refusal;
        }
        if told.1 != failure {
            if let Some(failure) = &failure {
                say(format_args!(
                    "A failure of this computer: {failure}. The node tries again."
                ));
            }
            told.1 = failure;
        }
        let failure = chain.mempool.lock().ok();
        let failure = failure.and_then(|m| m.save_failure().map(str::to_owned));
        if told_of_waiting != failure {
            say(match &failure {
                Some(why) => format!("Waiting payments cannot be saved for a restart: {why}"),
                None => "Waiting payments are saved again.".into(),
            });
            told_of_waiting = failure;
        }
        let needs_old = link.with(Service::needs_old_blocks)?;
        if needs_old && !told_of_old {
            say("No connected node keeps the old blocks that this node needs next. It looks for others.");
        }
        told_of_old = needs_old;
        // One file at a time, because blocks and programs have to wait meanwhile.
        if drop_at.is_some_and(|at| Instant::now() >= at) {
            let failure = drop_signatures(chain).err().map(|e| e.to_string());
            if let Some(why) = failure.as_ref().filter(|_| told_of_dropping != failure) {
                say(format_args!(
                    "Old signatures cannot be dropped: {why}. The node tries again."
                ));
            }
            let wait = failure.as_ref().map_or(Duration::ZERO, |_| DROP_AGAIN);
            drop_at = Some(Instant::now() + wait);
            told_of_dropping = failure;
        }
        if saved.elapsed() >= SAVE_PEERS_EVERY {
            save_peers(link, &peers);
            saved = Instant::now();
        }
        let next = Instant::now() + LOOK_EVERY;
        while Instant::now() < next {
            if stop.load(Ordering::SeqCst) {
                return None;
            }
            thread::sleep(STEP);
        }
    }
}

/// Drops the signatures of one more file of old blocks, if there is one.
fn drop_signatures(chain: &StoreAndPool<Store>) -> std::result::Result<(), StoreError> {
    // After a panic, `check` ends the node.
    let Ok(mut store) = chain.store.lock() else {
        return Ok(());
    };
    store.drop_signatures(KEEP_SIGNATURES).map(drop)
}

/// Whether the block store still works. After some failures it does only once it is opened again.
fn check(chain: &StoreAndPool<Store>) -> std::result::Result<(), String> {
    let store = chain.store.lock();
    let store = store.map_err(|_| "an error in the program (see above)")?;
    if chain.mempool.is_poisoned() {
        return Err("an error in the program (see above)".into());
    }
    let nowhere = OutPoint {
        txid: [0; 32],
        vout: 0,
    };
    let read = store
        .next_block()
        .map(drop)
        .and_then(|()| store.index().coin(&nowhere));
    match read {
        // Other failures can pass.
        Err(e @ StoreError::NeedsReopen) => Err(e.to_string()),
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The index is made again after an error of the index and after a panic of the database, once. Any
    /// other error stays, because without the index there is nothing left to look at.
    #[test]
    fn what_makes_the_index_again() {
        type Opened = std::result::Result<u8, OpenError>;
        let corrupt = || OpenError::Store(StoreError::IndexCorrupt("a row is wrong"));
        let run = |first: fn() -> Opened, second: Opened| {
            let (mut calls, mut told) = (Vec::new(), None);
            let mut second = Some(second);
            let open = |anew| {
                calls.push(anew);
                match anew {
                    false => first(),
                    true => second.take().unwrap(),
                }
            };
            let done = open_or_heal(open, |why| told = Some(why.to_string()));
            (done.ok(), calls, told.unwrap_or_default())
        };
        let damaged = || Err(OpenError::Store(StoreError::IndexCorrupt("a row is wrong")));
        let healed = (Some(2), vec![false, true]);
        let (done, calls, told) = run(damaged, Ok(2));
        assert_eq!(
            ((done, calls), &told[..]),
            (healed.clone(), "a row is wrong")
        );
        let (done, calls, told) = run(|| panic!("a page is wrong"), Ok(2));
        assert_eq!((done, calls), healed);
        assert_eq!(told, "the database cannot read it");
        assert_eq!(run(damaged, Err(corrupt())).0, None);
        for first in
            [|| Ok(1), || Err(OpenError::Store(StoreError::NeedsReopen))] as [fn() -> Opened; 2]
        {
            let (_, calls, told) = run(first, Ok(2));
            assert_eq!((calls, &told[..]), (vec![false], ""));
        }
    }
}
