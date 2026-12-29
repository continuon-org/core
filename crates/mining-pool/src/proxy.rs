//! The miner's side of a connection to a pool on another computer. It checks what comes, and looks like
//! a pool on this computer, so that [`crate::miner`] and [`crate::audit`] need not know the difference.
//!
//! Nobody on the way is trusted. The miner knows the pool's name ([`crate::sign`]), and with it:
//!
//! - a job counts only with the pool's signature, and its transactions must be those of its header;
//! - the log is handed on only up to a signed job, because the job fixes every byte before it;
//! - what the pool says beside that is compared with the log, as far as anybody relies on it.

use crate::job::{Checked, Work};
use crate::journal::{lines, parse};
use crate::ledger::{line_head, Entry, Fault, HeaderRest, Ledger, LIVE_JOBS};
use crate::pool::{
    Accepted, JobParams, LogPage, LogParams, NoParams, ParentBlock, PayeeParams, PoolInfo,
    ShareParams, LOG_PAGE, NOT_READY, SHARE_REFUSED,
};
use crate::remote::{digest, Limits};
use crate::share::nonce;
use crate::sign::Identity;
use crate::tell::tell;
use crate::wire::{
    clean, encode, receive, send, Answer, Ask, Part, SignedJob, MOST_ANSWERED, VERSION,
};
use core_types::codec::{
    block_id, pow_context, tx_merkle_root, txid, witness_commitment_root, wtxid, BaseTx, Block,
    BlockHeader, BoundedVec, Transaction, Wire,
};
use core_types::weight::W_MAX;
use core_types::Hash32;
use node::rules::sha3;
use node_rpc::client::call;
use node_rpc::hex::Hex;
use node_rpc::jsonrpc::{result, Params, RpcError, Service};
use serde::Deserialize;
use serde_json::json;
use serde_json::value::RawValue;
use std::collections::btree_map::Entry as Slot;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpStream, ToSocketAddrs};
use std::path::Path;
use std::sync::{mpsc, Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};

/// The file with the checked part of the pool's log.
pub const COPY_NAME: &str = "pool-copy.jsonl";

/// Without a new job for this long, the connection is worth nothing. A pool makes one every few
/// seconds.
const NO_JOB: Duration = Duration::from_secs(60);

/// How long a program on this computer waits for the pool.
pub(crate) const WAIT: Duration = Duration::from_secs(30);

const CONNECT: Duration = Duration::from_secs(10);
const PING: Duration = Duration::from_secs(50);

/// The wait after a failed connection doubles up to the second value.
const RETRY: (Duration, Duration) = (Duration::from_secs(1), Duration::from_secs(15));

/// Time until the log is asked for again if neither its answer comes nor one about a block, which the pool
/// may have to give first. The pool answers every question, but in a flood each one waits for its turn,
/// and a second question costs a second turn. So this is only for an answer that somebody on the way
/// holds back.
const LOG_AGAIN: Duration = Duration::from_secs(20);

/// Questions for transactions that are on their way at the same time. Few, because the pool reads the
/// next one only after it has sent an answer.
const FETCHES: usize = 32;

/// Time until the miner's own node is asked again, if it answered and if not.
const NODE_AGAIN: (Duration, Duration) = (Duration::from_secs(1), Duration::from_secs(60));

/// How long a job waits for that node. It answers in well under a second, also with a full block.
const NODE_WAIT: Duration = Duration::from_secs(2);

/// Bytes of the log that this program keeps. `mine` and `audit` read no longer one either.
const MOST_LOG: usize = 1 << 30;

/// How often in a row the log may contradict a signed job, or itself, before it is the pool's fault and
/// not one of somebody on the way.
const CONTRADICTIONS: usize = 3;

/// After so many more jobs, a share that the pool has counted must be in the log. It is much less, but
/// some jobs can be made while the answer is on its way.
const JOBS_LATER: u32 = 4;

/// After so many more signed jobs, this computer gives out no work until the log has the share. Whoever
/// says falsely that shares count would otherwise have the miner work for others. An honest log is there
/// much earlier, also if the share had to be sent twice.
const JOBS_UNPAID: u32 = 2 * JOBS_LATER;

/// One more for so many jobs whose lines this computer did not have yet, and how many at most. A pool
/// sends 512 KiB a second, which is over 1,000 jobs with 100 payees between two new ones, and may be
/// slower. But a thief who holds the log back gets this time too.
const COPIED_JOBS: u32 = 256;
const MOST_COPIED: u32 = 56;

/// Time for each of these jobs, because a thief can hold jobs back too. An honest pool makes a job every 15
/// seconds, so this ends first. Its log has a share after one job.
const JOB_TIME: Duration = Duration::from_secs(10);

/// Places of jobs in lines that nobody has confirmed. A job is signed soon after it is in the log.
const PLACES: usize = 64;

/// Characters of a text from the pool that nobody has signed.
const MOST_TEXT: usize = 200;

pub struct Proxy {
    /// Host and port.
    pool: String,
    log: Hash32,
    state: Mutex<State>,
    changed: Condvar,
    /// Held while a message is sent, so that none starts inside another one.
    sending: Mutex<()>,
    /// The miner's own node.
    node: OnceLock<SocketAddr>,
}

struct State {
    line: Option<Arc<TcpStream>>,
    known: Option<Known>,
    file: File,
    payees: BTreeSet<Hash32>,
    /// Jobs whose blocks are complete.
    jobs: BTreeMap<u32, (Work, Block)>,
    /// When the connection began, and when the last signed job came.
    connected: Option<Instant>,
    fresh: Option<Instant>,
    building: Option<(SignedJob, Checked)>,
    transactions: HashMap<Hash32, Vec<u8>>,
    fetches: VecDeque<Fetch>,
    /// What came of transactions whose job is not live any more. The next job mostly has them too.
    parts: HashMap<Hash32, Vec<u8>>,
    /// When the miner's own node may be asked for transactions again.
    node_after: Option<Instant>,
    next_id: u64,
    shares: BTreeMap<u64, Pending>,
    /// The pool's answers about its latest job.
    ends: BTreeMap<u64, Option<Option<u32>>>,
    /// The block before a job, while its parts come.
    parents: BTreeMap<u32, Parent>,
    log_asked: Option<Instant>,
    /// Questions about blocks that went out before that one and have no answer yet.
    log_behind: usize,
    contradictions: usize,
    /// Shares that seemed to count, but the pool refused them when they came again.
    lost: usize,
    /// Why the pool itself, and nobody else, is at fault.
    fault: Option<String>,
}

#[derive(Deserialize)]
struct Template {
    block: Hex<Vec<u8>>,
}

/// A transaction on its way.
struct Fetch {
    digest: Hash32,
    job: u32,
    index: u32,
    bytes: Vec<u8>,
}

/// Job, payee and nonce of a share.
type Sent = (u32, Hash32, Hash32);

/// A share. It stays until the log has it, because an answer proves nothing.
struct Pending {
    ask: Sent,
    /// For the program that waits for it.
    result: Option<Result<Accepted, String>>,
    /// The connection has ended since it was sent, so the pool may know it already.
    broke: bool,
    /// Such a share was refused, or one that counts was refused when it came again. The log must first
    /// reach this job, once the pool has said which one is its latest.
    refused: Option<(String, Option<u32>)>,
    /// The pool says that it counts: the number of shares so far, and the newest job at that time.
    counted: Option<(usize, u32)>,
    /// From this job or time on there is no more work if the log still lacks it.
    until: Option<(u32, Instant)>,
}

#[derive(Default)]
struct Parent {
    bytes: Vec<u8>,
    /// The block, and the digest that names its job.
    done: Option<Option<(Vec<u8>, Hash32)>>,
}

/// What is known once the pool has shown the first line.
struct Known {
    network: String,
    identity: Identity,
    copy: Copy,
}

/// The pool's log.
///
/// A job commits to the digest of all lines before it. So the bytes that come are only hashed until this
/// digest is that of a signed job. Then they are the pool's, whoever passed them on, and are read.
struct Copy {
    /// Every line before the job `by`, and what they say.
    text: String,
    ledger: Ledger,
    by: Option<u32>,
    /// What came after that and may be anybody's. The digest after all of it, and those before the last
    /// jobs in it, with their places.
    rest: String,
    head: Hash32,
    places: VecDeque<(Hash32, usize)>,
    /// The places of signed jobs.
    ends: BTreeMap<u32, usize>,
    /// The headers of the latest signed jobs, and the digests that they commit to.
    signed: BTreeMap<u32, (HeaderRest, Hash32)>,
    /// The newest job that is known to be real.
    newest: Option<u32>,
}

impl Copy {
    /// Reads lines that were confirmed before, or only the first one.
    fn new(text: &str) -> Result<Copy, String> {
        let first = text.lines().next().unwrap_or_default();
        let Ok(Entry::Pool {
            genesis_id, rules, ..
        }) = parse(first)
        else {
            return Err("the pool's log has no first line".into());
        };
        if !rules.sound() {
            return Err("the pool's rules are out of range".into());
        }
        let mut ledger = Ledger::new(&genesis_id.0, rules);
        for line in lines(text) {
            ledger.read(line)?;
        }
        Ok(Copy {
            text: text.to_owned(),
            by: None,
            rest: String::new(),
            head: ledger.heads().last().copied().unwrap_or([0; 32]),
            places: VecDeque::new(),
            ends: BTreeMap::new(),
            signed: BTreeMap::new(),
            newest: u32::try_from(ledger.jobs().len())
                .ok()
                .and_then(|n| n.checked_sub(1)),
            ledger,
        })
    }

    fn length(&self) -> usize {
        self.text.len() + self.rest.len()
    }

    /// Takes whole lines from anybody.
    fn add(&mut self, text: &str) -> Result<(), &'static str> {
        for line in text.split_inclusive('\n') {
            let bytes = line.strip_suffix('\n').ok_or("a line has no end")?;
            if bytes.starts_with("{\"job\"") {
                let place = self.rest.len();
                let signed = self.signed.iter().find(|(_, job)| job.1 == self.head);
                if let Some((job, _)) = signed {
                    self.ends.insert(*job, place);
                }
                self.places.push_back((self.head, place));
                if self.places.len() > PLACES {
                    self.places.pop_front();
                }
            }
            self.head = line_head(&self.head, bytes.as_bytes());
            self.rest.push_str(line);
        }
        Ok(())
    }

    /// Takes a job whose signature is right.
    fn sign(&mut self, job: u32, header: HeaderRest, head: Hash32) {
        self.newest = Some(job);
        self.signed.insert(job, (header, head));
        while self.signed.len() > LIVE_JOBS {
            self.signed.pop_first();
        }
        let place = self.places.iter().find(|(before, _)| *before == head);
        self.ends.extend(place.map(|(_, place)| (job, *place)));
    }

    /// Forgets what no signed job confirms.
    fn forget_rest(&mut self) {
        self.rest.clear();
        self.places.clear();
        self.ends.clear();
        self.head = self.ledger.heads().last().copied().unwrap_or([0; 32]);
    }

    /// Reads the lines up to the newest signed job. Returns their number of bytes and the shares in them.
    /// An error is the pool's own, because it has signed these lines.
    fn confirm(&mut self) -> Result<(usize, Vec<Sent>), String> {
        let later = self.ends.last_key_value();
        let later = later.filter(|(job, _)| self.by.is_none_or(|by| **job > by));
        let Some((by, end)) = later.map(|(job, end)| (*job, *end)) else {
            // The lines before the newest job have not come yet.
            return Ok((0, Vec::new()));
        };
        let mut shares = Vec::new();
        for line in lines(&self.rest[..end]) {
            let entry = self.ledger.read(line)?;
            if let Entry::Share(job, miner, tail) = entry {
                let payee = self.ledger.payee(miner).ok_or("there is no such miner")?;
                shares.push((job, *payee, nonce(payee, &tail.0)));
            }
        }
        let jobs = self.ledger.jobs();
        if jobs.len() != by as usize {
            return Err(format!("job {by} has another place"));
        }
        for (number, (header, _)) in self.signed.range(..by) {
            if jobs[*number as usize].header.encode()[32..] != header[..] {
                return Err(format!("job {number} is not the one that the pool signed"));
            }
        }
        self.text.push_str(&self.rest[..end]);
        self.rest.drain(..end);
        self.ends.clear();
        self.places.retain(|(_, place)| *place >= end);
        self.places.iter_mut().for_each(|(_, place)| *place -= end);
        self.by = Some(by);
        Ok((end, shares))
    }

    /// Whether the lines before a signed job are missing.
    fn is_behind(&self) -> bool {
        let last = self.signed.last_key_value();
        last.is_some_and(|(job, _)| self.by.is_none_or(|by| by < *job))
    }

    /// Whether every line before this job is there.
    fn reaches(&self, job: u32) -> bool {
        self.by.is_some_and(|by| by >= job)
    }
}

fn wrong(reason: impl Into<String>) -> io::Error {
    io::Error::other(reason.into())
}

/// Puts the block of a job together, and checks that the header is for these transactions.
fn assemble(
    signed: &SignedJob,
    checked: &Checked,
    transactions: &HashMap<Hash32, Vec<u8>>,
) -> Option<Block> {
    let empty = BoundedVec::new(Vec::new()).ok()?;
    let coinbase = BaseTx::decode(&signed.work.coinbase.0).ok()?;
    let mut txs = vec![Transaction::new(coinbase, empty).ok()?];
    for digest in &signed.transactions {
        txs.push(Transaction::decode(transactions.get(&digest.0)?).ok()?);
    }
    let header = checked.header.clone();
    if !fits(&header, &txs) {
        return None;
    }
    let txs = BoundedVec::new(txs).ok()?;
    Some(Block { header, txs })
}

/// Whether a header is for these transactions, signatures included.
fn fits(header: &BlockHeader, txs: &[Transaction]) -> bool {
    let txids: Vec<_> = txs.iter().map(|tx| txid(&sha3, tx.base())).collect();
    let wtxids: Vec<_> = txs.iter().map(|tx| wtxid(&sha3, tx)).collect();
    tx_merkle_root(&sha3, &txids).is_ok_and(|root| root == header.tx_merkle_root)
        && witness_commitment_root(&sha3, &wtxids)
            .is_ok_and(|root| root == header.witness_commitment_root)
}

impl Proxy {
    /// `pool` is a host and a port, and `log` the pool's name. The directory keeps the copy of the log.
    pub fn open(directory: &Path, pool: String, log: Hash32) -> io::Result<Arc<Proxy>> {
        std::fs::create_dir_all(directory)?;
        let mut file = OpenOptions::new()
            .read(true)
            .append(true)
            .create(true)
            .open(directory.join(COPY_NAME))?;
        file.try_lock()
            .map_err(|_| wrong("another program uses this directory"))?;
        let mut text = String::new();
        file.read_to_string(&mut text)?;
        // The last line may have been cut off by a crash.
        text.truncate(text.rfind('\n').map_or(0, |at| at + 1));
        file.set_len(text.len() as u64)?;
        let known = match text.lines().next() {
            None => None,
            Some(first) => {
                let identity = Identity::read(first, &log);
                let copy = Copy::new(&text).map_err(|e| {
                    let file = directory.join(COPY_NAME);
                    wrong(format!(
                        "{} is damaged ({e}). Delete it, and the pool sends its log again",
                        file.display()
                    ))
                })?;
                Some(Known {
                    // The pool says it again before anybody needs it.
                    network: String::new(),
                    identity: identity
                        .ok_or_else(|| wrong("this directory is for another pool"))?,
                    copy,
                })
            }
        };
        Ok(Arc::new(Proxy {
            pool,
            log,
            state: Mutex::new(State {
                line: None,
                known,
                file,
                payees: BTreeSet::new(),
                jobs: BTreeMap::new(),
                connected: None,
                fresh: None,
                building: None,
                transactions: HashMap::new(),
                fetches: VecDeque::new(),
                parts: HashMap::new(),
                node_after: None,
                next_id: 0,
                shares: BTreeMap::new(),
                ends: BTreeMap::new(),
                parents: BTreeMap::new(),
                log_asked: None,
                log_behind: 0,
                contradictions: 0,
                lost: 0,
                fault: None,
            }),
            changed: Condvar::new(),
            sending: Mutex::new(()),
            node: OnceLock::new(),
        }))
    }

    /// Takes transactions from the miner's own node as well, before it asks the pool for them. A node
    /// that is not there or does not answer does no harm.
    pub fn use_node(&self, node: SocketAddr) {
        let _ = self.node.set(node);
    }

    /// Asks the miner's own node for the transactions that a new job needs. Whatever it answers, only
    /// what has the right digest is used.
    fn ask_node(&self, signed: &SignedJob) {
        let Some(node) = self.node.get() else {
            return;
        };
        let missing: BTreeSet<Hash32> = {
            let state = self.state();
            if state.node_after.is_some_and(|after| Instant::now() < after) {
                return;
            }
            let digests = signed.transactions.iter().map(|digest| digest.0);
            digests
                .filter(|digest| !state.transactions.contains_key(digest))
                .collect()
        };
        if missing.is_empty() {
            return;
        }
        // In a thread of its own, because a node that is stuck must not stop what the pool sends.
        let (sender, answer) = mpsc::channel();
        let node = *node;
        let thread = std::thread::Builder::new().spawn(move || {
            let params = json!({ "locking_digest": Hex([0; 32]) });
            let _ = sender.send(call::<Template>(node, "getblocktemplate", params).ok());
        });
        let template = thread
            .ok()
            .and_then(|_| answer.recv_timeout(NODE_WAIT).ok()?);
        let block = template.and_then(|template| Block::decode(&template.block.0).ok());
        let mut state = self.state();
        let wait = if block.is_some() {
            NODE_AGAIN.0
        } else {
            NODE_AGAIN.1
        };
        state.node_after = Some(Instant::now() + wait);
        let own = block.iter().flat_map(|block| &block.txs.as_slice()[1..]);
        for transaction in own {
            let bytes = transaction.encode();
            let digest = digest(&bytes);
            if missing.contains(&digest) {
                state.transactions.insert(digest, bytes);
            }
        }
    }

    /// Keeps a connection until the program ends. Each problem is shown once.
    pub fn start(self: &Arc<Self>) -> io::Result<()> {
        let proxy = self.clone();
        std::thread::Builder::new().spawn(move || {
            let (mut wait, mut shown) = (RETRY.0, String::new());
            loop {
                let start = Instant::now();
                let Err(e) = proxy.connect();
                let problem = clean(&e.to_string(), MOST_TEXT);
                if problem != shown {
                    tell(format_args!("No connection to the pool: {problem}"));
                    shown = problem;
                }
                // As soon as the pool works, a short break is no reason to wait long.
                if proxy.state().fresh.is_some_and(|fresh| fresh > start) {
                    wait = RETRY.0;
                }
                // All miners lose their connections at once when a pool restarts.
                let mut random = [0; 1];
                let _ = getrandom::fill(&mut random);
                std::thread::sleep(wait.mul_f32(1.0 + f32::from(random[0]) / 256.0));
                wait = RETRY.1.min(wait * 2);
            }
        })?;
        let proxy = self.clone();
        std::thread::Builder::new().spawn(move || proxy.tick())?;
        Ok(())
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Sends questions. If that fails, the connection ends, and the next one asks again.
    fn ask(&self, line: Option<Arc<TcpStream>>, asks: &[Ask]) {
        let Some(line) = line else {
            return;
        };
        let _turn = self.sending.lock().unwrap_or_else(PoisonError::into_inner);
        for ask in asks {
            let sent = encode(ask).and_then(|message| send(&line, &message));
            if sent.is_err() {
                let _ = line.shutdown(Shutdown::Both);
                return;
            }
        }
    }

    /// Asks for more of the log now and then, and ends a connection without jobs.
    fn tick(&self) {
        let mut ping = Instant::now();
        loop {
            std::thread::sleep(Duration::from_millis(500));
            let mut state = self.state();
            let line = state.line.clone();
            let mut asks = Vec::new();
            asks.extend(state.log_question());
            if ping.elapsed() > PING {
                ping = Instant::now();
                asks.push(Ask::Ping { id: state.id() });
            }
            if state.is_idle(Instant::now()) {
                if let Some(line) = &line {
                    let _ = line.shutdown(Shutdown::Both);
                }
            }
            drop(state);
            self.ask(line, &asks);
        }
    }

    /// One connection, until it fails.
    fn connect(&self) -> io::Result<std::convert::Infallible> {
        let mut last = wrong("the pool's host has no address");
        let mut stream = None;
        for address in self.pool.to_socket_addrs()? {
            match TcpStream::connect_timeout(&address, CONNECT) {
                Ok(open) => {
                    stream = Some(open);
                    break;
                }
                Err(e) => last = e,
            }
        }
        let line = Arc::new(stream.ok_or(last)?);
        line.set_nodelay(true)?;
        let log = Hex(self.log);
        let version = VERSION;
        send(&line, &encode(&Ask::Hello { version, log })?)?;
        let done = self.receive_all(&line);
        let _ = line.shutdown(Shutdown::Both);
        let mut state = self.state();
        state.line = None;
        state.building = None;
        state.fetches.clear();
        state.parts.clear();
        for parent in state.parents.values_mut() {
            parent.bytes.clear();
        }
        for share in state.shares.values_mut() {
            share.broke = true;
        }
        // Somebody on the way may have changed it.
        if let Some(known) = &mut state.known {
            known.copy.forget_rest();
        }
        self.changed.notify_all();
        done
    }

    fn receive_all(&self, line: &Arc<TcpStream>) -> io::Result<std::convert::Infallible> {
        let welcome = receive(line, MOST_ANSWERED, WAIT)?;
        let Answer::Welcome {
            network,
            first_line,
        } = welcome
        else {
            return Err(wrong("the pool does not greet"));
        };
        let identity = Identity::read(&first_line, &self.log);
        let identity = identity.ok_or_else(|| wrong("somebody else than the pool answers"))?;
        let asks = {
            let network = clean(&network, 20);
            let mut state = self.state();
            if let Some(fault) = &state.fault {
                return Err(wrong(fault.clone()));
            }
            match &mut state.known {
                Some(known) => known.network = network,
                known => {
                    let copy = Copy::new(&format!("{first_line}\n")).map_err(wrong)?;
                    *known = Some(Known {
                        network,
                        identity,
                        copy,
                    });
                    writeln!(state.file, "{first_line}")?;
                }
            }
            state.line = Some(line.clone());
            state.connected = Some(Instant::now());
            state.log_asked = None;
            self.changed.notify_all();
            state.all_questions()
        };
        self.ask(Some(line.clone()), &asks);
        loop {
            let answer = receive(line, MOST_ANSWERED, 2 * PING)?;
            if let Answer::Job(signed) = &answer {
                self.ask_node(signed);
            }
            let mut state = self.state();
            let asks = state.take(answer)?;
            drop(state);
            self.changed.notify_all();
            self.ask(Some(line.clone()), &asks);
        }
    }

    /// Waits until `ready` finds something.
    fn wait<T>(
        &self,
        mut state: MutexGuard<'_, State>,
        mut ready: impl FnMut(&mut State) -> Option<T>,
    ) -> Option<T> {
        let end = Instant::now() + WAIT;
        loop {
            if let Some(found) = ready(&mut state) {
                return Some(found);
            }
            let left = end.checked_duration_since(Instant::now())?;
            let waited = self.changed.wait_timeout(state, left);
            state = waited.unwrap_or_else(PoisonError::into_inner).0;
        }
    }

    /// The pool as this computer knows it. Whoever asks may copy the log next, and expects every line
    /// from before the question in it. So this waits for a job that the pool makes after the question.
    /// The pool's word for its latest job can be changed on the way, so the log must also have all jobs
    /// that this computer knows, and all shares that were accepted.
    fn info(&self) -> Result<PoolInfo, RpcError> {
        let mut state = self.state();
        let id = state.id();
        state.ends.insert(id, None);
        let known = state.known.as_ref();
        let signed = known.and_then(|known| Some(*known.copy.signed.last_key_value()?.0));
        let before = state.log_length();
        let line = state.line.clone();
        drop(state);
        self.ask(line, &[Ask::Ping { id }]);
        let ready = |state: &mut State| {
            if let Some(fault) = &state.fault {
                return Some(Err(RpcError::new(NOT_READY, fault.clone())));
            }
            if state.contradictions >= CONTRADICTIONS {
                return Some(Err(not_ready(
                    "the log contradicts the jobs that the pool signed, by the pool or by somebody \
                     on the way",
                )));
            }
            if std::mem::take(&mut state.lost) > 0 {
                return Some(Err(not_ready(UNCOUNTED)));
            }
            let last = (*state.ends.get(&id)?)?.max(signed);
            let known = state.known.as_ref()?;
            let after = last.is_none_or(|last| known.copy.by.is_some_and(|by| by > last));
            let open = state.shares.range(..id);
            let all = !open.into_iter().any(|(_, share)| share.counted.is_some());
            (after && all).then(|| Ok(known.info()))
        };
        let info = self.wait(self.state(), ready);
        let mut state = self.state();
        state.ends.remove(&id);
        if let Some(info) = info {
            return info;
        }
        let open = state.shares.range(..id);
        if open.into_iter().any(|(_, share)| share.counted.is_some()) {
            return Err(not_ready(UNCOUNTED));
        }
        if let Some(comes) = state.log_comes(before) {
            return Err(comes);
        }
        Err(not_ready(
            "the pool, or somebody on the way, does not show its log up to a new job",
        ))
    }

    fn work(&self, payee: Hash32) -> Result<Work, RpcError> {
        let mut state = self.state();
        let full = state.payees.len() >= Limits::DEFAULT.payees;
        if full && !state.payees.contains(&payee) {
            return Err(not_ready("a pool takes 16 payees from one connection"));
        }
        if state.payees.insert(payee) {
            let line = state.line.clone();
            drop(state);
            self.ask(line, &[Ask::Payee(Hex(payee))]);
            state = self.state();
        }
        let before = state.log_length();
        let ready = |state: &mut State| {
            if state.is_unpaid(Instant::now()) {
                return None;
            }
            let fresh = state.fresh?.elapsed() < NO_JOB;
            let (work, _) = state.jobs.last_key_value().filter(|_| fresh)?.1;
            Some(work.clone())
        };
        let work = self.wait(state, ready);
        work.ok_or_else(|| {
            let state = self.state();
            if state.is_unpaid(Instant::now()) {
                return state.log_comes(before).unwrap_or(not_ready(UNCOUNTED));
            }
            not_ready("no job comes from the pool, or somebody on the way holds it back")
        })
    }

    fn share(&self, job: u32, payee: Hash32, nonce: Hash32) -> Result<Accepted, RpcError> {
        let mut state = self.state();
        let id = state.id();
        let pending = Pending {
            ask: (job, payee, nonce),
            result: None,
            broke: false,
            refused: None,
            counted: None,
            until: None,
        };
        let ask = pending.question(id);
        state.shares.insert(id, pending);
        let line = state.line.clone();
        drop(state);
        self.ask(line, &[ask]);
        let state = self.state();
        let done = self.wait(state, |state| {
            let share = state.shares.get_mut(&id)?;
            let result = share.result.take()?;
            // One that counts stays until the log has it.
            if share.counted.is_none() {
                state.shares.remove(&id);
            }
            Some(result)
        });
        if done.is_none() {
            self.state().shares.remove(&id);
        }
        match done {
            Some(Ok(accepted)) => Ok(accepted),
            Some(Err(reason)) if reason == Fault::Stale.to_string() => {
                Err(RpcError::new(SHARE_REFUSED, reason))
            }
            Some(Err(reason)) => {
                let reason = format!("the pool, or somebody on the way, refuses a share: {reason}");
                Err(RpcError::new(SHARE_REFUSED, reason))
            }
            None => Err(not_ready(SILENT)),
        }
    }

    fn parent(&self, job: u32) -> Result<Option<ParentBlock>, RpcError> {
        let mut state = self.state();
        if !state.jobs.contains_key(&job) {
            return Ok(None);
        }
        if let Slot::Vacant(slot) = state.parents.entry(job) {
            slot.insert(Parent::default());
            let line = state.line.clone();
            drop(state);
            self.ask(line, &[Ask::Parent { job, from: 0 }]);
            state = self.state();
        }
        // Only the log proves which job the block was.
        let ready = |state: &mut State| {
            let Some(parent) = state.parents.get(&job) else {
                return Some(None);
            };
            let Some((block, context)) = parent.done.as_ref()? else {
                return Some(None);
            };
            let copy = &state.known.as_ref()?.copy;
            copy.reaches(job).then(|| {
                Some(ParentBlock {
                    block: Hex(block.clone()),
                    job: copy.ledger.job_of(context),
                })
            })
        };
        let parent = self.wait(state, ready);
        parent.ok_or_else(|| not_ready(SILENT))
    }

    fn page(&self, from: u64) -> Result<LogPage, RpcError> {
        let state = self.state();
        let copy = state.known.as_ref().map(|known| &known.copy);
        let text = copy.map_or("", |copy| copy.text.as_str());
        let rest = usize::try_from(from).ok().and_then(|from| text.get(from..));
        let rest = rest.unwrap_or_default();
        let mut end = rest.len().min(LOG_PAGE as usize);
        // The log is ASCII, but nothing here depends on it.
        while !rest.is_char_boundary(end) {
            end -= 1;
        }
        let page = &rest[..end];
        let page = &page[..page.rfind('\n').map_or(0, |at| at + 1)];
        Ok(LogPage {
            text: page.to_owned(),
            next: from + page.len() as u64,
        })
    }
}

const SILENT: &str = "no answer comes from the pool, or somebody on the way holds it back";

const UNCOUNTED: &str =
    "an accepted share is not in the pool's log, by the pool or by somebody on the way";

fn not_ready(reason: &'static str) -> RpcError {
    RpcError::new(NOT_READY, reason)
}

/// How many more jobs there are for a share that is not in the log. It counts since the job `newest`, when
/// the lines of `there` jobs had come.
fn allowed(newest: u32, there: usize) -> u32 {
    let missing = newest.saturating_sub(u32::try_from(there).unwrap_or(u32::MAX));
    JOBS_UNPAID + (missing / COPIED_JOBS).min(MOST_COPIED)
}

impl Pending {
    fn question(&self, id: u64) -> Ask {
        let (job, payee, nonce) = self.ask;
        Ask::Share {
            id,
            job,
            payee: Hex(payee),
            nonce: Hex(nonce),
        }
    }
}

impl Known {
    fn info(&self) -> PoolInfo {
        let ledger = &self.copy.ledger;
        PoolInfo {
            network: self.network.clone(),
            genesis_id: Hex(*ledger.genesis_id()),
            rules: ledger.rules,
            miners: ledger.miners().len(),
            shares: ledger.book().shares(),
            blocks_found: ledger.book().found().len(),
            log_length: self.copy.text.len() as u64,
        }
    }
}

impl State {
    fn id(&mut self) -> u64 {
        self.next_id += 1;
        self.next_id
    }

    /// Whether somebody waits for a job and none has come for a long time.
    fn is_idle(&self, now: Instant) -> bool {
        let last = self.fresh.max(self.connected);
        !self.payees.is_empty() && last.is_some_and(|at| now.duration_since(at) > NO_JOB)
    }

    /// Whether an accepted share is missing in the log for so long that the work may be for others.
    /// If the pool refused it later, `getpoolinfo` has to say so once before the work goes on.
    fn is_unpaid(&self, now: Instant) -> bool {
        let newest = self.newest();
        let mut open = self.shares.values().filter(|s| s.counted.is_some());
        let over = |(job, end)| newest >= job || now >= end;
        self.lost > 0 || open.any(|share| share.until.is_some_and(over))
    }

    fn log_length(&self) -> usize {
        self.known.as_ref().map_or(0, |known| known.copy.length())
    }

    /// Says that the log is still on its way, if it is longer than `before`.
    fn log_comes(&self, before: usize) -> Option<RpcError> {
        let copy = &self.known.as_ref()?.copy;
        (copy.is_behind() && copy.length() > before).then(|| {
            let reason = format!(
                "the pool's log is still on its way, {} MB so far. Try again in a minute",
                copy.length() / 1_000_000
            );
            RpcError::new(NOT_READY, reason)
        })
    }

    /// What a new connection has to ask again. The pool counts a share only once.
    fn all_questions(&mut self) -> Vec<Ask> {
        let mut asks: Vec<Ask> = self.payees.iter().map(|p| Ask::Payee(Hex(*p))).collect();
        let open = self
            .shares
            .iter()
            .filter(|(_, share)| share.result.is_none() && share.counted.is_none());
        asks.extend(open.map(|(id, share)| share.question(*id)));
        let refused = self.shares.iter().filter(|(_, share)| {
            share.counted.is_some() && share.refused.as_ref().is_some_and(|(_, job)| job.is_none())
        });
        asks.extend(refused.map(|(id, _)| Ask::Ping { id: *id }));
        let open = self.ends.iter().filter(|(_, end)| end.is_none());
        asks.extend(open.map(|(id, _)| Ask::Ping { id: *id }));
        self.parents.retain(|_, parent| parent.done.is_some());
        asks.extend(self.log_question());
        asks
    }

    /// The pool answers in the order of the questions, and those about blocks wait for turns as well.
    fn log_comes_later(&mut self) {
        if let Some(asked) = self.log_asked.as_mut().filter(|_| self.log_behind > 0) {
            *asked = Instant::now();
            self.log_behind -= 1;
        }
    }

    fn log_question(&mut self) -> Option<Ask> {
        let copy = &self.known.as_ref()?.copy;
        let waits = self.log_asked.is_some_and(|at| at.elapsed() < LOG_AGAIN);
        if waits || self.line.is_none() || !copy.is_behind() {
            return None;
        }
        self.log_asked = Some(Instant::now());
        let parents = self.parents.values().filter(|parent| parent.done.is_none());
        self.log_behind = self.fetches.len() + parents.count();
        let from = copy.length() as u64;
        Some(Ask::Log { from })
    }

    /// Takes what the pool sent, and returns what to ask next. After an error the connection ends.
    fn take(&mut self, answer: Answer) -> io::Result<Vec<Ask>> {
        match answer {
            Answer::Welcome { .. } => Err(wrong("the pool greets twice")),
            Answer::Pong { id, latest } => {
                if let Some(end) = self.ends.get_mut(&id) {
                    *end = Some(latest);
                }
                let newest = self.newest().max(latest.unwrap_or(0));
                let refused = self.shares.get_mut(&id);
                if let Some((_, job)) = refused.and_then(|share| share.refused.as_mut()) {
                    // Nobody has signed this number. Each honest answer is late enough, so the smallest
                    // counts, and a false one that the log never reaches holds nothing up for ever.
                    let next = newest.saturating_add(1);
                    *job = Some(job.map_or(next, |job| job.min(next)));
                }
                Ok(self.settle(&[]))
            }
            Answer::Job(signed) => self.take_job(signed),
            Answer::Transaction {
                job,
                index,
                from,
                part,
            } => {
                self.log_comes_later();
                self.take_transaction((job, index, from), part)
            }
            Answer::Share { id, result } => Ok(self.take_result(id, result)),
            Answer::Parent { job, from, part } => {
                self.log_comes_later();
                self.take_parent(job, from, part)
            }
            Answer::Log { from, text } => self.take_log(from, &text),
        }
    }

    /// The newest job that this computer knows.
    fn newest(&self) -> u32 {
        let copy = self.known.as_ref().map(|known| &known.copy);
        copy.and_then(|copy| copy.newest).unwrap_or(0)
    }

    fn take_result(&mut self, id: u64, result: Result<Accepted, String>) -> Vec<Ask> {
        let newest = self.newest();
        let known = self.known.as_ref();
        let there = known.map_or(0, |known| known.copy.ledger.jobs().len());
        let Some(share) = self.shares.get_mut(&id) else {
            return Vec::new();
        };
        match result {
            Ok(mut accepted) => {
                accepted.block = accepted.block.map(|status| clean(&status, 20));
                let first = share.counted.is_none();
                share.refused = None;
                // After a repeated question, only more jobs lead to the next one.
                let shares = if first { accepted.shares } else { usize::MAX };
                share.counted = Some((shares, newest));
                if first {
                    let jobs = allowed(newest, there);
                    let end = Instant::now() + JOB_TIME * jobs;
                    share.until = Some((newest.saturating_add(jobs), end));
                    share.result = Some(Ok(accepted));
                }
                // The log may have it already, from this computer or another one.
                return self.settle(&[]);
            }
            // The program was told that it counts. If the jobs come late, the pool forgets old shares before
            // the lines about them are here.
            Err(reason) if share.counted.is_some() => {
                // `until` stays, or refusals would give a thief more time.
                share.refused.get_or_insert((reason, None));
                return vec![Ask::Ping { id }];
            }
            Err(reason) => {
                let reason = clean(&reason, MOST_TEXT);
                if share.broke {
                    // It may have counted before, and be too old for the pool now.
                    share.refused = Some((reason, None));
                    return vec![Ask::Ping { id }];
                }
                share.result = Some(Err(reason));
            }
        }
        Vec::new()
    }

    /// Compares the shares of this computer with the log, which has `new` ones. Returns the questions for
    /// those that it lacks.
    fn settle(&mut self, new: &[Sent]) -> Vec<Ask> {
        let Some(known) = &self.known else {
            return Vec::new();
        };
        let (copy, shares) = (&known.copy, known.copy.ledger.book().shares());
        let new: BTreeSet<_> = new.iter().collect();
        let mut asks = Vec::new();
        self.shares.retain(|id, share| {
            let (job, _, nonce) = share.ask;
            if new.contains(&share.ask) || copy.ledger.has_share(job, &nonce) {
                let waits = share.counted.is_none() || share.result.is_some();
                share.counted = None;
                let block = None;
                let accepted = Accepted { shares, block };
                share.result.get_or_insert(Ok(accepted));
                return waits;
            }
            if let Some((reason, job)) = &share.refused {
                let shown = job.is_some_and(|job| copy.reaches(job));
                if let Some((_, asked)) = &mut share.counted {
                    if shown {
                        self.lost += 1;
                        share.counted = None;
                        share.refused = None;
                        // The program may not have taken its answer yet, and removes the share when it does.
                        return share.result.is_some();
                    }
                    if copy.reaches(asked.saturating_add(JOBS_LATER)) {
                        *asked = copy.by.unwrap_or(0);
                        asks.push(Ask::Ping { id: *id });
                    }
                    return true;
                }
                if shown && share.result.is_none() {
                    share.result = Some(Err(reason.clone()));
                }
            }
            if let Some((number, job)) = &mut share.counted {
                if shares >= *number || copy.reaches(job.saturating_add(JOBS_LATER)) {
                    // Not again before the next answer or some more jobs.
                    *number = usize::MAX;
                    *job = copy.by.unwrap_or(0);
                    asks.push(share.question(*id));
                }
            }
            true
        });
        asks
    }

    fn take_parent(&mut self, job: u32, from: u32, part: Option<Part>) -> io::Result<Vec<Ask>> {
        let (parent, of) = (self.parents.get_mut(&job), self.jobs.get(&job));
        let Some((parent, (_, of))) = parent.zip(of).filter(|(p, _)| p.done.is_none()) else {
            return Ok(Vec::new());
        };
        let Some(part) = part else {
            parent.done = Some(None);
            return Ok(Vec::new());
        };
        if !add_part(&mut parent.bytes, from, &part)? {
            let from = parent.bytes.len() as u32;
            return Ok(vec![Ask::Parent { job, from }]);
        }
        let bytes = std::mem::take(&mut parent.bytes);
        let block = Block::decode(&bytes).ok().filter(|block| {
            block_id(&sha3, &block.header) == of.header.prev_hash
                && fits(&block.header, block.txs.as_slice())
        });
        let block = block.ok_or_else(|| wrong("somebody has changed the block before a job"))?;
        parent.done = Some(Some((bytes, pow_context(&sha3, &block.header))));
        Ok(Vec::new())
    }

    fn take_job(&mut self, signed: SignedJob) -> io::Result<Vec<Ask>> {
        let known = self.known.as_mut();
        let known = known.ok_or_else(|| wrong("a job before the name"))?;
        let (job, header) = (signed.work.job, signed.work.header.0);
        if !known.identity.signed(job, &header, &signed.signature.0) {
            return Err(wrong("somebody has changed a job"));
        }
        let copy = &mut known.copy;
        let same = copy.signed.get(&job);
        if same.is_some_and(|(before, _)| *before != header) {
            return Err(self.blame(&format!("it signed two jobs with the number {job}")));
        }
        // After a new connection, the pool sends its latest job again. An older one can only come from
        // somebody on the way.
        if copy.newest.is_some_and(|newest| job < newest) {
            return Ok(Vec::new());
        }
        let checked = signed.work.check().map_err(wrong)?;
        let count = signed.transactions.len() as u64 + 1;
        if checked.mark.log != known.identity.log || signed.work.transactions != count {
            return Err(wrong("the pool signed a job that makes no sense"));
        }
        if copy.newest != Some(job) || self.fresh.is_none() {
            self.fresh = Some(Instant::now());
        }
        copy.sign(job, header, checked.mark.head);
        let mut asks = Vec::new();
        if !self.jobs.contains_key(&job) {
            self.building = Some((signed, checked));
            asks = self.build()?;
        }
        asks.extend(self.confirm()?);
        asks.extend(self.log_question());
        Ok(asks)
    }

    /// Asks for transactions that are missing, or finishes the block.
    fn build(&mut self) -> io::Result<Vec<Ask>> {
        let Some((signed, checked)) = &self.building else {
            return Ok(Vec::new());
        };
        let mut asks = Vec::new();
        let mut complete = true;
        for (index, digest) in signed.transactions.iter().enumerate() {
            if self.transactions.contains_key(&digest.0) {
                continue;
            }
            complete = false;
            let comes = self.fetches.iter().any(|fetch| fetch.digest == digest.0);
            if comes || self.fetches.len() >= FETCHES {
                continue;
            }
            let (job, index) = (signed.work.job, index as u32);
            let bytes = self.parts.remove(&digest.0).unwrap_or_default();
            let from = bytes.len() as u32;
            asks.push(Ask::Transaction { job, index, from });
            self.fetches.push_back(Fetch {
                digest: digest.0,
                job,
                index,
                bytes,
            });
        }
        if !complete {
            return Ok(asks);
        }
        let block = assemble(signed, checked, &self.transactions);
        let block = block.ok_or_else(|| {
            self.transactions.clear();
            wrong("somebody has changed the transactions of a job")
        })?;
        let used: BTreeSet<_> = signed.transactions.iter().map(|d| d.0).collect();
        self.transactions.retain(|digest, _| used.contains(digest));
        let parent = block.header.prev_hash;
        self.jobs
            .retain(|_, (_, other)| other.header.prev_hash == parent);
        self.jobs
            .insert(signed.work.job, (signed.work.clone(), block));
        while self.jobs.len() > LIVE_JOBS {
            self.jobs.pop_first();
        }
        let jobs = &self.jobs;
        self.parents.retain(|job, _| jobs.contains_key(job));
        self.building = None;
        self.parts.clear();
        Ok(Vec::new())
    }

    fn take_transaction(
        &mut self,
        (job, index, from): (u32, u32, u32),
        part: Option<Part>,
    ) -> io::Result<Vec<Ask>> {
        // The answers come in the order of the questions.
        let Some(mut fetch) = self.fetches.pop_front() else {
            return Err(wrong("a transaction that nobody asked for"));
        };
        if (fetch.job, fetch.index) != (job, index) {
            return Err(wrong("another transaction than the one asked for"));
        }
        let Some(part) = part else {
            // The job is old. A newer one is here or comes soon, and goes on from here.
            let held: usize = self.parts.values().map(Vec::len).sum();
            if held + fetch.bytes.len() <= 2 * W_MAX as usize && !fetch.bytes.is_empty() {
                self.parts.insert(fetch.digest, fetch.bytes);
            }
            let current = self.building.as_ref();
            if current.is_some_and(|(signed, _)| signed.work.job == job) {
                self.building = None;
            }
            return self.build();
        };
        if !add_part(&mut fetch.bytes, from, &part)? {
            let from = fetch.bytes.len() as u32;
            self.fetches.push_back(fetch);
            return Ok(vec![Ask::Transaction { job, index, from }]);
        }
        if digest(&fetch.bytes) != fetch.digest {
            return Err(wrong("somebody has changed a transaction"));
        }
        let held: usize = self.transactions.values().map(Vec::len).sum();
        if held + fetch.bytes.len() > 2 * W_MAX as usize {
            self.transactions.clear();
        }
        self.transactions.insert(fetch.digest, fetch.bytes);
        self.build()
    }

    fn take_log(&mut self, from: u64, text: &str) -> io::Result<Vec<Ask>> {
        let known = self.known.as_mut();
        let copy = &mut known.ok_or_else(|| wrong("a log before the name"))?.copy;
        self.log_asked = None;
        if from != copy.length() as u64 {
            return Ok(Vec::new());
        }
        if text.is_empty() {
            // The log ends here, so the lines before a signed job must have been there.
            if copy.is_behind() {
                copy.forget_rest();
                self.contradictions += 1;
            }
            return Ok(Vec::new());
        }
        if copy.length() + text.len() > MOST_LOG {
            return Err(wrong("the pool's log is too long"));
        }
        copy.add(text).map_err(wrong)?;
        let mut asks = self.confirm()?;
        asks.extend(self.log_question());
        Ok(asks)
    }

    /// Keeps what the pool has done wrong according to its own signatures.
    fn blame(&mut self, reason: &str) -> io::Error {
        let fault = format!("the pool signed a log that breaks its own rules: {reason}");
        let fault = clean(&fault, MOST_TEXT);
        self.fault = Some(fault.clone());
        wrong(fault)
    }

    /// Reads what a signed job confirms. Returns questions about shares that should be there.
    fn confirm(&mut self) -> io::Result<Vec<Ask>> {
        let Some(known) = &mut self.known else {
            return Ok(Vec::new());
        };
        let before = known.copy.by;
        let (bytes, shares) = match known.copy.confirm() {
            Ok(confirmed) => confirmed,
            Err(e) => return Err(self.blame(&e)),
        };
        if known.copy.by == before {
            return Ok(Vec::new());
        }
        let text = &known.copy.text;
        self.file
            .write_all(&text.as_bytes()[text.len() - bytes..])?;
        self.contradictions = 0;
        Ok(self.settle(&shares))
    }
}

/// Adds a part that must follow the ones before. Returns whether all are there.
fn add_part(bytes: &mut Vec<u8>, from: u32, part: &Part) -> io::Result<bool> {
    let end = bytes.len() + part.bytes.0.len();
    let fits = from as usize == bytes.len() && end <= part.of as usize;
    if !fits || u64::from(part.of) > W_MAX || part.bytes.0.is_empty() {
        return Err(wrong("a part does not fit"));
    }
    bytes.extend(&part.bytes.0);
    Ok(end == part.of as usize)
}

impl Service for Proxy {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        match method {
            "getpoolinfo" => {
                let NoParams {} = params.read()?;
                result(&self.info()?)
            }
            // So that a program knows who else can be at fault. A pool does not know this question.
            "isremote" => {
                let NoParams {} = params.read()?;
                result(&true)
            }
            "getwork" => {
                let params: PayeeParams = params.read()?;
                result(&self.work(params.locking_digest.0)?)
            }
            "submitshare" => {
                let share: ShareParams = params.read()?;
                result(&self.share(share.job, share.locking_digest.0, share.nonce.0)?)
            }
            "getworkblock" => {
                let params: JobParams = params.read()?;
                let state = self.state();
                let block = state.jobs.get(&params.job);
                result(&block.map(|(_, block)| Hex(block.encode())))
            }
            "getparentblock" => {
                let params: JobParams = params.read()?;
                result(&self.parent(params.job)?)
            }
            "getlog" => {
                let params: LogParams = params.read()?;
                result(&self.page(params.from)?)
            }
            _ => Err(RpcError::new(
                RpcError::UNKNOWN_METHOD,
                "there is no such method for a pool on another computer",
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::book::Rules;

    #[test]
    fn a_connection_without_jobs_ends() {
        let dir = std::env::temp_dir().join(format!("pqr-idle-{}", std::process::id()));
        let proxy = Proxy::open(&dir, "127.0.0.1:1".into(), [0; 32]).unwrap();
        let mut state = proxy.state();
        let start = Instant::now();
        let later = |seconds| start + Duration::from_secs(seconds);
        state.connected = Some(start);
        // Nobody waits for a job.
        assert!(!state.is_idle(later(61)));
        state.payees.insert([1; 32]);
        assert!(!state.is_idle(later(60)));
        assert!(state.is_idle(later(61)));
        state.fresh = Some(later(30));
        assert!(!state.is_idle(later(90)));
        assert!(state.is_idle(later(91)));
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// The pool answers in order. While parts of a block come, the log is not late.
    #[test]
    fn the_log_waits_behind_a_block() {
        let dir = std::env::temp_dir().join(format!("pqr-behind-{}", std::process::id()));
        let proxy = Proxy::open(&dir, "127.0.0.1:1".into(), [0; 32]).unwrap();
        let mut state = proxy.state();
        let before = Instant::now();
        state.log_asked = Some(before);
        state.log_behind = 1;
        let (job, index, from) = (3, 0, 0);
        state.fetches.push_back(Fetch {
            digest: [1; 32],
            job,
            index,
            bytes: Vec::new(),
        });
        // An answer to a question from after it says nothing.
        state
            .take(Answer::Pong {
                id: 1,
                latest: None,
            })
            .unwrap();
        assert_eq!(state.log_asked, Some(before));
        let answer = Answer::Transaction {
            job,
            index,
            from,
            part: None,
        };
        state.take(answer).unwrap();
        let after = state.log_asked;
        assert!(after.unwrap() > before);
        // That was the last one before it. Somebody on the way may hold its answer back.
        let part = None;
        state.take(Answer::Parent { job, from, part }).unwrap();
        assert_eq!(state.log_asked, after);
        drop(state);
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// The pool can refuse a repeated share before the program has taken the first answer.
    #[test]
    fn an_answer_is_not_lost() {
        let dir = std::env::temp_dir().join(format!("pqr-answer-{}", std::process::id()));
        let proxy = Proxy::open(&dir, "127.0.0.1:1".into(), [0; 32]).unwrap();
        let mut state = proxy.state();
        let share = Pending {
            ask: (0, [1; 32], [2; 32]),
            result: None,
            broke: false,
            refused: None,
            counted: None,
            until: None,
        };
        state.shares.insert(7, share);
        let accepted = |shares| Accepted {
            shares,
            block: None,
        };
        let start = Instant::now();
        state.take_result(7, Ok(accepted(3)));
        assert_eq!(state.shares[&7].counted, Some((3, 0)));
        assert_eq!(state.shares[&7].until.unwrap().0, 8);
        // The time ends too, if no job comes.
        assert!(!state.is_unpaid(start + Duration::from_secs(79)));
        assert!(state.is_unpaid(start + Duration::from_secs(90)));
        // The next question comes after some more jobs, whatever this answer says.
        state.take_result(7, Ok(accepted(0)));
        assert_eq!(state.shares[&7].counted, Some((usize::MAX, 0)));
        let late = || Err("too late".to_owned());
        let limit = state.shares[&7].until;
        let latest = |job| Answer::Pong {
            id: 7,
            latest: Some(job),
        };
        // The pool forgets shares of old jobs. So its log has to show first whether it lacks this one.
        let asks = state.take_result(7, late());
        assert!(matches!(asks[..], [Ask::Ping { id: 7 }]));
        // Again after a new connection, on which no answer to the old question comes.
        assert!(matches!(state.all_questions()[..], [Ask::Ping { id: 7 }]));
        let line = json!({ "pool": {
            "genesis_id": Hex([0; 32]), "rules": Rules::DEFAULT, "random": Hex([0; 16]),
            "key": Hex([3; 32]),
        } });
        let line = line.to_string();
        let first: Entry = parse(&line).unwrap();
        let line = serde_json::to_string(&first).unwrap();
        let log = line_head(&[0; 32], line.as_bytes());
        state.known = Some(Known {
            network: String::new(),
            identity: Identity::read(&line, &log).unwrap(),
            copy: Copy::new(&format!("{line}\n")).unwrap(),
        });
        // Somebody on the way names a job that the log never reaches. The pool is asked again after some
        // more jobs, and later numbers change nothing.
        state.take(latest(u32::MAX)).unwrap();
        let reach = |state: &mut State, job| {
            state.known.as_mut().unwrap().copy.by = Some(job);
            state.settle(&[])
        };
        assert!(reach(&mut state, 3).is_empty());
        assert!(matches!(reach(&mut state, 4)[..], [Ask::Ping { id: 7 }]));
        assert!(reach(&mut state, 7).is_empty());
        state.take(latest(20)).unwrap();
        assert!(matches!(reach(&mut state, 8)[..], [Ask::Ping { id: 7 }]));
        state.take(latest(30)).unwrap();
        state.take_result(7, late());
        assert_eq!(
            state.shares[&7].refused,
            Some(("too late".into(), Some(21)))
        );
        assert_eq!(state.shares[&7].until, limit);
        reach(&mut state, 19);
        assert!(reach(&mut state, 20).is_empty());
        assert_eq!(state.lost, 0);
        assert!(!state.is_unpaid(start));
        assert!(state.is_unpaid(start + Duration::from_secs(90)));
        reach(&mut state, 21);
        assert_eq!(state.lost, 1);
        assert!(state.is_unpaid(start));
        // After it was said once, this share stops nobody.
        state.lost = 0;
        assert!(!state.is_unpaid(start + Duration::from_secs(90)));
        let kept = &state.shares[&7];
        assert!(kept.counted.is_none());
        assert_eq!(kept.result.as_ref().unwrap().as_ref().unwrap().shares, 3);
        // One that the late lines do have is not lost.
        state.take_result(7, Ok(accepted(3)));
        state.take_result(7, late());
        state.take(latest(30)).unwrap();
        assert!(state.shares[&7].refused.is_some());
        state.known.as_mut().unwrap().copy.by = Some(31);
        state.settle(&[(0, [1; 32], [2; 32])]);
        assert!(state.shares[&7].counted.is_none());
        assert_eq!(state.lost, 0);
        drop(state);
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// The first copy of a long log takes time, and an honest miner works meanwhile, but not for hours: it
    /// could also be a thief who holds the log back.
    #[test]
    fn a_long_log_has_more_time() {
        assert_eq!(allowed(0, 0), 8);
        assert_eq!(allowed(100, 101), 8);
        assert_eq!(allowed(255, 0), 8);
        assert_eq!(allowed(1_303, 0), 13);
        assert_eq!(allowed(1_303, 1_303), 8);
        // A pool that is three days old, and one that is three months old.
        assert_eq!(allowed(17_280, 0), 64);
        assert_eq!(allowed(518_400, 0), 64);
        assert_eq!(allowed(518_400, 518_144), 9);
    }

    /// A pool may sign what it likes, also lines that it does not write. A copy with such a line would not
    /// open again after a restart, so the program says at once that the pool is at fault.
    #[test]
    fn lines_that_no_pool_writes() {
        let first = |space: &str, end: &str| {
            let rules = serde_json::to_string(&Rules::DEFAULT).unwrap();
            let id = "00".repeat(32);
            let random = "00".repeat(16);
            format!(
                r#"{{"pool":{{"genesis_id":"{id}","rules":{rules},{space}"random":"{random}"}}}}{end}"#
            )
        };
        let own = first("", "\n");
        assert_eq!(
            Copy::new(&own).map(|copy| copy.length()).ok(),
            Some(own.len())
        );
        for text in [first(" ", "\n"), first("", "\r\n")] {
            let fault = Copy::new(&text).err();
            assert_eq!(
                fault.as_deref(),
                Some("the pool does not write a line like this")
            );
        }
        for (space, end, is_right) in [("", "\n", true), (" ", "\n", false), ("", "\r\n", false)] {
            let mut copy = Copy::new(&own).unwrap();
            let miner = format!(r#"{{"miner":{space}"{}"}}"#, "07".repeat(32));
            copy.add(&format!("{miner}{end}{{\"job\"\n")).unwrap();
            let own_head = line_head(&[0; 32], own.trim_end().as_bytes());
            let line = format!("{miner}{}", end.trim_end_matches('\n'));
            copy.sign(
                0,
                [0; std::mem::size_of::<HeaderRest>()],
                line_head(&own_head, line.as_bytes()),
            );
            let read = copy.confirm().map(|(bytes, _)| bytes);
            assert_eq!(
                read.ok(),
                is_right.then_some(miner.len() + 1),
                "{space:?} {end:?}"
            );
        }
    }

    /// Lines that look like jobs cost no memory of their own, however many come.
    #[test]
    fn made_up_jobs_take_no_memory() {
        let mut copy = Copy {
            text: String::new(),
            ledger: Ledger::new(&[0; 32], Rules::DEFAULT),
            by: None,
            rest: String::new(),
            head: [0; 32],
            places: VecDeque::new(),
            ends: BTreeMap::new(),
            signed: BTreeMap::new(),
            newest: None,
        };
        copy.add(&"{\"job\"\n".repeat(10_000)).unwrap();
        assert_eq!(copy.places.len(), 64);
        // The latest ones are kept, because a signature comes soon after its job.
        let (head, place) = copy.places[0];
        copy.sign(7, [0; 112], head);
        assert_eq!(copy.ends.get(&7), Some(&place));
        assert_eq!(place, 7 * (10_000 - 64));
    }
}
