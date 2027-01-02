//! The pool's side of the connections from other computers. Whoever connects can do no more than what
//! [`Ask`] says, and has a share of the pool's time and line that ends.
//!
//! Every limit here is in `docs/mining-pool-remote.md` §4.

use crate::ledger::{Fault, LIVE_JOBS};
use crate::pool::{Pool, PoolError};
use crate::sign::PoolKey;
use crate::tell::tell;
use crate::wire::{
    encode, receive, send, Answer, Ask, Part, SignedJob, MOST_ANSWERED, MOST_ASKED, PART, VERSION,
};
use crate::worked::{clock, Worked};
use core_types::codec::Wire;
use core_types::Hash32;
use node::p2p::budget::{Bucket, Ledger, Payer};
use node::p2p::peers::{most_served, Newcomer, PeerId};
use node::rules::sha3;
use node_rpc::hex::Hex;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::net::{IpAddr, Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// How much the pool does for other computers.
#[derive(Debug, Clone, Copy)]
pub struct Limits {
    /// Connections at the same time, and those from one address.
    pub places: usize,
    pub per_address: usize,
    /// Places that counted shares keep for one site when all are taken.
    pub kept_per_site: usize,
    /// Time for the first message.
    pub hello: Duration,
    /// Time without any message.
    pub idle: Duration,
    /// How long a counted share keeps a place.
    pub earned: Duration,
    /// How often the pool writes down who has worked lately.
    pub written: Duration,
    /// Payees of one connection.
    pub payees: usize,
    /// Refused shares of one connection that no honest miner sends.
    pub wrong: usize,
    /// Answers in units of 1,024 bytes, or part of it: for one connection at once and in 10 s, and
    /// transactions, blocks and the log for all together who have no counted share.
    pub burst: u64,
    pub per_10_s: u64,
    pub strangers_burst: u64,
    pub strangers_per_10_s: u64,
}

impl Limits {
    pub const DEFAULT: Limits = Limits {
        // Many systems allow a program 1,024 open files, and the pool needs some for its node and log.
        places: 500,
        per_address: 16,
        // Otherwise one customer with a little work could hold all places for good.
        kept_per_site: 64,
        hello: Duration::from_secs(10),
        idle: Duration::from_secs(150),
        earned: Duration::from_secs(3_600),
        written: Duration::from_secs(60),
        payees: 16,
        wrong: 20,
        burst: 10_240,
        per_10_s: 5_120,
        strangers_burst: 65_536,
        strangers_per_10_s: 40_960,
    };
}

/// How often the pool looks for a new job to sign.
const LOOK: Duration = Duration::from_millis(100);

/// What a share costs of a connection's budget, besides the answer.
const SHARE_COST: u64 = 15;

/// Addresses whose counted shares the pool remembers.
const MOST_WORKED: usize = 10_000;

/// Stack of a connection's threads.
const STACK: usize = 256 * 1_024;

struct Place {
    stream: Arc<TcpStream>,
    from: Payer,
    newcomer: Newcomer,
    /// When the last share counted.
    earned: Option<Duration>,
    /// The same for an earlier connection from its address. Only one place at a time has it.
    inherited: Option<Duration>,
}

impl Place {
    /// Whether its miner has worked lately.
    fn has_worked(&self, limits: &Limits, now: Duration) -> bool {
        let last = self.earned.max(self.inherited);
        last.is_some_and(|at| now.saturating_sub(at) <= limits.earned)
    }
}

/// An address from which a share counted.
struct Worker {
    /// When the last one did.
    at: Duration,
    /// What its connections can have that only inherit its work. It is for all of them together, because
    /// otherwise each new connection would begin with a full budget again.
    budget: Bucket,
}

impl Worker {
    fn new(limits: &Limits, at: Duration) -> Worker {
        Worker {
            at,
            budget: Bucket::new(limits.burst, limits.per_10_s, at),
        }
    }
}

/// How a question for transactions, blocks or the log goes on.
#[derive(Debug, PartialEq)]
enum Turn {
    Now,
    /// The budget of the address is used up for so long.
    Wait(Duration),
    /// With those who have no counted share.
    Stranger,
}

#[derive(Default)]
struct Places {
    next: u64,
    open: BTreeMap<u64, Place>,
    worked: BTreeMap<Payer, Worker>,
    /// Who came lately. The budgets in it are for nodes and stay unused.
    came: Ledger,
}

impl Places {
    /// The places that nobody else can take: of each site, those that have been there longest.
    fn kept(&self, limits: &Limits, now: Duration) -> BTreeSet<u64> {
        let mut sites: BTreeMap<Payer, usize> = BTreeMap::new();
        let worked = self.open.iter();
        let worked = worked.filter(|(_, place)| place.has_worked(limits, now));
        let kept = worked.filter(|(_, place)| {
            let count = sites.entry(site(place.from)).or_default();
            *count += 1;
            *count <= limits.kept_per_site
        });
        kept.map(|(id, _)| *id).collect()
    }

    fn admit(
        &mut self,
        limits: &Limits,
        stream: &Arc<TcpStream>,
        ip: IpAddr,
        now: Duration,
    ) -> Option<u64> {
        let from = Payer::of(ip);
        let same = || self.open.values().filter(|place| place.from == from);
        // After a broken connection, a miner is not as anybody else who comes.
        let worked = self.worked.get(&from).map(|worker| worker.at);
        let worked = worked.filter(|at| now.saturating_sub(*at) <= limits.earned);
        let inherited = worked.filter(|_| !same().any(|place| place.has_worked(limits, now)));
        // If its address has no place left, one of the same address goes. Many people can share one.
        let full = same().count() >= limits.per_address;
        let id = self.next;
        self.next += 1;
        let newcomer = Newcomer {
            id: PeerId(id),
            crowding: self.came.crowding(ip, now),
            arrived: now,
        };
        if full || self.open.len() >= limits.places {
            let kept = self.kept(limits, now);
            let others = self.open.iter().filter(|(id, place)| {
                if full {
                    place.from == from && !place.has_worked(limits, now)
                } else {
                    !kept.contains(id)
                }
            });
            let others = others.map(|(_, place)| place.newcomer);
            let of_site = |id: &&u64| site(self.open[id].from) == site(from);
            let room = kept.iter().filter(of_site).count() < limits.kept_per_site;
            let itself = (inherited.is_none() || !room).then_some(newcomer);
            let goes = most_served(others.chain(itself), now)?.0;
            if goes == id {
                return None;
            }
            // Its thread ends by itself. The place is free now, but the thread frees the count.
            if let Some(place) = self.open.remove(&goes) {
                let _ = place.stream.shutdown(Shutdown::Both);
            }
        }
        self.came.connect(ip, now);
        let place = Place {
            stream: stream.clone(),
            from,
            newcomer,
            earned: None,
            inherited,
        };
        self.open.insert(id, place);
        Some(id)
    }

    /// From where a share counted lately, and when.
    fn lately(&self, limits: &Limits, now: Duration) -> BTreeMap<Payer, Duration> {
        let worked = self.worked.iter().map(|(from, worker)| (*from, worker.at));
        let lately = worked.filter(|(_, at)| now.saturating_sub(*at) <= limits.earned);
        lately.collect()
    }

    /// Whether a connection can have `units` now. Its own budget is not looked at.
    fn turn(&mut self, limits: &Limits, id: u64, units: u64, now: Duration) -> Turn {
        let lately =
            |at: Option<Duration>| at.is_some_and(|at| now.saturating_sub(at) <= limits.earned);
        let Some(place) = self.open.get(&id) else {
            return Turn::Stranger;
        };
        if lately(place.earned) {
            return Turn::Now;
        }
        let worker = self.worked.get_mut(&place.from);
        let Some(worker) = worker.filter(|_| lately(place.inherited)) else {
            return Turn::Stranger;
        };
        let wait = worker.budget.open_at(now).saturating_sub(now);
        if wait > Duration::ZERO {
            return Turn::Wait(wait);
        }
        worker.budget.charge(units, now);
        Turn::Now
    }

    /// A share of this connection counted.
    fn earn(&mut self, limits: &Limits, id: u64, now: Duration) {
        let Some(place) = self.open.get_mut(&id) else {
            return;
        };
        place.earned = Some(now);
        let worker = self.worked.entry(place.from);
        worker.or_insert_with(|| Worker::new(limits, now)).at = now;
        if self.worked.len() > MOST_WORKED {
            self.worked
                .retain(|_, worker| now.saturating_sub(worker.at) <= limits.earned);
        }
        if self.worked.len() > MOST_WORKED {
            let oldest = self.worked.iter().min_by_key(|(_, worker)| worker.at);
            if let Some(oldest) = oldest.map(|(from, _)| *from) {
                self.worked.remove(&oldest);
            }
        }
    }
}

#[derive(Default)]
struct Latest {
    number: u64,
    message: Option<Arc<[u8]>>,
    /// The encoded transactions of the latest jobs, without the coinbase.
    transactions: BTreeMap<u32, Arc<[Vec<u8>]>>,
}

/// What one customer can usually get: an IPv4 /24 or an IPv6 /48, as in the node's own limits.
pub(crate) fn site(from: Payer) -> Payer {
    match from {
        Payer::V4([a, b, c, _]) => Payer::V4([a, b, c, 0]),
        Payer::V6([a, b, c, d, e, f, ..]) => Payer::V6([a, b, c, d, e, f, 0, 0]),
    }
}

/// Those who wait, in the order of their turns.
#[derive(Default)]
struct Line {
    next: u64,
    order: BTreeMap<u64, Payer>,
    places: BTreeMap<Payer, u64>,
}

impl Line {
    /// Whoever is in the line already stays where it is.
    fn join(&mut self, from: Payer) {
        if let Entry::Vacant(place) = self.places.entry(from) {
            place.insert(self.next);
            self.order.insert(self.next, from);
            self.next += 1;
        }
    }

    fn leave(&mut self, from: Payer) {
        if let Some(place) = self.places.remove(&from) {
            self.order.remove(&place);
        }
    }

    fn first(&self) -> Option<Payer> {
        self.order.first_key_value().map(|(_, first)| *first)
    }
}

/// Units of the largest answer, a page of the log.
const LARGEST: u64 = 2 * PART as u64 / 1_024 * FINE;

/// Units that a turn counts at least. A turn is work for the pool's computer, whatever the answer has, so
/// many questions for one byte would hold the others up without filling the line. The parts of a full
/// block are mostly larger than this.
const LEAST_TURN: u64 = 16;

/// What the sites had is counted in such parts of a unit.
const FINE: u64 = 1_024;

/// The sites that wait. The one that has had the least goes next, counted in units and not in turns,
/// because an answer can have one unit or 128. Whoever comes starts where the queue is now, so that
/// nobody can save up, and whoever has had more than that lately starts later.
///
/// A connection asks its next question only after an answer, so its site is out of the queue in between.
/// It must not lose anything by that, so it goes on from what it had, if that is not long ago.
#[derive(Default)]
struct Sites {
    next: u64,
    /// What a site has had that waited all the time. It rises with every turn, so sites that are always
    /// new cannot stay ahead of the others.
    now: u64,
    /// By the units so far, and between equals by who came first.
    order: BTreeMap<(u64, u64), Payer>,
    places: BTreeMap<Payer, (u64, u64)>,
    /// The units of sites that had a turn lately.
    had: BTreeMap<Payer, u64>,
}

impl Sites {
    fn join(&mut self, site: Payer) {
        if let Entry::Vacant(place) = self.places.entry(site) {
            let had = self.had.get(&site).copied();
            let key = (had.unwrap_or(self.now), self.next);
            self.next += 1;
            place.insert(key);
            self.order.insert(key, site);
        }
    }

    fn leave(&mut self, site: Payer) {
        if let Some(place) = self.places.remove(&site) {
            self.order.remove(&place);
        }
    }

    /// The first one takes its turn, and leaves the queue.
    fn take(&mut self, units: u64) {
        let Some(((start, _), site)) = self.order.pop_first() else {
            return;
        };
        self.places.remove(&site);
        let units = units.saturating_mul(FINE);
        let sites = self.order.len() as u64 + 1;
        self.now = self.now.max(start).saturating_add(units / sites);
        // Sites between two questions are not counted, so this must not run away from those that wait.
        if let Some(((first, _), _)) = self.order.first_key_value() {
            self.now = self.now.min(first.saturating_add(LARGEST));
        }
        self.had.insert(site, start.saturating_add(units));
        // One of the largest answers is what others can get in between.
        let long_ago = self.now.saturating_sub(LARGEST);
        self.had.retain(|_, had| *had >= long_ago);
    }

    fn first(&self) -> Option<Payer> {
        self.order.first_key_value().map(|(_, first)| *first)
    }
}

/// What is sent to all together who have no counted share. Each site gets as much as the others, and its
/// addresses (IPv6: /64) take turns, whatever the number of connections. So nobody can get more by having
/// more of what one customer gets for nothing.
struct Strangers {
    bucket: Bucket,
    sites: Sites,
    /// The addresses of each site in the line, and how many connections of each wait.
    addresses: BTreeMap<Payer, Line>,
    waiting: BTreeMap<Payer, usize>,
}

impl Strangers {
    fn new(limits: &Limits) -> Self {
        let (burst, per_10_s) = (limits.strangers_burst, limits.strangers_per_10_s);
        Strangers {
            bucket: Bucket::new(burst, per_10_s, Duration::ZERO),
            sites: Sites::default(),
            addresses: BTreeMap::new(),
            waiting: BTreeMap::new(),
        }
    }

    fn join(&mut self, from: Payer) {
        *self.waiting.entry(from).or_default() += 1;
        self.sites.join(site(from));
        self.addresses.entry(site(from)).or_default().join(from);
    }

    /// One connection waits no more. The others keep their places.
    fn leave(&mut self, from: Payer) {
        let Some(count) = self.waiting.get_mut(&from) else {
            return;
        };
        *count -= 1;
        if *count > 0 {
            return;
        }
        self.waiting.remove(&from);
        if let Entry::Occupied(mut line) = self.addresses.entry(site(from)) {
            line.get_mut().leave(from);
            if line.get().first().is_none() {
                line.remove();
                self.sites.leave(site(from));
            }
        }
    }

    fn first(&self) -> Option<Payer> {
        self.addresses.get(&self.sites.first()?)?.first()
    }

    /// Takes a turn. If it is not time for that, returns how long to wait, or nothing if another address
    /// is first.
    fn take(&mut self, from: Payer, units: u64, now: Duration) -> Result<(), Option<Duration>> {
        let open = self.bucket.open_at(now);
        if open > now {
            return Err(Some(open - now));
        }
        if self.first() != Some(from) {
            return Err(None);
        }
        self.bucket.charge(units, now);
        self.sites.take(units);
        self.leave(from);
        // Others from there may wait.
        if let Some(line) = self.addresses.get_mut(&site(from)) {
            self.sites.join(site(from));
            if self.waiting.contains_key(&from) {
                line.leave(from);
                line.join(from);
            }
        }
        Ok(())
    }
}

/// The block before the current jobs, so that the node is asked for it only once.
#[derive(Default)]
struct Parent {
    id: Hash32,
    block: Vec<u8>,
}

pub struct Remote {
    pool: Arc<Pool>,
    key: PoolKey,
    log: Hash32,
    welcome: Arc<[u8]>,
    limits: Limits,
    start: Instant,
    places: Mutex<Places>,
    latest: Mutex<Latest>,
    parent: Mutex<Parent>,
    changed: Condvar,
    strangers: Mutex<Strangers>,
    turn: Condvar,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Remote {
    /// `key` must be the one in the first line of the pool's log. A pool without a share needs
    /// [`Pool::pay_first`] before.
    pub fn new(pool: Arc<Pool>, key: PoolKey, limits: Limits) -> Result<Arc<Remote>, PoolError> {
        let (log, named) = pool.name()?;
        if named != Some(key.public()) {
            return Err(PoolError::Other(
                "the pool's log has another key or none, so miners elsewhere cannot check its jobs",
            ));
        }
        if !pool.has_payee()? {
            return Err(PoolError::Other(
                "the operator must name who is paid for blocks before the first share",
            ));
        }
        let welcome = encode(&Answer::Welcome {
            network: pool.network().to_owned(),
            first_line: pool.first_line()?,
        })?;
        // This run's time begins with `earned`, so that earlier shares have one as well.
        let worked = Worked::of(pool.directory()).read(clock(), limits.earned);
        let worked = worked.into_iter();
        let places = Places {
            worked: worked
                .map(|(from, ago)| {
                    (
                        from,
                        Worker::new(&limits, limits.earned.saturating_sub(ago)),
                    )
                })
                .collect(),
            ..Places::default()
        };
        Ok(Arc::new(Remote {
            pool,
            key,
            log,
            welcome,
            limits,
            start: Instant::now(),
            places: Mutex::new(places),
            latest: Mutex::default(),
            parent: Mutex::default(),
            changed: Condvar::new(),
            strangers: Mutex::new(Strangers::new(&limits)),
            turn: Condvar::new(),
        }))
    }

    /// The name that miners need to connect.
    pub fn log(&self) -> &Hash32 {
        &self.log
    }

    /// Accepts connections and signs jobs until the program ends.
    pub fn serve(self: &Arc<Self>, listener: TcpListener) -> io::Result<()> {
        let signer = self.clone();
        std::thread::Builder::new().spawn(move || signer.sign_jobs())?;
        let writer = self.clone();
        std::thread::Builder::new().spawn(move || writer.write_worked())?;
        let remote = self.clone();
        std::thread::Builder::new().spawn(move || loop {
            match listener.accept() {
                Ok((stream, from)) => remote.admit(stream, from),
                // Too many open files, for example. Do not spin until one is free.
                Err(_) => std::thread::sleep(LOOK),
            }
        })?;
        Ok(())
    }

    fn now(&self) -> Duration {
        self.limits.earned + self.start.elapsed()
    }

    fn write_worked(&self) {
        let file = Worked::of(self.pool.directory());
        // The file can have some of an earlier run whose hour is over.
        let mut last = None;
        loop {
            std::thread::sleep(self.limits.written);
            let now = self.now();
            // Not under the lock below: a slow disk must not stop the pool.
            let worked = lock(&self.places).lately(&self.limits, now);
            if last.as_ref() == Some(&worked) {
                continue;
            }
            let times = worked.iter();
            let times = times.map(|(from, at)| (*from, now.saturating_sub(*at)));
            // On a full disk, the miners are newcomers after the next start. The pool works on.
            if file.write(clock(), &times.collect()).is_ok() {
                last = Some(worked);
            }
        }
    }

    fn sign_jobs(&self) {
        let mut last = None;
        loop {
            match self.pool.newer(last) {
                Ok(Some((block, work))) => {
                    last = Some(work.job);
                    let signature = self.key.sign(&self.log, work.job, &work.header.0);
                    let (job, txs) = (work.job, block.txs.as_slice().iter().skip(1));
                    let txs: Arc<[Vec<u8>]> = txs.map(Wire::encode).collect();
                    let transactions = txs.iter().map(|tx| Hex(digest(tx))).collect();
                    let message = signature.map(|signature| {
                        encode(&Answer::Job(SignedJob {
                            work,
                            transactions,
                            signature: Hex(signature),
                        }))
                    });
                    match message {
                        Some(Ok(message)) if message.len() <= MOST_ANSWERED => {
                            let mut latest = lock(&self.latest);
                            latest.number += 1;
                            latest.message = Some(message);
                            latest.transactions.insert(job, txs);
                            while latest.transactions.len() > LIVE_JOBS {
                                latest.transactions.pop_first();
                            }
                            self.changed.notify_all();
                        }
                        _ => tell("A job could not be signed for miners on other computers."),
                    }
                }
                _ => std::thread::sleep(LOOK),
            }
        }
    }

    /// Gives a new connection a place. If there is none, the one goes that has done no work lately and
    /// comes from where most came from ([`most_served`]), which can be the new one.
    fn admit(self: &Arc<Self>, stream: TcpStream, from: SocketAddr) {
        let stream = Arc::new(stream);
        let id = lock(&self.places).admit(&self.limits, &stream, from.ip(), self.now());
        let Some(id) = id else {
            let _ = stream.shutdown(Shutdown::Both);
            return;
        };
        let seat = Seat {
            remote: self.clone(),
            id,
            ip: from.ip(),
            stream,
            payees: BTreeSet::new(),
        };
        // If no thread can start, the closure is dropped, which frees the place.
        let thread = std::thread::Builder::new().stack_size(STACK);
        let _ = thread.spawn(move || {
            let _ = seat.answer();
        });
    }

    fn parent(&self, job: u32, from: u32) -> Result<Option<Part>, PoolError> {
        let Some(id) = self.pool.parent_of(job)? else {
            return Ok(None);
        };
        let mut parent = lock(&self.parent);
        if parent.id != id {
            let Some(block) = self.pool.parent_block(job)? else {
                return Ok(None);
            };
            *parent = Parent {
                id,
                block: block.block.0,
            };
        }
        Ok(Part::cut(&parent.block, from))
    }

    /// Connections that have a place now.
    pub fn connections(&self) -> usize {
        lock(&self.places).open.len()
    }
}

/// The digest by which a miner knows that it has a transaction. Only a name: the header decides.
pub fn digest(transaction: &[u8]) -> Hash32 {
    sha3(crate::share::TAG_TRANSACTION, transaction)
}

/// One connection that has a place.
struct Seat {
    remote: Arc<Remote>,
    id: u64,
    ip: IpAddr,
    stream: Arc<TcpStream>,
    payees: BTreeSet<Hash32>,
}

impl Drop for Seat {
    fn drop(&mut self) {
        let _ = self.stream.shutdown(Shutdown::Both);
        for payee in &self.payees {
            let _ = self.remote.pool.leave(payee, site(Payer::of(self.ip)));
        }
        let mut places = lock(&self.remote.places);
        places.open.remove(&self.id);
        places.came.disconnect(self.ip, self.remote.now());
        drop(places);
        // The thread that sends jobs may wait for the next one. Under the lock, so that it cannot miss
        // this between its look and its wait.
        let _latest = lock(&self.remote.latest);
        self.remote.changed.notify_all();
    }
}

impl Seat {
    fn has_place(&self) -> bool {
        lock(&self.remote.places).open.contains_key(&self.id)
    }

    fn answer(mut self) -> io::Result<()> {
        let (remote, limits) = (&self.remote.clone(), self.remote.limits);
        self.stream.set_nodelay(true)?;
        let hello = receive(&self.stream, MOST_ASKED, limits.hello)?;
        if !matches!(hello, Ask::Hello { version: VERSION, log } if log.0 == remote.log) {
            return Ok(());
        }
        // Two threads send. A message must not start inside another one.
        let sending = Arc::new(Mutex::new(()));
        send(&self.stream, &remote.welcome)?;
        let jobs = Jobs {
            remote: remote.clone(),
            id: self.id,
            stream: self.stream.clone(),
            sending: sending.clone(),
        };
        let thread = std::thread::Builder::new().stack_size(STACK);
        thread.spawn(move || jobs.send_all())?;

        let mut budget = Bucket::new(limits.burst, limits.per_10_s, remote.now());
        let mut wrong = 0;
        while self.has_place() {
            // Whoever asks for too much waits, and with it only its own next questions.
            let now = remote.now();
            std::thread::sleep(budget.open_at(now).saturating_sub(now));
            let ask = receive(&self.stream, MOST_ASKED, limits.idle)?;
            // Also for a question that has no answer.
            budget.charge(1, remote.now());
            let answer = match ask {
                Ask::Hello { .. } => return Ok(()),
                Ask::Payee(payee) => {
                    if self.payees.contains(&payee.0) {
                        continue;
                    }
                    if self.payees.len() >= limits.payees {
                        return Ok(());
                    }
                    self.payees.insert(payee.0);
                    // Without a job, this makes the first one.
                    let _ = remote.pool.expect(&payee.0);
                    continue;
                }
                Ask::Share {
                    id,
                    job,
                    payee,
                    nonce,
                } => {
                    let result = remote.pool.submit(job, &payee.0, &nonce.0);
                    match &result {
                        Ok((_, true)) => {
                            lock(&remote.places).earn(&limits, self.id, remote.now());
                        }
                        Err(e) if e.message == Fault::Stale.to_string() => {}
                        // The log is public, so anybody can send its shares again.
                        _ => wrong += 1,
                    }
                    budget.charge(SHARE_COST, remote.now());
                    let result = result.map(|(accepted, _)| accepted);
                    let result = result.map_err(|e| e.message.into_owned());
                    Answer::Share { id, result }
                }
                Ask::Transaction { job, index, from } => {
                    let whole = lock(&remote.latest).transactions.get(&job).cloned();
                    let whole = whole.as_ref().and_then(|txs| txs.get(index as usize));
                    let part = whole.and_then(|whole| Part::cut(whole, from));
                    self.wait_for_turn(part.as_ref().map_or(0, Part::length));
                    Answer::Transaction {
                        job,
                        index,
                        from,
                        part,
                    }
                }
                Ask::Parent { job, from } => {
                    let part = remote.parent(job, from).map_err(other)?;
                    self.wait_for_turn(part.as_ref().map_or(0, Part::length));
                    Answer::Parent { job, from, part }
                }
                Ask::Log { from } => {
                    let page = remote.pool.log(from, 2 * PART as u64).map_err(other)?;
                    self.wait_for_turn(page.text.len());
                    Answer::Log {
                        from,
                        text: page.text,
                    }
                }
                Ask::Ping { id } => Answer::Pong {
                    id,
                    latest: remote.pool.latest_number().map_err(other)?,
                },
            };
            let message = encode(&answer)?;
            budget.charge(units(message.len()) - 1, remote.now());
            let _turn = lock(&sending);
            send(&self.stream, &message)?;
            if wrong > limits.wrong {
                return Ok(());
            }
        }
        Ok(())
    }

    /// Strangers cannot use up the pool's line, not even with many connections. Nor can those who worked
    /// once and connect again and again.
    fn wait_for_turn(&self, bytes: usize) {
        if bytes == 0 {
            return;
        }
        loop {
            let (limits, now) = (&self.remote.limits, self.remote.now());
            let turn = lock(&self.remote.places).turn(limits, self.id, units(bytes), now);
            match turn {
                Turn::Now => return,
                Turn::Stranger => break,
                Turn::Wait(wait) => std::thread::sleep(wait.min(LOOK)),
            }
        }
        let from = Payer::of(self.ip);
        let turn = units(bytes).max(LEAST_TURN);
        let mut strangers = lock(&self.remote.strangers);
        strangers.join(from);
        loop {
            let wait = match strangers.take(from, turn, self.remote.now()) {
                Ok(()) => break,
                Err(wait) => wait.unwrap_or(LOOK).min(LOOK),
            };
            let waited = self.remote.turn.wait_timeout(strangers, wait);
            strangers = waited.unwrap_or_else(PoisonError::into_inner).0;
            if !self.has_place() {
                strangers.leave(from);
                break;
            }
        }
        drop(strangers);
        self.remote.turn.notify_all();
    }
}

fn units(bytes: usize) -> u64 {
    bytes.div_ceil(1_024) as u64
}

fn other(e: PoolError) -> io::Error {
    io::Error::other(e.to_string())
}

/// Sends each new job to one connection. A slow one misses those that a newer one has replaced.
struct Jobs {
    remote: Arc<Remote>,
    id: u64,
    stream: Arc<TcpStream>,
    sending: Arc<Mutex<()>>,
}

impl Jobs {
    fn send_all(self) {
        let mut sent = 0;
        while let Some((number, message)) = self.next(sent) {
            sent = number;
            let _turn = lock(&self.sending);
            if send(&self.stream, &message).is_err() {
                let _ = self.stream.shutdown(Shutdown::Both);
                return;
            }
        }
    }

    fn next(&self, sent: u64) -> Option<(u64, Arc<[u8]>)> {
        let mut latest = lock(&self.remote.latest);
        loop {
            // The place is freed before this lock is taken to wake this thread.
            if !lock(&self.remote.places).open.contains_key(&self.id) {
                return None;
            }
            if let Some(message) = latest.message.as_ref().filter(|_| latest.number > sent) {
                return Some((latest.number, message.clone()));
            }
            let waited = self.remote.changed.wait(latest);
            latest = waited.unwrap_or_else(PoisonError::into_inner);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIMITS: Limits = Limits {
        places: 8,
        per_address: 3,
        ..Limits::DEFAULT
    };

    fn at(seconds: u64) -> Duration {
        Duration::from_secs(seconds)
    }

    fn come(places: &mut Places, stream: &Arc<TcpStream>, ip: &str, now: u64) -> Option<u64> {
        places.admit(&LIMITS, stream, ip.parse().unwrap(), at(now))
    }

    /// One place of a flood is worth nothing against somebody who works.
    #[test]
    fn a_flood_does_not_push_miners_out() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let stream = Arc::new(stream);
        let mut places = Places::default();
        let miner = come(&mut places, &stream, "203.0.113.1", 0).unwrap();
        places.open.get_mut(&miner).unwrap().earned = Some(at(3_000));
        // Three connections from one address, and no more.
        for _ in 0..4 {
            come(&mut places, &stream, "198.51.100.1", 4_000);
        }
        assert_eq!(places.open.len(), 4);
        // One site with many addresses, again and again.
        for second in 4_000..5_000 {
            let ip = format!("198.51.100.{}", 2 + second % 250);
            come(&mut places, &stream, &ip, second);
            assert!(places.open.len() <= LIMITS.places);
            assert!(places.open.contains_key(&miner));
        }
        // Someone new from elsewhere gets a place, and has time to work for it.
        let new = come(&mut places, &stream, "192.0.2.1", 5_000).unwrap();
        for second in 5_000..5_120 {
            let ip = format!("198.51.100.{}", 2 + second % 250);
            come(&mut places, &stream, &ip, second);
            assert!(places.open.contains_key(&new));
        }
        // If all have worked, nobody goes.
        for place in places.open.values_mut() {
            place.earned = Some(at(5_000));
        }
        assert_eq!(come(&mut places, &stream, "192.0.2.2", 5_200), None);
        // After an hour without a share, one can go again.
        assert!(come(&mut places, &stream, "192.0.2.3", 8_601).is_some());
    }

    /// Who comes again and again after one counted share goes on with what is left. Another share does not
    /// fill it either: it opens the budget of the connection that sent it.
    #[test]
    fn an_address_has_one_budget() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let stream = Arc::new(stream);
        let mut places = Places::default();
        let turn = |places: &mut Places, id, now| places.turn(&LIMITS, id, 1_024, at(now));
        let one = come(&mut places, &stream, "203.0.113.1", 0).unwrap();
        assert_eq!(turn(&mut places, one, 0), Turn::Stranger);
        for _ in 0..2 {
            places.earn(&LIMITS, one, at(1));
            assert_eq!(turn(&mut places, one, 1), Turn::Now);
        }
        places.open.clear();
        // 10 MiB at once, and then 512 KiB a second.
        for _ in 0..10 {
            let next = come(&mut places, &stream, "203.0.113.1", 1).unwrap();
            assert_eq!(turn(&mut places, next, 1), Turn::Now);
            places.open.clear();
        }
        let next = come(&mut places, &stream, "203.0.113.1", 1).unwrap();
        assert!(matches!(turn(&mut places, next, 1), Turn::Wait(_)));
        assert_eq!(turn(&mut places, next, 2), Turn::Now);
        assert!(matches!(turn(&mut places, next, 2), Turn::Wait(_)));
        // One of the address at a time.
        let second = come(&mut places, &stream, "203.0.113.1", 2).unwrap();
        assert_eq!(turn(&mut places, second, 2), Turn::Stranger);
        places.earn(&LIMITS, next, at(2));
        assert_eq!(turn(&mut places, next, 2), Turn::Now);
        places.open.clear();
        let next = come(&mut places, &stream, "203.0.113.1", 2).unwrap();
        assert!(matches!(turn(&mut places, next, 2), Turn::Wait(_)));
        // Nobody is known for more than an hour.
        assert_eq!(turn(&mut places, next, 3_603), Turn::Stranger);
        assert!(places.lately(&LIMITS, at(3_603)).is_empty());
        // The hour begins with the last share, for the connection and for its address.
        for second in [4_000, 6_000] {
            places.earn(&LIMITS, next, at(second));
        }
        assert_eq!(turn(&mut places, next, 9_600), Turn::Now);
        assert_eq!(turn(&mut places, next, 9_601), Turn::Stranger);
        assert_eq!(places.lately(&LIMITS, at(9_600)).len(), 1);
        assert!(places.lately(&LIMITS, at(9_601)).is_empty());
        places.open.clear();
        let next = come(&mut places, &stream, "203.0.113.1", 9_600).unwrap();
        assert_eq!(turn(&mut places, next, 9_600), Turn::Now);
    }

    /// Someone with one site and a little work cannot keep all others out.
    #[test]
    fn one_site_cannot_hold_all_places() {
        let limits = Limits {
            kept_per_site: 4,
            ..LIMITS
        };
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let stream = Arc::new(stream);
        let mut places = Places::default();
        let come = |places: &mut Places, ip: &str, now: u64| {
            places.admit(&limits, &stream, ip.parse().unwrap(), at(now))
        };
        let mut site = Vec::new();
        for n in 0..8 {
            let id = come(&mut places, &format!("198.51.100.{n}"), 0).unwrap();
            places.earn(&limits, id, at(10));
            site.push(id);
        }
        // Newcomers from elsewhere get in, and have time to work, also if the site comes again and again.
        let new = [1, 2, 3].map(|n| come(&mut places, &format!("192.0.{n}.1"), 100).unwrap());
        for second in 101..200 {
            come(&mut places, &format!("198.51.100.{}", second % 250), second);
        }
        assert!(new.iter().all(|id| places.open.contains_key(id)));
        for id in new {
            places.earn(&limits, id, at(200));
        }
        // Then one more gets in, and the site keeps those of its places that it had first.
        let last = come(&mut places, "192.0.4.1", 201).unwrap();
        for second in 202..300 {
            // Those of the site who have worked there are newcomers too, since it has no more to keep.
            let ip = format!("198.51.100.{}", 4 + second % 4);
            if second == 206 {
                places.earn(&limits, last, at(second));
            }
            assert_eq!(come(&mut places, &ip, second), None);
        }
        let left: Vec<u64> = places.open.keys().copied().collect();
        assert_eq!(left, [&site[..4], &new, &[last]].concat());
        // While places are free, a site can have more than it can keep.
        places.open.retain(|id, _| !new.contains(id));
        for n in 10..13 {
            assert!(come(&mut places, &format!("198.51.100.{n}"), 300).is_some());
        }
        // One who works does not lose its place to a newcomer from its own address, also beyond the limit.
        let limits = Limits {
            kept_per_site: 1,
            ..LIMITS
        };
        let mut places = Places::default();
        for second in 0..2 * LIMITS.per_address as u64 {
            let ip = "198.51.100.1".parse().unwrap();
            let id = places.admit(&limits, &stream, ip, at(second));
            id.iter()
                .for_each(|id| places.earn(&limits, *id, at(second)));
        }
        let ids: Vec<u64> = places.open.keys().copied().collect();
        assert_eq!(ids, [0, 1, 2]);
        // The pool's own limits also need many sites.
        let own = Limits::DEFAULT;
        assert!(own.places > 7 * own.kept_per_site);
    }

    /// After a broken connection, a miner is not a stranger. But only one place is kept for its address,
    /// which others may share.
    #[test]
    fn a_miner_finds_its_place_again() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let stream = Arc::new(stream);
        let mut places = Places::default();
        let first = come(&mut places, &stream, "203.0.113.1", 0).unwrap();
        places.earn(&LIMITS, first, at(10));
        places.open.remove(&first);
        let flood = |places: &mut Places, from: u64| {
            for n in from..from + 1_000 {
                let ip = format!("{}.{}.7.7", 1 + n % 99, n % 256);
                come(places, &stream, &ip, n);
            }
        };
        flood(&mut places, 20);
        assert_eq!(places.open.len(), LIMITS.places);
        // Also if its line is so bad that it has come more often than all others.
        for n in 0..20 {
            let id = come(&mut places, &stream, "203.0.113.1", 1_020).unwrap();
            places.open.remove(&id);
            come(&mut places, &stream, &format!("{}.9.9.9", 100 + n), 1_020);
        }
        let again = come(&mut places, &stream, "203.0.113.1", 1_020).unwrap();
        let second = come(&mut places, &stream, "203.0.113.1", 1_020);
        flood(&mut places, 1_021);
        assert!(places.open.contains_key(&again));
        assert!(second.is_none_or(|second| !places.open.contains_key(&second)));
        // Not for ever without work.
        flood(&mut places, 3_700);
        assert!(!places.open.contains_key(&again));
    }

    /// Silent connections cannot keep the others out who share their address.
    #[test]
    fn a_shared_address_stays_open() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let stream = Arc::new(stream);
        let mut places = Places::default();
        for _ in 0..LIMITS.per_address {
            come(&mut places, &stream, "203.0.113.1", 0).unwrap();
        }
        let elsewhere = [0; 3].map(|_| come(&mut places, &stream, "192.0.2.1", 0).unwrap());
        let miner = come(&mut places, &stream, "203.0.113.1", 60).unwrap();
        assert_eq!(places.open.len(), 2 * LIMITS.per_address);
        assert!(elsewhere.iter().all(|id| places.open.contains_key(id)));
        // Those who work there keep their places.
        places.earn(&LIMITS, miner, at(70));
        for second in 100..200 {
            come(&mut places, &stream, "203.0.113.1", second);
        }
        assert!(places.open.contains_key(&miner));
        assert_eq!(places.open.len(), 2 * LIMITS.per_address);
    }

    #[test]
    fn few_addresses_are_remembered() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let stream = Arc::new(stream);
        let mut places = Places::default();
        for n in 0..MOST_WORKED as u64 + 50 {
            let ip = format!("10.{}.{}.1", n / 256, n % 256);
            let id = come(&mut places, &stream, &ip, n / 100).unwrap();
            places.earn(&LIMITS, id, at(n / 100));
            places.open.remove(&id);
        }
        assert_eq!(places.worked.len(), MOST_WORKED);
        let first = Payer::of("10.0.0.1".parse().unwrap());
        assert!(!places.worked.contains_key(&first));
    }

    /// Somebody with networks without an end takes a new one for each question.
    #[test]
    fn new_networks_do_not_stay_ahead() {
        let of = |n: u64| Payer::of(format!("10.{}.{}.1", n / 256, n % 256).parse().unwrap());
        for units in [1, 128] {
            let mut strangers = Strangers::new(&LIMITS);
            let small = of(0);
            strangers.join(small);
            let (mut its, mut last) = (0, 0);
            for turn in 1..=20_000 {
                // Ten of them wait at any time.
                strangers.join(of(turn));
                if turn <= 10 {
                    continue;
                }
                let first = strangers.first().unwrap();
                let units = if first == small { 17 } else { units };
                assert_eq!(strangers.take(first, units, at(1_000 * turn)), Ok(()));
                if first == small {
                    its += 1;
                    last = turn;
                    strangers.join(small);
                    // Its turn is one that the others do not have.
                    let gone = strangers.first().unwrap();
                    strangers.leave(gone);
                }
            }
            // An eleventh of what is sent is 118 turns of 17 units, or 8,900. Allow a tenth less or more.
            let part = if units == 1 { 106..=130 } else { 8_000..=9_800 };
            assert!(part.contains(&its), "{its}");
            assert!(last > 19_000);
            assert!(strangers.sites.had.len() < 2_000);
        }
    }

    /// A new miner asks for small payments, and the others for full pages of the log. All of them ask
    /// again only after an answer, so they leave the queue in between.
    #[test]
    fn turns_count_what_is_sent() {
        let of = |n: u64| Payer::of(format!("10.{}.{}.1", n / 256, n % 256).parse().unwrap());
        for networks in [1, 15, 100] {
            let limits = Limits {
                strangers_burst: 1,
                strangers_per_10_s: 40_960,
                ..LIMITS
            };
            let mut strangers = Strangers::new(&limits);
            let small = of(0);
            (1..=networks).for_each(|n| strangers.join(of(n)));
            let (mut now, mut all, mut its) = (at(1), 0, 0);
            let mut waits = Vec::new();
            for turn in 0..20_000 {
                if turn == 1_000 {
                    (all, its) = (0, 0);
                    strangers.join(small);
                }
                let first = strangers.first().unwrap();
                let units = if first == small { 17 } else { 128 };
                while let Err(wait) = strangers.take(first, units, now) {
                    now += wait.unwrap();
                }
                all += units;
                its += if first == small { 17 } else { 0 };
                // The others wait already when it asks again.
                waits.push(first);
                if waits.len() > 1 || networks == 1 {
                    strangers.join(waits.remove(0));
                }
            }
            let part = all / (networks + 1);
            assert!(
                its > part * 9 / 10 && its < part * 11 / 10,
                "{its} of {all}"
            );
            assert!(strangers.sites.had.len() as u64 <= networks + 1);
        }
    }

    /// Whoever has the most connections and addresses and asks for the most gets no more than its turn.
    #[test]
    fn strangers_take_turns() {
        let of = |ip: &str| Payer::of(ip.parse().unwrap());
        // One customer with many addresses, and two others. Twelve connections from the first address.
        let v4: Vec<_> = (1..=200).map(|n| of(&format!("203.0.113.{n}"))).collect();
        let v6 = (1..=200).map(|n| of(&format!("2001:db8:1:{:x}::1", 77 * n)));
        let v6: Vec<_> = v6.collect();
        for greedy in [v4, v6] {
            let limits = Limits {
                strangers_burst: 1,
                strangers_per_10_s: 1_000,
                ..LIMITS
            };
            let mut strangers = Strangers::new(&limits);
            for _ in 0..11 {
                strangers.join(greedy[0]);
            }
            greedy.iter().for_each(|from| strangers.join(*from));
            let others = [of("192.0.2.1"), of("2001:db8:2::1")];
            // Each turn is worth a second, and whoever had one asks for more at once.
            let mut turns = Vec::new();
            for second in 0..700 {
                if second == 10 {
                    others.iter().for_each(|from| strangers.join(*from));
                }
                let first = strangers.first().unwrap();
                let wrong = if first == others[0] {
                    others[1]
                } else {
                    others[0]
                };
                let now = at(second);
                assert!(strangers.take(wrong, 100, now).is_err());
                if strangers.take(first, 100, now).is_ok() {
                    strangers.join(first);
                    turns.push(first);
                }
            }
            assert!(turns.len() > 690);
            let start = turns.iter().position(|from| others.contains(from)).unwrap();
            assert!(start <= 11);
            let count = |from: Payer| turns[start..].iter().filter(|turn| **turn == from).count();
            for other in others {
                assert!(count(other) >= turns[start..].len() / 3);
            }
            // The addresses of one customer take turns too.
            assert!(greedy.iter().all(|from| count(*from) <= 2));
            assert!(greedy.iter().filter(|from| count(**from) >= 1).count() > 190);
            // Whoever goes does not move the others, and holds nobody up.
            let first = strangers.first().unwrap();
            strangers.join(first);
            strangers.leave(first);
            assert_eq!(strangers.first(), Some(first));
            for _ in 0..11 {
                strangers.leave(greedy[0]);
            }
            greedy.iter().for_each(|from| strangers.leave(*from));
            strangers.leave(others[0]);
            assert_eq!(strangers.take(others[1], 1, at(800)), Ok(()));
            assert!(strangers.sites.order.is_empty() && strangers.sites.places.is_empty());
            assert!(strangers.addresses.is_empty() && strangers.waiting.is_empty());
        }
    }
}
