//! Searches, and sends what it finds.
//!
//! The card is used from the caller's thread. Beside it, one thread talks to the miner's node, one to
//! the source of the work, and one reports. So a solved block goes to the miner's own node at once,
//! also while a pool does not answer.

use crate::event::{Activity, Event};
use crate::hasher::{hash_at, nonce_at, probe, Hasher};
use crate::source::{check_pool, Nonces, Sent, Source, Work};
use core_types::Hash32;
use mining_pool::clock::Clock;
use mining_pool::miner::Problem;
use mining_pool::share::chance;
use node_rpc::client::call;
use node_rpc::hex::Hex;
use pow_gpu::MAX_RUN;
use serde::Deserialize;
use serde_json::json;
use std::collections::VecDeque;
use std::net::SocketAddr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::{sleep, Scope, ScopedJoinHandle};
use std::time::{Duration, Instant};

/// Wanted time of one run on the card. Until it ends, a card that also drives a screen can do nothing
/// else, and a pause or a new block has to wait.
const RUN_TIME: Duration = Duration::from_millis(100);

/// The first run. The largest is [`MAX_RUN`].
const FIRST_RUN: u32 = 1 << 16;

/// Hits that one run should have on average at most. The kernel has room for 4,096.
const HITS: f64 = 4.0;

/// How often the miner looks whether its node has another tip.
const TIP_POLL: Duration = Duration::from_millis(250);

/// How often it asks for newer work on the same tip: for new transactions and the time.
const SOLO_REFRESH: Duration = Duration::from_secs(5);
const POOL_REFRESH: Duration = Duration::from_secs(1);

/// Between two questions for work when there is none. It doubles from the first to the second.
const SHORT_WAIT: Duration = Duration::from_millis(5);
const LONG_WAIT: Duration = Duration::from_millis(250);

/// Work is given up when nobody has confirmed it for this long. A block could then not be sent.
const OLDEST_WORK: Duration = Duration::from_secs(60);

/// Between two tries to reach a node or a pool that still starts.
const RETRY: Duration = Duration::from_secs(1);

const STATUS_TIME: Duration = Duration::from_secs(5);

/// Being without work for less than this is not reported. It happens at every new block.
const UNREPORTED: Duration = Duration::from_secs(1);

/// A share that waited for longer than this until it was too late is a refused one, because the pool did
/// not answer the shares before it. Otherwise a new block was just faster.
const SHARE_WAIT: Duration = Duration::from_secs(2);

const PROBE_TIME: Duration = Duration::from_secs(60);

/// The longest time between two checks of a pool's whole log while the miner works. It is also checked at
/// the end.
pub const LOG_CHECK: Duration = Duration::from_secs(6 * 3600);

/// The time between the first two checks. The first one comes with the first job, because nothing else shows
/// that a pool keeps the blocks for itself. Each time after it is twice as long, so that a long log costs
/// little.
const FIRST_LOG_CHECK: Duration = Duration::from_secs(60);

/// Between two tries to check it if the node or the pool is away.
const LOG_RETRY: Duration = Duration::from_secs(5);

/// How often a solved block is sent to a node that does not answer, or whose clock is behind, a second
/// apart.
const BLOCK_TRIES: u32 = 30;
const BLOCK_PAUSE: Duration = Duration::from_millis(if cfg!(test) { 1 } else { 1_000 });

const WRONG_NETWORK: &str = "wrong_network";

type Fault = (&'static str, String);

pub struct Settings {
    pub node: SocketAddr,
    /// The genesis ID of the only network that the owner allows. A short test has none.
    pub network: Option<Hash32>,
    /// Hashes a second, as a guess until the first run of full size. It decides how good a share must be.
    pub speed: f64,
    /// Percent of the time in which the card works.
    pub load: u8,
    /// What the owner of the computer allows. [`Control::Load`] cannot go above it.
    pub most_load: u8,
    /// Whether it waits for the first [`Control::Resume`].
    pub paused: bool,
    /// Stops after so many blocks, or shares in a pool.
    pub count: Option<u64>,
    /// Stops after so many hashes.
    pub max_hashes: Option<u64>,
    /// The longest time between two checks of a pool's log, [`LOG_CHECK`].
    pub log_check: Duration,
    /// How long the pool can be away during such a check, [`LONGEST_WAIT`](crate::source::LONGEST_WAIT).
    pub log_wait: Duration,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Control {
    Resume,
    Pause,
    Load(u8),
    Stop,
}

/// A share to send.
struct Found {
    work: Arc<Work>,
    nonce: Hash32,
    /// Whether it is a block too.
    solves: bool,
    /// When it was found, in [`Time::pools`](mining_pool::clock::Time::pools).
    at: Duration,
}

struct State {
    work: Option<Arc<Work>>,
    /// Since when there is none, for the reports.
    without: Instant,
    /// Stands still while no pool could give work.
    clock: Clock,
    /// Since when there is no work, and until when that time was counted against the pool, both in
    /// [`Time::pools`](mining_pool::clock::Time::pools).
    waits: Duration,
    counted: Duration,
    reason: Option<String>,
    /// The block after this one is solved, so more work on it would be for nothing.
    solved: Option<Hash32>,
    /// The last block that was worked on when the miner's node had another tip.
    left: Option<Hash32>,
    blocks: VecDeque<(Arc<Work>, Hash32)>,
    shares: VecDeque<Found>,
    load: u8,
    paused: bool,
    /// There was a pause that the source of the work was not told of.
    resumed: bool,
    stop: bool,
    /// The card has stopped for good.
    done: bool,
    searching: bool,
    fault: Option<Fault>,
    hashes: u64,
    found_blocks: u64,
    found_shares: u64,
}

/// What the threads and whoever controls the miner share.
pub struct Shared {
    state: Mutex<State>,
    changed: Condvar,
    most_load: u8,
    /// Set by a signal, which cannot do more than that.
    interrupted: Arc<AtomicBool>,
}

#[derive(Deserialize)]
struct ChainInfo {
    genesis_id: Hex<Hash32>,
    tip: Hex<Hash32>,
}

#[derive(Deserialize)]
struct Submitted {
    status: String,
}

impl Shared {
    pub fn new(settings: &Settings, interrupted: Arc<AtomicBool>) -> Self {
        let clock = Clock::default();
        clock.pause(settings.paused);
        Shared {
            state: Mutex::new(State {
                work: None,
                without: Instant::now(),
                clock,
                waits: Duration::ZERO,
                counted: Duration::ZERO,
                reason: None,
                solved: None,
                left: None,
                blocks: VecDeque::new(),
                shares: VecDeque::new(),
                load: settings.load,
                paused: settings.paused,
                resumed: false,
                stop: false,
                done: false,
                searching: false,
                fault: None,
                hashes: 0,
                found_blocks: 0,
                found_shares: 0,
            }),
            changed: Condvar::new(),
            most_load: settings.most_load,
            interrupted,
        }
    }

    pub fn control(&self, control: Control) {
        let mut state = self.lock();
        match control {
            Control::Resume => state.resume(),
            Control::Pause => {
                state.paused = true;
                state.clock.pause(true);
                // It will be old when the miner goes on.
                state.drop_work();
            }
            Control::Load(load) => state.load = load.min(self.most_load),
            Control::Stop => state.stop = true,
        }
        drop(state);
        self.changed.notify_all();
    }

    /// Whether somebody has stopped the miner, also before [`run`].
    pub fn stopped(&self) -> bool {
        self.lock().stop || self.interrupted.load(Ordering::Relaxed)
    }

    fn lock(&self) -> MutexGuard<'_, State> {
        // Every change of the state is complete before the lock is released.
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Waits for a change, but not longer than `time`.
    fn wait<'a>(&self, state: MutexGuard<'a, State>, time: Duration) -> MutexGuard<'a, State> {
        let waited = self.changed.wait_timeout(state, time);
        waited.unwrap_or_else(PoisonError::into_inner).0
    }

    fn change(&self, change: impl FnOnce(&mut State)) {
        change(&mut self.lock());
        self.changed.notify_all();
    }

    /// Stops the miner. The first fault is the one that is reported.
    fn fail(&self, code: &'static str, message: String) {
        self.change(|state| {
            state.stop = true;
            state.fault.get_or_insert((code, message));
        });
    }
}

impl State {
    fn status(&self, activity: Activity, speed: Option<u64>) -> Event {
        Event::Status {
            state: activity,
            hashes: self.hashes,
            hashes_per_second: speed,
            shares: self.found_shares,
            blocks: self.found_blocks,
            watts: None,
            reason: self
                .reason
                .clone()
                .filter(|_| activity == Activity::Waiting),
        }
    }

    fn drop_work(&mut self) {
        if self.work.take().is_some() {
            self.without = Instant::now();
            self.waits = self.clock.now().pools;
        }
    }

    /// The miner's node has another tip than `parent`.
    fn leave(&mut self, parent: Hash32) {
        self.left = Some(parent);
        if self.work.as_ref().is_some_and(|w| w.parent == parent) {
            self.drop_work();
        }
    }

    fn resume(&mut self) {
        if self.paused {
            self.paused = false;
            self.clock.pause(false);
            self.resumed = true;
            self.without = Instant::now();
        }
    }

    /// To call when a block joins or leaves the queue, and when the card gets work. A card that works does
    /// not wait for the miner's node to take a block.
    fn look_at_blocks(&self) {
        let waits = self.work.is_none() && !self.blocks.is_empty();
        self.clock.solved(waits);
    }

    /// The time without work that this did not give before, as far as it is the pool's. Zero while there is some. `None` in a pause:
    /// what came before it is counted with the next job.
    fn count_without_work(&mut self) -> Option<Duration> {
        if self.paused {
            return None;
        }
        if self.work.is_some() {
            return Some(Duration::ZERO);
        }
        let from = self.waits.max(self.counted);
        self.counted = self.clock.now().pools;
        Some(self.counted.saturating_sub(from))
    }

    fn has(&self, work: &Arc<Work>) -> bool {
        self.work.as_ref().is_some_and(|now| Arc::ptr_eq(now, work))
    }
}

/// Tries to reach the node and the pool until they answer, and reports meanwhile, also while a try hangs.
/// `None` when the miner was stopped first. It says so at once, because a try can take long to end.
pub fn connect<T>(
    shared: &Shared,
    say: &(dyn Fn(Event) + Sync),
    mut source: impl FnMut() -> Result<T, Problem>,
) -> Result<Option<T>, String> {
    let over = AtomicBool::new(false);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            report(shared, &over, true, say);
            if shared.stopped() {
                say(Event::Stopping);
            }
        });
        let _over = Over(shared, &over);
        loop {
            let reached = source();
            if shared.stopped() {
                return Ok(None);
            }
            match reached {
                Ok(source) => return Ok(Some(source)),
                Err(Problem::Wrong(message)) => return Err(message),
                Err(Problem::Away(reason) | Problem::NodeAway(reason)) => {
                    shared.change(|state| state.reason = Some(reason))
                }
            }
            let start = Instant::now();
            while start.elapsed() < RETRY {
                if shared.stopped() {
                    return Ok(None);
                }
                // Short, because nothing wakes this thread after a signal.
                sleep(Duration::from_millis(50));
            }
        }
    })
}

/// Ends the reports of [`connect`], also if a try panics.
struct Over<'a>(&'a Shared, &'a AtomicBool);

impl Drop for Over<'_> {
    fn drop(&mut self) {
        self.1.store(true, Ordering::Relaxed);
        self.0.changed.notify_all();
    }
}

/// Works until it is stopped, reaches a limit or finds a fault, and reports all of it to `say`. Returns
/// whether there was no fault.
pub fn run(
    hasher: &mut dyn Hasher,
    mut source: Source,
    nonces: &Nonces,
    settings: &Settings,
    shared: &Shared,
    say: &(dyn Fn(Event) + Sync),
) -> bool {
    let over = AtomicBool::new(false);
    source.measure_with(&shared.lock().clock);
    let pool = std::thread::scope(|scope| {
        scope.spawn(|| report(shared, &over, false, say));
        scope.spawn(|| serve_node(shared, settings, say));
        let source = scope.spawn(|| serve_source(scope, shared, source, settings, say));
        // The other threads end when this is dropped, also if the search panics.
        let done = Done(shared);
        if let Err((code, message)) = search(hasher, nonces, settings, shared) {
            shared.fail(code, message);
        }
        say(Event::Stopping);
        drop(done);
        source.join()
    });
    let mut fault = shared.lock().fault.take();
    match pool {
        Ok(None) => {}
        // Another network's node can say nothing about the log.
        Ok(Some(_)) if matches!(fault, Some((WRONG_NETWORK, _))) => {}
        // Also after a fault: a pool that hides a job could answer with an error.
        Ok(Some(record)) => match check_pool(&record) {
            Ok(warnings) => {
                for message in warnings {
                    say(Event::Warning { message });
                }
            }
            // Then nobody can say whether the log is right, and that is not the pool's fault.
            Err(Problem::NodeAway(reason)) => say(Event::Warning {
                message: format!("the pool's log was not checked at the end: {reason}"),
            }),
            Err(problem) => {
                let first = fault.take().map(|(_, message)| message + "\n");
                fault = Some(("pool_log", first.unwrap_or_default() + &problem.to_string()));
            }
        },
        Err(_) => fault = Some(("internal", "a part of the miner failed".into())),
    }
    let clean = fault.is_none();
    say(match fault {
        Some((code, message)) => Event::Error { code, message },
        None => Event::Stopped {
            hashes: shared.lock().hashes,
        },
    });
    clean
}

struct Done<'a>(&'a Shared);

impl Drop for Done<'_> {
    fn drop(&mut self) {
        self.0.change(|state| {
            state.searching = false;
            state.done = true;
        });
    }
}

/// How large the next run is. It must not take much longer than [`RUN_TIME`], nor have too many hits.
fn run_size(size: u32, chance: f64) -> u32 {
    // Not above `MAX_RUN` before it is converted, and at least 1 after it.
    let most = (HITS / chance).min(f64::from(MAX_RUN)) as u32;
    size.min(most).max(1)
}

/// The next size after a run of `size` hashes that took `took`.
fn adapted(size: u32, took: Duration) -> u32 {
    if took < RUN_TIME / 2 {
        (size * 2).min(MAX_RUN)
    } else if took > RUN_TIME * 2 {
        (size / 2).max(1)
    } else {
        size
    }
}

fn search(
    hasher: &mut dyn Hasher,
    nonces: &Nonces,
    settings: &Settings,
    shared: &Shared,
) -> Result<(), Fault> {
    let broken = |message| ("card", message);
    let mut size = FIRST_RUN;
    // While the card works.
    let mut speed = settings.speed;
    let mut counter = 0u64;
    let mut hashes = 0u64;
    let mut checked: Option<Instant> = None;
    let mut current = None;
    loop {
        let left = settings.max_hashes.map_or(u64::MAX, |most| most - hashes);
        // Before it waits for work, which may never come.
        if left == 0 {
            return Ok(());
        }
        let Some(work) = next_work(shared) else {
            return Ok(());
        };
        let same = matches!(&current, Some((old, _)) if Arc::ptr_eq(old, &work));
        if !same {
            let goal = work.goal(nonces, speed).map_err(|e| ("target", e))?;
            current = Some((work.clone(), goal));
        }
        let Some((_, goal)) = &current else {
            continue;
        };
        if checked.is_none() {
            hasher.check().map_err(broken)?;
        }
        if checked.is_none_or(|at| at.elapsed() > PROBE_TIME) {
            probe(hasher, &goal.header, counter).map_err(broken)?;
            checked = Some(Instant::now());
        }

        let limited = u32::try_from(left).unwrap_or(u32::MAX);
        let run = run_size(size, chance(&goal.target)).min(limited);
        let start = Instant::now();
        let target = goal.target.to_be_bytes();
        let found = hasher.search(&goal.header, &target, counter, run);
        let found = found.map_err(broken)?;
        let took = start.elapsed();
        counter = counter.wrapping_add(u64::from(run));
        hashes += u64::from(run);
        if run == size {
            size = adapted(size, took);
            speed = f64::from(run) / took.as_secs_f64().max(1e-6);
        }

        let mut good = Vec::new();
        for at in found {
            match hash_at(&goal.header, at).filter(|hash| *hash <= goal.target) {
                Some(hash) => good.push((nonce_at(&goal.header, at), hash <= work.target)),
                // One wrong answer can be an accident. This finds out.
                None => probe(hasher, &goal.header, counter).map_err(broken)?,
            }
        }
        let load = keep(shared, &work, good, u64::from(run));
        rest(shared, took, load);
    }
}

/// Waits until there is work and nobody has paused the miner. `None` when it has to stop.
fn next_work(shared: &Shared) -> Option<Arc<Work>> {
    let mut state = shared.lock();
    loop {
        let work = state.work.clone().filter(|_| !state.paused);
        let searching = work.is_some() && !state.stop;
        if state.searching != searching {
            state.searching = searching;
            shared.changed.notify_all();
        }
        if state.stop {
            return None;
        }
        if work.is_some() {
            return work;
        }
        state = shared.wait(state, STATUS_TIME);
    }
}

/// Hands on what a run has found. Returns the load.
fn keep(shared: &Shared, work: &Arc<Work>, found: Vec<(Hash32, bool)>, hashes: u64) -> u8 {
    let mut state = shared.lock();
    let at = state.clock.now().pools;
    let found_now = |nonce, solves| Found {
        work: work.clone(),
        nonce,
        solves,
        at,
    };
    state.hashes += hashes;
    if let Some((nonce, _)) = found.iter().find(|(_, solves)| *solves) {
        // The other hits of this run would be too late: a pool has a new tip after this one.
        state.blocks.push_back((work.clone(), *nonce));
        if work.pool.is_some() {
            state.shares.push_back(found_now(*nonce, true));
        }
        state.solved = Some(work.parent);
        // There can be newer work on the same parent.
        if state.work.as_ref().is_some_and(|w| w.parent == work.parent) {
            state.drop_work();
        }
        state.look_at_blocks();
    } else {
        let shares = found.into_iter().map(|(nonce, _)| found_now(nonce, false));
        state.shares.extend(shares);
    }
    let load = state.load;
    drop(state);
    shared.changed.notify_all();
    load
}

/// The break after a run, so that the card works `load` percent of the time.
fn pause_after(took: Duration, load: u8) -> Duration {
    let load = u32::from(load.clamp(1, 100));
    took * (100 - load) / load
}

fn rest(shared: &Shared, took: Duration, load: u8) {
    let end = Instant::now() + pause_after(took, load);
    let mut state = shared.lock();
    loop {
        let left = end.saturating_duration_since(Instant::now());
        if left.is_zero() || state.paused || state.stop {
            return;
        }
        state = shared.wait(state, left);
    }
}

/// Sends solved blocks to the miner's node, and looks for its new tips.
fn serve_node(shared: &Shared, settings: &Settings, say: &(dyn Fn(Event) + Sync)) {
    let mut looked = Instant::now();
    loop {
        let mut state = shared.lock();
        if let Some((work, nonce)) = state.blocks.pop_front() {
            drop(state);
            send_block(shared, settings, &work, &nonce, say);
            shared.lock().look_at_blocks();
            continue;
        }
        if state.done {
            return;
        }
        let left = TIP_POLL.saturating_sub(looked.elapsed());
        if !left.is_zero() {
            // A solved block ends this at once.
            drop(shared.wait(state, left));
            continue;
        }
        looked = Instant::now();
        let Some(work) = state.work.clone() else {
            continue;
        };
        drop(state);
        let info: Result<ChainInfo, _> = call(settings.node, "getchaininfo", json!({}));
        // A node that does not answer has not said that the work is old.
        if info.is_ok_and(|info| info.tip.0 != work.parent) {
            shared.change(|state| {
                if state.has(&work) {
                    state.leave(work.parent);
                }
            });
        }
    }
}

fn send_block(
    shared: &Shared,
    settings: &Settings,
    work: &Work,
    nonce: &Hash32,
    say: &(dyn Fn(Event) + Sync),
) {
    let params = json!({ "block": Hex(work.solved(nonce)) });
    let mut tries = 1;
    let sent = loop {
        let sent: Result<Submitted, _> = call(settings.node, "submitblock", &params);
        match sent.map_err(Problem::from) {
            Ok(Submitted { status }) if status != "too_early" => break Ok(status),
            Err(problem) if !matches!(problem, Problem::Away(_)) => break Err(problem),
            other if tries == BLOCK_TRIES => break other.map(|sent| sent.status),
            _ => {
                tries += 1;
                sleep(BLOCK_PAUSE);
            }
        }
    };
    let height = work.height;
    match sent {
        Ok(status) => {
            let refused = status == "invalid";
            let active = status == "active";
            shared.change(|state| {
                state.found_blocks += u64::from(active);
                if !active && status != "side_branch" && state.solved == Some(work.parent) {
                    state.solved = None;
                }
                let enough = settings.count.is_some_and(|n| state.found_blocks >= n);
                state.stop |= enough && work.pool.is_none();
            });
            say(Event::Block { height, status });
            if refused {
                let message = "your node refuses a block that it or the pool had made";
                shared.fail("block_refused", message.into());
            }
        }
        Err(problem) => {
            shared.change(|state| {
                // The next call that this node answers ends this.
                state.clock.set_away(matches!(problem, Problem::Away(_)));
                if state.solved == Some(work.parent) {
                    state.solved = None;
                }
            });
            let message = format!("your node did not get the solved block {height}: {problem}");
            say(Event::Warning { message });
        }
    }
}

/// Sends shares to the pool and gets work. Gives what the miner knows of the pool, if there is one.
fn serve_source<'scope>(
    scope: &'scope Scope<'scope, '_>,
    shared: &'scope Shared,
    mut source: Source,
    settings: &'scope Settings,
    say: &'scope (dyn Fn(Event) + Sync),
) -> Option<mining_pool::miner::Miner> {
    let refresh = match source {
        Source::Solo { .. } => SOLO_REFRESH,
        Source::Pool { .. } => POOL_REFRESH,
    };
    let code = match source {
        Source::Solo { .. } => "node",
        Source::Pool { .. } => "pool",
    };
    let mut asked: Option<Instant> = None;
    let mut wait = SHORT_WAIT;
    let mut log_check: Option<ScopedJoinHandle<()>> = None;
    let mut log_due = Instant::now();
    let mut log_waits = log_waits(settings.log_check);
    let mut confirmed = Instant::now();
    loop {
        let mut state = shared.lock();
        if let Some(share) = state.shares.pop_front() {
            let old = [state.solved, state.left].contains(&Some(share.work.parent));
            let clock = state.clock.clone();
            drop(state);
            let sent = if old && !share.solves {
                skip_share(&clock, &mut source, &share, say)
            } else {
                send_share(shared, settings, &mut source, &share, say)
            };
            if let Err(problem) = sent {
                shared.fail(code, problem.to_string());
            }
            continue;
        }
        if state.done {
            // Nothing of a pool to check if it never gave a job.
            return source.record().filter(|miner| miner.has_worked());
        }
        if state.paused || state.stop {
            drop(shared.wait(state, STATUS_TIME));
            continue;
        }
        if std::mem::take(&mut state.resumed) {
            source.paused();
            asked = None;
        }
        let due = if state.work.is_some() { refresh } else { wait };
        let left = asked.map_or(Duration::ZERO, |at| due.saturating_sub(at.elapsed()));
        if !left.is_zero() {
            drop(shared.wait(state, left));
            continue;
        }
        drop(state);

        let mut next = source.latest();
        // After the work was made, so that the card never gets any of another network.
        match on_the_network(shared, settings) {
            Ok(true) => {}
            Ok(false) => {
                let message = "your node now belongs to another network than the owner has allowed";
                shared.fail(WRONG_NETWORK, message.into());
                continue;
            }
            // Then nobody can say whose work it is.
            Err(problem) => next = next.and(Err(problem)),
        }
        asked = Some(Instant::now());
        wait = match &next {
            Ok(Some(_)) => SHORT_WAIT,
            _ => (wait * 2).min(LONG_WAIT),
        };
        match next {
            Ok(Some(work)) => {
                confirmed = Instant::now();
                let without = shared.lock().count_without_work();
                match source.works_on(&work, without) {
                    Ok(()) => shared.change(|state| state.take_work(work)),
                    Err(problem) => shared.fail(code, problem.to_string()),
                }
            }
            // What the card has now can still be good. Its node says when it is not.
            Ok(None) => shared.change(|state| {
                state.reason = Some("the pool's job is not on the tip of your node".into());
            }),
            Err(Problem::Away(reason) | Problem::NodeAway(reason)) => shared.change(|state| {
                state.reason = Some(reason);
                if confirmed.elapsed() > OLDEST_WORK {
                    state.drop_work();
                }
            }),
            Err(Problem::Wrong(reason)) => shared.fail(code, reason),
        }

        if log_check.take_if(|check| check.is_finished()).is_some() {
            log_due = Instant::now() + log_waits.next().unwrap_or(settings.log_check);
        }
        if log_check.is_none() && Instant::now() >= log_due {
            // Not before the first job: the pool may be starting, and has a node only then.
            let record = source.record().filter(|miner| miner.has_worked());
            log_check = record.map(|record| {
                scope.spawn(move || check_meanwhile(shared, &record, settings.log_wait, say))
            });
        }
    }
}

/// Whether the miner's node is on the network that the owner allows. Another program can have taken its
/// port since the start.
fn on_the_network(shared: &Shared, settings: &Settings) -> Result<bool, Problem> {
    let Some(allowed) = settings.network else {
        return Ok(true);
    };
    let clock = shared.lock().clock.clone();
    let info: Result<ChainInfo, _> = clock.ask(|| call(settings.node, "getchaininfo", json!({})));
    let info = info.map_err(Problem::of_node);
    clock.set_away(matches!(info, Err(Problem::NodeAway(_))));
    Ok(info?.genesis_id.0 == allowed)
}

/// The times between two checks of a pool's log.
fn log_waits(longest: Duration) -> impl Iterator<Item = Duration> {
    let twice = move |wait: &Duration| Some((*wait * 2).min(longest));
    std::iter::successors(Some(FIRST_LOG_CHECK.min(longest)), twice)
}

/// Checks the pool's log while the miner works. If the miner's node is away, this waits for it. A pool can
/// be away as long as it can be without a job.
fn check_meanwhile(
    shared: &Shared,
    record: &mining_pool::miner::Miner,
    longest: Duration,
    say: &(dyn Fn(Event) + Sync),
) {
    let clock = shared.lock().clock.clone();
    let mut away: Option<Duration> = None;
    let mut told = false;
    loop {
        let reason = match check_pool(record) {
            Ok(warnings) => {
                for message in warnings {
                    say(Event::Warning { message });
                }
                return;
            }
            Err(Problem::NodeAway(reason)) => {
                away = None;
                reason
            }
            Err(Problem::Away(reason)) => {
                let now = clock.now().pools;
                if now.saturating_sub(*away.get_or_insert(now)) > longest {
                    return shared.fail("pool_log", reason);
                }
                reason
            }
            Err(problem) => return shared.fail("pool_log", problem.to_string()),
        };
        if !std::mem::replace(&mut told, true) {
            let message = format!("the check of the pool's log has to wait: {reason}");
            say(Event::Warning { message });
        }
        let start = Instant::now();
        while start.elapsed() < LOG_RETRY {
            let state = shared.lock();
            if state.stop || state.done {
                // It is checked at the end.
                return;
            }
            drop(shared.wait(state, LOG_RETRY));
        }
    }
}

impl State {
    /// Takes new work, unless its block is solved or the miner was paused in the meantime.
    fn take_work(&mut self, work: Work) {
        self.reason = None;
        if self.paused || self.solved == Some(work.parent) {
            return;
        }
        // The pool often has nothing newer.
        if self
            .work
            .as_ref()
            .is_some_and(|old| old.header == work.header)
        {
            return;
        }
        // Between two blocks at one height, the pool can choose the first one again.
        self.left = self.left.filter(|left| *left != work.parent);
        self.work = Some(Arc::new(work));
        self.look_at_blocks();
    }
}

/// Leaves out a share whose block is over, because the pool would refuse it.
fn skip_share(
    clock: &Clock,
    source: &mut Source,
    share: &Found,
    say: &(dyn Fn(Event) + Sync),
) -> Result<(), Problem> {
    say(Event::Share {
        accepted: false,
        reason: Some("a new block came before it was sent".into()),
    });
    if clock.now().pools.saturating_sub(share.at) > SHARE_WAIT {
        return source.give_up_share();
    }
    Ok(())
}

/// The tip of the miner's own node. The clock stands still from now on if the node is away.
fn look_at_node(clock: &Clock, settings: &Settings) -> Option<Hash32> {
    let info: Result<ChainInfo, _> = clock.ask(|| call(settings.node, "getchaininfo", json!({})));
    clock.set_away(info.is_err());
    info.ok().map(|info| info.tip.0)
}

fn send_share(
    shared: &Shared,
    settings: &Settings,
    source: &mut Source,
    share: &Found,
    say: &(dyn Fn(Event) + Sync),
) -> Result<(), Problem> {
    let clock = shared.lock().clock.clone();
    if clock.away() {
        // Many shares can wait, and a slow pool must not hide behind a node that is back.
        look_at_node(&clock, settings);
    }
    loop {
        match source.send_share(&share.work, share.nonce)? {
            Sent::Accepted => {
                shared.change(|state| {
                    state.found_shares += 1;
                    let enough = settings.count.is_some_and(|n| state.found_shares >= n);
                    state.stop |= enough;
                });
                say(Event::Share {
                    accepted: true,
                    reason: None,
                });
                return Ok(());
            }
            Sent::Refused { reason, old } => {
                if old {
                    shared.change(|state| state.leave(share.work.parent));
                }
                say(Event::Share {
                    accepted: false,
                    reason: Some(reason),
                });
                return Ok(());
            }
            Sent::Away => {}
        }
        // The pool cannot be reached. The share counts as long as its tip is the latest.
        let tip = look_at_node(&clock, settings);
        let old = tip.is_some_and(|tip| tip != share.work.parent);
        let mut state = shared.lock();
        let ends = state.stop || state.done;
        // Each of the others could take as long, so they are left too.
        let left = if ends { state.shares.len() } else { 0 };
        state.shares.drain(..left);
        drop(state);
        for _ in 0..left + usize::from(old || ends) {
            say(Event::Share {
                accepted: false,
                reason: Some("the pool could not be reached in time".into()),
            });
        }
        if old {
            return source.give_up_share();
        }
        if ends {
            // The miner does not wait for the pool, so this says nothing about it.
            return Ok(());
        }
        sleep(TIP_POLL);
    }
}

/// Reports every few seconds, and when the miner starts to work, waits or is paused. If there is no `run`
/// yet, a stop ends the reports.
fn report(shared: &Shared, over: &AtomicBool, connecting: bool, say: &(dyn Fn(Event) + Sync)) {
    let mut last: Option<(Activity, Instant, u64)> = None;
    loop {
        let mut state = shared.lock();
        if shared.interrupted.load(Ordering::Relaxed) && !state.stop {
            state.stop = true;
            shared.changed.notify_all();
        }
        if state.done || (connecting && state.stop) || over.load(Ordering::Relaxed) {
            return;
        }
        let now = if state.paused && !state.searching {
            Some(Activity::Paused)
        } else if state.searching {
            Some(Activity::Mining)
        } else if state.without.elapsed() > UNREPORTED {
            Some(Activity::Waiting)
        } else {
            last.map(|(activity, ..)| activity)
        };
        let due = |(old, at, _): &(Activity, Instant, u64)| {
            Some(*old) != now || at.elapsed() >= STATUS_TIME
        };
        if let Some(activity) = now.filter(|_| last.as_ref().is_none_or(due)) {
            let speed = last.and_then(|(_, at, before)| {
                let new = state.hashes - before;
                (new > 0).then(|| (new as f64 / at.elapsed().as_secs_f64().max(1e-3)) as u64)
            });
            last = Some((activity, Instant::now(), state.hashes));
            let status = state.status(activity, speed);
            drop(state);
            say(status);
            continue;
        }
        // Short, because nothing wakes this thread after a signal.
        drop(shared.wait(state, Duration::from_millis(100)));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::LONGEST_WAIT;
    use core_types::u256::U256;
    use mining_pool::miner::Miner;
    use node_rpc::jsonrpc::{result, Params, RpcError, Service};
    use node_rpc::server::Server;
    use serde_json::value::RawValue;

    fn settings() -> Settings {
        Settings {
            node: ([127, 0, 0, 1], 1).into(),
            network: None,
            speed: 1.0,
            load: 100,
            most_load: 100,
            paused: false,
            count: None,
            max_hashes: None,
            log_check: LOG_CHECK,
            log_wait: LONGEST_WAIT,
        }
    }

    fn empty_work() -> Work {
        Work {
            height: 1,
            parent: [0; 32],
            target: U256::ZERO,
            block: Vec::new(),
            header: [0; 144],
            pool: None,
        }
    }

    /// The page for the owner says 1, 2, 4 minutes and so on, and at last 6 hours.
    #[test]
    fn a_log_is_checked_often_at_first() {
        let minutes: Vec<_> = log_waits(LOG_CHECK)
            .map(|wait| wait.as_secs() / 60)
            .take(11)
            .collect();
        assert_eq!(minutes, [1, 2, 4, 8, 16, 32, 64, 128, 256, 360, 360]);
    }

    #[test]
    fn the_load_stays_within_what_the_owner_allows() {
        let settings = Settings {
            load: 20,
            most_load: 37,
            ..settings()
        };
        let shared = Shared::new(&settings, Arc::new(AtomicBool::new(false)));
        assert_eq!(shared.lock().load, 20);
        for (told, load) in [(37, 37), (5, 5), (38, 37), (100, 37)] {
            shared.control(Control::Load(told));
            assert_eq!(shared.lock().load, load);
        }
    }

    #[test]
    fn runs_stay_short_and_have_few_hits() {
        // The easiest target, 2^252: one hash in 16.
        assert_eq!(run_size(FIRST_RUN, 1.0 / 16.0), 64);
        assert_eq!(run_size(FIRST_RUN, 1.0), 4);
        assert_eq!(run_size(FIRST_RUN, 1e-60), FIRST_RUN);
        assert_eq!(run_size(MAX_RUN, 0.0), MAX_RUN);
        assert_eq!(run_size(1, 1e-60), 1);

        assert_eq!(adapted(1 << 20, RUN_TIME / 4), 1 << 21);
        assert_eq!(adapted(1 << 20, RUN_TIME), 1 << 20);
        assert_eq!(adapted(1 << 20, RUN_TIME * 3), 1 << 19);
        assert_eq!(adapted(MAX_RUN, Duration::ZERO), MAX_RUN);
        assert_eq!(adapted(1, RUN_TIME * 9), 1);
    }

    /// A new block makes shares late, and so does a pool that does not take them.
    #[test]
    fn a_share_that_waited_long_counts_as_refused() {
        let work = Arc::new(empty_work());
        let seconds = Duration::from_secs;
        for (waited, own, late) in [(0, 0, 0), (1, 0, 0), (3, 0, 1), (1, 9, 0)] {
            let miner = Miner::new(([127, 0, 0, 1], 1).into(), [1; 32], 3, [0; 7]);
            let mut source = Source::Pool {
                miner: Box::new(miner),
                without: None,
            };
            let share = Found {
                work: work.clone(),
                nonce: [0; 32],
                solves: false,
                at: Duration::ZERO,
            };
            let clock = Clock::default();
            clock.pass(seconds(waited));
            // Meanwhile the thread that sends the shares waited for the miner's own node.
            clock.ask(|| clock.pass(seconds(own)));
            skip_share(&clock, &mut source, &share, &|_| ()).unwrap();
            assert_eq!(
                source.record().unwrap().late,
                late,
                "{waited} and {own} seconds"
            );
        }
    }

    /// Each second without work counts once, and none of a pause.
    #[test]
    fn time_without_work_counts_once() {
        let shared = Shared::new(&settings(), Arc::default());
        let mut state = shared.lock();
        let clock = state.clock.clone();
        let pass = |seconds| clock.pass(Duration::from_secs(seconds));
        let count = |state: &mut State| state.count_without_work().map(|time| time.as_secs());
        pass(30);
        assert_eq!(count(&mut state), Some(30));
        assert_eq!(count(&mut state), Some(0));
        pass(5);
        assert_eq!(count(&mut state), Some(5));

        // Ten seconds before a pause, and one after it.
        pass(10);
        drop(state);
        shared.control(Control::Pause);
        shared.control(Control::Pause);
        pass(20);
        assert_eq!(count(&mut shared.lock()), None);
        shared.control(Control::Resume);
        pass(1);
        let mut state = shared.lock();
        assert!(state.resumed);
        assert_eq!(count(&mut state), Some(11));

        // What the miner's node took while the card had work is no part of its next wait.
        state.work = Some(Arc::new(empty_work()));
        clock.ask(|| pass(9));
        pass(9);
        assert_eq!(count(&mut state), Some(0));
        state.drop_work();
        clock.ask(|| pass(9));
        pass(3);
        assert_eq!(count(&mut state), Some(3));
    }

    /// Nobody can give new work before the miner's node has the solved block.
    #[test]
    fn a_solved_block_on_its_way_to_the_own_node_stops_the_clock() {
        let shared = Shared::new(&settings(), Arc::default());
        let work = Arc::new(empty_work());
        shared.lock().work = Some(work.clone());
        let clock = shared.lock().clock.clone();
        let pass = || clock.pass(Duration::from_secs(10));
        keep(&shared, &work, vec![([1; 32], false)], 1);
        pass();
        assert_eq!(clock.now().pools.as_secs(), 10);
        for nonce in [[1; 32], [2; 32]] {
            keep(&shared, &work, vec![(nonce, true)], 1);
        }
        // They are sent one after the other.
        while shared.lock().blocks.pop_front().is_some() {
            pass();
            assert_eq!(clock.now().pools.as_secs(), 10);
            shared.lock().look_at_blocks();
        }
        pass();
        assert_eq!(clock.now().pools.as_secs(), 20);

        // The card already works on the next block, while its node still has not answered for this one.
        keep(&shared, &work, vec![([3; 32], true)], 1);
        pass();
        assert_eq!(clock.now().pools.as_secs(), 20);
        shared.lock().take_work(Work {
            parent: [1; 32],
            ..empty_work()
        });
        pass();
        assert_eq!(clock.now().pools.as_secs(), 30);
    }

    /// The miner stops sending a solved block, because its own node is still away. A pool that is slow just
    /// then cannot be blamed.
    #[test]
    fn a_node_that_never_took_a_block_is_still_away() {
        // Nobody listens there.
        let settings = Settings {
            node: "127.0.0.1:1".parse().unwrap(),
            ..settings()
        };
        let shared = Shared::new(&settings, Arc::default());
        let work = Arc::new(Work {
            block: vec![0; 200],
            ..empty_work()
        });
        shared.lock().work = Some(work.clone());
        keep(&shared, &work, vec![([1; 32], true)], 1);
        let clock = shared.lock().clock.clone();
        let before = clock.now().pools;
        shared.lock().blocks.pop_front().unwrap();
        send_block(&shared, &settings, &work, &[1; 32], &|_| ());
        shared.lock().look_at_blocks();
        clock.pass(Duration::from_secs(10));
        assert_eq!(clock.now().pools, before);
        clock.set_away(false);
        clock.pass(Duration::from_secs(10));
        assert!(clock.now().pools >= before + Duration::from_secs(10));
    }

    /// Many shares can wait when the miner's own node comes back. The time that a slow pool takes for them
    /// counts again.
    #[test]
    fn the_clock_runs_for_waiting_shares_when_the_node_is_back() {
        struct Tip;
        impl Service for Tip {
            fn call(&self, method: &str, _: Params<'_>) -> Result<Box<RawValue>, RpcError> {
                assert_eq!(method, "getchaininfo");
                result(&json!({ "tip": Hex([0; 32]), "genesis_id": Hex([0; 32]) }))
            }
        }
        let server = Server::bind("127.0.0.1:0".parse().unwrap()).unwrap();
        let back = server.address().unwrap();
        std::thread::spawn(move || server.serve(Arc::new(Tip)));

        // Nobody listens at the first one.
        for (node, away) in [("127.0.0.1:1".parse().unwrap(), true), (back, false)] {
            let settings = Settings { node, ..settings() };
            let shared = Shared::new(&settings, Arc::default());
            let clock = shared.lock().clock.clone();
            clock.set_away(true);
            let mut source = Source::Pool {
                miner: Box::new(Miner::new(node, [1; 32], 3, [0; 7])),
                without: None,
            };
            // It is of no pool, so nothing is sent.
            let share = Found {
                work: Arc::new(empty_work()),
                nonce: [0; 32],
                solves: false,
                at: Duration::ZERO,
            };
            assert!(send_share(&shared, &settings, &mut source, &share, &|_| ()).is_err());
            assert_eq!(clock.away(), away);
        }
    }

    /// `docs/gpu-miner.md` says how much of a slow pool a pause can hide: one question for work, which is up
    /// to three calls. `models/Blame.lean` takes 40 seconds for each.
    #[test]
    fn a_pause_hides_at_most_two_minutes() {
        let text = include_str!("../../../docs/gpu-miner.md");
        assert!(text.contains("up to three calls, so at most two minutes"));
        assert_eq!(
            3 * mining_pool::miner::ANSWER_TIME,
            Duration::from_secs(120)
        );
    }

    #[test]
    fn a_miner_that_starts_paused_does_not_wait() {
        let settings = Settings {
            paused: true,
            ..settings()
        };
        let shared = Shared::new(&settings, Arc::default());
        let clock = shared.lock().clock.clone();
        clock.pass(Duration::from_secs(10));
        assert_eq!(clock.now().pools.as_secs(), 0);
        shared.control(Control::Resume);
        clock.pass(Duration::from_secs(10));
        assert_eq!(clock.now().pools.as_secs(), 10);
    }

    #[test]
    fn the_card_rests_between_runs() {
        let ms = Duration::from_millis;
        assert_eq!(pause_after(ms(100), 100), ms(0));
        assert_eq!(pause_after(ms(100), 50), ms(100));
        assert_eq!(pause_after(ms(100), 20), ms(400));
        assert_eq!(pause_after(ms(100), 1), ms(9900));
    }
}
