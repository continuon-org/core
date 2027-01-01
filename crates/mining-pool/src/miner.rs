//! The miner's side of a pool. It checks what the pool asks it to work on.
//!
//! [`Miner::step`] is a small miner for the local test network. It gives up after a fixed number of
//! hashes, so it is of no use as a real one (`AGENTS.md` §3 item 5). `crates/gpu-miner` searches on a
//! graphics card and uses the rest: [`Miner::try_job`] and [`Miner::send_share`].

use crate::clock::{Clock, Time};
use crate::job::{read_coinbase, Checked, Work};
use crate::journal::parse;
use crate::ledger::{Entry, HeaderRest};
use crate::pool::{Accepted, ParentBlock, NOT_READY};
use crate::share::{level, nonce, share_target, tail, units, Tail, BLOCK_UNITS};
use core_types::block::pow_hash;
use core_types::codec::{block_id, Block, BlockHeader, Wire};
use core_types::u256::U256;
use core_types::weight::W_MAX;
use core_types::Hash32;
use node::rules::{blake3, sha3};
use node_rpc::client::{call, call_within, CallError};
use node_rpc::hex::Hex;
use node_rpc::jsonrpc::RpcError;
use serde::de::{DeserializeOwned, IgnoredAny};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::net::SocketAddr;
use std::time::{Duration, Instant};

/// How long a miner waits in all for jobs on its own tip: this, and half of the time it has run. On
/// the local network blocks come so fast that an honest pool's jobs are often behind for a moment.
const PATIENCE: Duration = Duration::from_secs(5);

/// With blocks as rare as on a real network, the miner has less patience: this, and so much for each block
/// that its node has got since the start. An honest pool needs a moment for each new block, and now and then
/// it is away for some minutes. Of two minutes for a block, this is a twelfth.
const PATIENCE_SLOW: Duration = Duration::from_secs(600);
const PATIENCE_BLOCK: Duration = Duration::from_secs(10);

/// A wait for a job that is longer than this is the pool's fault, also if the job is good.
const SLOW: Duration = Duration::from_secs(2);

/// How long a call to a pool can take. The program for pools on other computers waits for a while itself,
/// and only then says why there is no answer. The miner has to hear that.
pub const ANSWER_TIME: Duration = crate::proxy::WAIT.saturating_add(Duration::from_secs(10));

/// Other blocks come too fast for the pool, or somebody holds its jobs back.
pub const NOT_ON_TIP: &str =
    "the pool's jobs are too often not on the tip of your node. The pool, the line \
     to it or your computer is too slow";

/// Between two questions for a better job.
const PAUSE: Duration = Duration::from_millis(5);

/// How many shares a pool can refuse as too late: this many, and one in five of all. With rare blocks it is
/// the part of the time that [`PATIENCE_SLOW`] and [`PATIENCE_BLOCK`] allow, if that is less. A pool that
/// waits for the next block with its answers, to refuse more, loses its miners.
const LATE: usize = 5;
const LATE_PART: usize = 5;

/// How many of these can be for a share that was not late as far as the miner can see: this many, and
/// one in 20 of all. A block reaches the pool's node before the miner's now and then, and of two blocks
/// at the same height the one that the pool did not choose can win.
const DOUBTFUL: usize = 1;
const DOUBTFUL_PART: usize = 20;

/// Seconds that a job's time can be ahead of the miner's node. All nodes refuse 900.
const AHEAD: u64 = 60;

/// Hashes for one share. The test network needs 15 for a whole block.
const TRIES: u64 = 100_000;

#[derive(Deserialize)]
struct ChainInfo {
    height: u64,
    tip: Hex<Hash32>,
}

#[derive(Deserialize)]
struct BlockAt {
    block: Hex<Vec<u8>>,
}

/// Whether a block says that it is a job of this log. Anybody can write that into a block.
fn names(block: &Block, log: &Hash32) -> bool {
    let coinbase = block.txs.as_slice().first();
    let coinbase = coinbase.and_then(|tx| read_coinbase(tx.base()));
    coinbase.is_some_and(|(_, mark)| mark.log == *log)
}

#[derive(Deserialize)]
struct Template {
    block: Hex<Vec<u8>>,
}

#[derive(Deserialize)]
struct CheckedBlock {
    valid: bool,
}

#[derive(Deserialize)]
struct Submitted {
    status: String,
}

fn send(node: SocketAddr, block: &Block) -> Result<(), String> {
    let params = json!({ "block": Hex(block.encode()) });
    let sent = call(node, "submitblock", params);
    let Submitted { status } = sent.map_err(|e| e.to_string())?;
    // Another block can have come first.
    if ["active", "side_branch"].contains(&status.as_str()) {
        return Ok(());
    }
    Err(format!("your node did not take a solved block: {status}"))
}

/// No longer block is valid, and the miner's node would not even read it.
fn fits(block: &[u8]) -> Result<(), Problem> {
    if block.len() as u64 > W_MAX {
        return Err("the pool's block is too large".into());
    }
    Ok(())
}

/// Why there is no job.
#[derive(Debug)]
pub enum Problem {
    /// The pool cannot be used now. That can pass.
    Away(String),
    /// The miner's own node cannot be used now. That can pass, and is not the pool's fault.
    NodeAway(String),
    /// Something is wrong with the pool or with the miner's node.
    Wrong(String),
}

impl std::fmt::Display for Problem {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (Problem::Away(reason) | Problem::NodeAway(reason) | Problem::Wrong(reason)) = self;
        f.write_str(reason)
    }
}

/// Whether the same call can succeed later.
fn passes(e: &CallError) -> bool {
    match e {
        CallError::Connection(_) => true,
        CallError::Refused { code, .. } => {
            [NOT_READY, RpcError::INTERNAL, RpcError::TOO_EARLY].contains(code)
        }
    }
}

impl From<CallError> for Problem {
    fn from(e: CallError) -> Self {
        if passes(&e) {
            Problem::Away(e.to_string())
        } else {
            Problem::Wrong(e.to_string())
        }
    }
}

impl std::error::Error for Problem {}

impl Problem {
    /// After a call to the miner's own node that has nothing from the pool in it.
    pub fn of_node(e: CallError) -> Self {
        match Problem::from(e) {
            Problem::Away(reason) => Problem::NodeAway(format!("your node: {reason}")),
            wrong => wrong,
        }
    }
}

impl From<&str> for Problem {
    fn from(reason: &str) -> Self {
        Problem::Wrong(reason.to_owned())
    }
}

/// A job that passed all checks.
#[derive(Clone)]
pub struct Job {
    pub work: Work,
    pub checked: Checked,
    /// The whole block, if the miner has a node.
    pub block: Option<Block>,
}

impl Job {
    /// The header with this nonce, and whether it solves the block.
    pub fn solved_by(&self, nonce: Hash32) -> (BlockHeader, bool) {
        let mut header = self.checked.header.clone();
        header.nonce = nonce;
        let hash = pow_hash(&sha3, &blake3, &header);
        let solves = U256::from_be_bytes(&hash) <= self.checked.target;
        (header, solves)
    }
}

/// A share that the pool refused, although it seems that it was not too late.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refused {
    share: (u32, Tail),
    /// The miner's node still had the same tip.
    early: bool,
    /// The block that it solved.
    pub block: Option<Hash32>,
    /// Its job counts less than one block's worth of work. Then its block can pay the operator alone,
    /// for no work or for one share.
    new: bool,
}

#[derive(Clone)]
pub struct Miner {
    pub pool: SocketAddr,
    /// The miner's own node. If it is set, the miner works only on blocks that this node would take
    /// next, and sends it each one that it solves. So a pool cannot keep them out of the chain.
    pub node: Option<SocketAddr>,
    pub payee: Hash32,
    /// The level to work at, if the target allows it. A lower one gives fewer and larger shares.
    pub level: u8,
    /// Different for each machine that works for the same payee.
    pub machine: [u8; 7],
    /// How long a call to the pool can take.
    pub answer_time: Duration,
    /// Measures the waiting. Whoever pauses the miner has to stop it.
    pub clock: Clock,
    /// The block that the last job was on.
    pub parent: Hash32,
    counter: u64,
    /// The log that the first job names. All others must name the same one.
    log: Option<Hash32>,
    /// A tip that the miner's node keeps, although this other block was the parent of a job.
    kept: Option<(Hash32, Hash32)>,
    /// The last job that the miner's node accepted.
    good: Option<(HeaderRest, Block)>,
    started: Option<Time>,
    /// The highest block of the miner's node, and how many have come since the start. Those that came
    /// while the clock stood still are left out.
    height: Option<u64>,
    blocks: u32,
    /// How often the clock had stopped when `height` was right.
    stops: u32,
    /// Until when the time without a job on the tip is counted, if there is none now.
    without: Option<Time>,
    /// The time without a job on the tip, and all other time that the pool took to answer.
    idle: Duration,
    answers: Duration,
    /// How much of `idle` came before the last job.
    before: Duration,
    /// Shares that were sent, and those that the pool called too late.
    pub sent: usize,
    pub late: usize,
    refused: Vec<Refused>,
    /// What the pool asked for and accepted. [`Miner::check_log`] looks for it.
    jobs: BTreeSet<(u32, HeaderRest)>,
    shares: BTreeSet<(u32, Tail)>,
}

impl Miner {
    pub fn new(pool: SocketAddr, payee: Hash32, level: u8, machine: [u8; 7]) -> Self {
        Miner {
            pool,
            node: None,
            payee,
            level,
            machine,
            answer_time: ANSWER_TIME,
            clock: Clock::default(),
            parent: [0; 32],
            counter: 0,
            log: None,
            kept: None,
            good: None,
            started: None,
            height: None,
            blocks: 0,
            stops: 0,
            without: None,
            idle: Duration::ZERO,
            answers: Duration::ZERO,
            before: Duration::ZERO,
            sent: 0,
            late: 0,
            refused: Vec::new(),
            jobs: BTreeSet::new(),
            shares: BTreeSet::new(),
        }
    }

    /// The pool's latest job.
    pub fn work(&self) -> Result<Work, CallError> {
        let params = json!({ "locking_digest": Hex(self.payee) });
        self.ask_pool("getwork", params)
    }

    /// Gets a job, finds one share for it and sends it. If the share solves the block, the miner's
    /// own node gets the block at the same time, whatever the pool does.
    pub fn step(&mut self) -> Result<Accepted, String> {
        let job = self.job()?;
        let found = self.search(&job.checked.header, &job.checked.target);
        let nonce = found.ok_or("the target is too hard for this test miner")?;
        self.works_on(&job);
        let (header, solves) = job.solved_by(nonce);
        let own = self.node.zip(job.block.clone()).filter(|_| solves);
        let late = self.late;
        let (sent, accepted) = std::thread::scope(|scope| {
            let sent = own.map(|(node, mut block)| {
                block.header = header;
                scope.spawn(move || send(node, &block))
            });
            let accepted = self.send_share(&job, nonce).map_err(|e| e.to_string());
            let failed = |_| Err("your node did not get a solved block".to_owned());
            let sent = sent.map_or(Ok(()), |sent| sent.join().unwrap_or_else(failed));
            (sent, accepted)
        });
        if sent.is_err() {
            // This is the problem, and not that the share was late.
            self.late = late;
        }
        if self.late > late {
            self.refused_as_late(&job, nonce)
                .map_err(|e| e.to_string())?;
        }
        sent?;
        accepted
    }

    /// Remembers a job for [`Miner::check_log`]. To call before the search for it.
    pub fn works_on(&mut self, job: &Job) {
        // A pool could give out two jobs under one number, so both are kept.
        self.jobs.insert((job.work.job, job.work.header.0));
    }

    /// Sends a share to the pool, and only there.
    pub fn send_share(&mut self, job: &Job, nonce: Hash32) -> Result<Accepted, CallError> {
        let params = json!({
            "job": job.work.job,
            "locking_digest": Hex(self.payee),
            "nonce": Hex(nonce),
        });
        let asked = Instant::now();
        let accepted = self.ask_pool("submitshare", params);
        self.answers += asked.elapsed();
        let share = (job.work.job, std::array::from_fn(|i| nonce[16 + i]));
        if let Err(e) = &accepted {
            if job.solved_by(nonce).1 {
                self.remember_refused(job, nonce, false);
            }
            if passes(e) {
                // Nobody knows what became of it. It can be sent again: a pool that has it says so.
                return accepted;
            }
            self.late += usize::from(e.to_string().contains("out of date"));
        } else {
            self.shares.insert(share);
        }
        self.sent += 1;
        accepted
    }

    /// Whether the refusal looks right from here. To call when the pool has just refused a share as too
    /// late. Without a node, nobody can say no.
    pub fn refused_as_late(&mut self, job: &Job, nonce: Hash32) -> Result<bool, Problem> {
        if let Some(node) = self.node {
            if self.node_info(node)?.tip.0 == job.checked.header.prev_hash {
                self.remember_refused(job, nonce, true);
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Once for each share, also if it is sent again.
    fn remember_refused(&mut self, job: &Job, nonce: Hash32, early: bool) {
        let share = (job.work.job, std::array::from_fn(|i| nonce[16 + i]));
        if let Some(refused) = self.refused.iter_mut().find(|r| r.share == share) {
            refused.early |= early;
            return;
        }
        let (header, solves) = job.solved_by(nonce);
        self.refused.push(Refused {
            share,
            early,
            block: solves.then(|| block_id(&sha3, &header)),
            new: false,
        });
    }

    /// Whether the pool refused so many shares as too late that it is no accident.
    pub fn too_many_late(&self) -> bool {
        let run = self.run();
        let part = self
            .rare_blocks()
            .map_or(1.0, |most| most.as_secs_f64() / run.as_secs_f64().max(1.0));
        self.late > LATE + (self.sent / LATE_PART).min((self.sent as f64 * part) as usize)
    }

    fn run(&self) -> Duration {
        let now = self.clock.now();
        let started = self.started.unwrap_or(now);
        now.run.saturating_sub(started.run)
    }

    /// How long the miner can be without a job on the tip.
    fn patience(&self) -> Duration {
        let most = PATIENCE + self.run() / 2;
        self.rare_blocks().map_or(most, |rare| most.min(rare))
    }

    /// The same for a network with rare blocks. Only the miner's own node can say how rare they are. A pool
    /// could name any number.
    fn rare_blocks(&self) -> Option<Duration> {
        self.node?;
        Some(PATIENCE_SLOW + PATIENCE_BLOCK.saturating_mul(self.blocks))
    }

    /// How long this miner has waited for the pool. Not a fault by itself: a real miner goes on
    /// working while an answer is on its way.
    pub fn waited(&self) -> Duration {
        self.idle + self.answers
    }

    /// A job to work on. The miner asks again for a while if there is none on the tip of its node.
    fn job(&mut self) -> Result<Job, String> {
        self.started.get_or_insert(self.clock.now());
        loop {
            if let Some(job) = self.try_job().map_err(|e| e.to_string())? {
                return Ok(job);
            }
            std::thread::sleep(PAUSE);
        }
    }

    /// Asks the pool once for a job. With a node, it is one whose block this node would take next.
    /// `None` if the pool's job is on another block than the tip.
    ///
    /// All time without a job counts from the pool's first answer on, also when the pool cannot be
    /// reached. Too much of it is an error: a pool could otherwise waste the miner's time by not
    /// answering, instead of with old jobs.
    pub fn try_job(&mut self) -> Result<Option<Job>, Problem> {
        let (asked, answers) = (self.clock.now(), self.answers);
        let mut job = self.ask_job();
        if let (Err(Problem::Away(_)), Some(node), true) = (&job, self.node, self.clock.away()) {
            // The pool failed first, so nobody has looked whether the node is back.
            if let Err(e) = self.node_info(node) {
                job = Err(e);
            }
        }
        let from = self.without.take().unwrap_or(asked);
        if matches!(job, Ok(Some(_)) | Err(Problem::NodeAway(_))) {
            // The rest is a fault only if the card had no work meanwhile: see [`Miner::had_no_work`].
            self.idle += asked.pools.saturating_sub(from.pools);
            return job;
        }
        if self.started.is_none() {
            return job;
        }
        // All of it, also the answers.
        self.answers = answers;
        let now = self.clock.now();
        self.idle += now.pools.saturating_sub(from.pools);
        self.without = Some(now);
        if matches!(job, Err(Problem::Wrong(_))) {
            return job;
        }
        if self.idle > self.patience() {
            return Err(match job {
                Err(e) => Problem::Wrong(format!("the pool was away for too long: {e}")),
                Ok(_) => NOT_ON_TIP.into(),
            });
        }
        job
    }

    /// To call with each new job by a miner that works on while an answer is on its way: how long it had
    /// no work before this job, in [`Time::pools`]. A pool can also cause that by a slow answer with a good job. Too much of
    /// it is an error, but short waits come with every new block and do not count.
    pub fn had_no_work(&mut self, time: Duration) -> Result<(), Problem> {
        let now = self.clock.now();
        let started = self.started.unwrap_or(now);
        // Before its first answer, the pool may still have been starting.
        let time = time.min(now.pools.saturating_sub(started.pools));
        let counted = self.idle.saturating_sub(self.before);
        if time > SLOW {
            self.idle += time.saturating_sub(counted);
        }
        self.before = self.idle;
        if self.idle > self.patience() {
            return Err("the pool too often leaves this miner without work. The line to it or your computer can \
                        also be too slow"
                .into());
        }
        Ok(())
    }

    /// Whether the pool has answered yet.
    pub fn has_begun(&self) -> bool {
        self.started.is_some()
    }

    /// Whether it has worked for the pool, so that there is something to look for in the log.
    pub fn has_worked(&self) -> bool {
        !self.jobs.is_empty()
    }

    /// Asks the pool. Until the call ends, nobody looks at the limits for a pool, so it has to end soon.
    fn ask_pool<T: DeserializeOwned>(&self, method: &str, params: Value) -> Result<T, CallError> {
        call_within(self.pool, method, params, self.answer_time)
    }

    /// Asks the miner's own node.
    fn ask_node<T: DeserializeOwned>(
        &mut self,
        node: SocketAddr,
        method: &str,
        params: Value,
    ) -> Result<T, Problem> {
        let answer = self.clock.ask(|| call(node, method, params));
        let answer = answer.map_err(Problem::of_node);
        self.clock
            .set_away(matches!(answer, Err(Problem::NodeAway(_))));
        answer
    }

    /// Like [`Miner::ask_node`], with a block that the pool chose. That can be why the node fails or takes
    /// long, so it is the node's fault only if the node does not answer other calls either.
    fn show_node<T: DeserializeOwned>(
        &mut self,
        node: SocketAddr,
        method: &str,
        params: Value,
    ) -> Result<T, Problem> {
        match call(node, method, params).map_err(Problem::from) {
            Err(Problem::Away(reason)) => {
                self.node_info(node)?;
                let reason = format!("your node did not check the pool's block: {reason}");
                Err(Problem::Away(reason))
            }
            answer => answer,
        }
    }

    fn node_info(&mut self, node: SocketAddr) -> Result<ChainInfo, Problem> {
        let info: ChainInfo = self.ask_node(node, "getchaininfo", json!({}))?;
        let stops = self.clock.stops();
        if std::mem::replace(&mut self.stops, stops) != stops {
            self.height = None;
        }
        let height = self.height.map_or(info.height, |h| h.max(info.height));
        let new = height - self.height.unwrap_or(height);
        self.blocks = self
            .blocks
            .saturating_add(new.try_into().unwrap_or(u32::MAX));
        self.height = Some(height);
        Ok(info)
    }

    fn ask_job(&mut self) -> Result<Option<Job>, Problem> {
        let (asked, start) = (Instant::now(), self.clock.now());
        let work = self.work()?;
        self.answers += asked.elapsed();
        self.started.get_or_insert(start);
        let checked = work
            .check()
            .map_err(|e| Problem::Wrong(format!("the pool's job is wrong: {e}")))?;
        // The pool writes this into each job, so another one later could make its own blocks look
        // like those of somebody else.
        let log = *self.log.get_or_insert(checked.mark.log);
        if log != checked.mark.log {
            return Err("the pool's job is for another log than the first one".into());
        }
        self.parent = checked.header.prev_hash;
        let mut block = None;
        if let Some(node) = self.node {
            block = self.accepted_by(node, &work, &checked)?;
            if block.is_none() {
                return Ok(None);
            }
        }
        Ok(Some(Job {
            work,
            checked,
            block,
        }))
    }

    /// The job's whole block, if the miner's node would take it next. `None` if it is on another
    /// block than the node's tip, or if the pool has a newer job. The node checks what the header
    /// does not show: the difficulty, the transactions and the reward.
    fn accepted_by(
        &mut self,
        node: SocketAddr,
        work: &Work,
        job: &Checked,
    ) -> Result<Option<Block>, Problem> {
        if !self.follow(node, work)? {
            return Ok(None);
        }
        if let Some((_, block)) = self.good.as_ref().filter(|good| good.0 == work.header.0) {
            return Ok(Some(block.clone()));
        }
        let params = json!({ "job": work.job });
        let asked = Instant::now();
        let whole: Option<Hex<Vec<u8>>> = self.ask_pool("getworkblock", params)?;
        self.answers += asked.elapsed();
        let Some(whole) = whole else {
            return Ok(None);
        };
        fits(&whole.0)?;
        if whole.0.get(32..144) != Some(&work.header.0[..]) {
            return Err("the pool's block is not the one of its job".into());
        }
        let block = Block::decode(&whole.0).map_err(|_| "the pool's block does not decode")?;
        let params = json!({ "locking_digest": Hex(self.payee) });
        let own: Template = self.ask_node(node, "getblocktemplate", params)?;
        let own = Block::decode(&own.block.0).map_err(|_| "your node's block does not decode")?;
        // A node takes blocks up to 15 minutes ahead of its clock, but an honest pool has no reason to be.
        if job.header.timestamp.get() > own.header.timestamp.get().saturating_add(AHEAD) {
            return Err("the time of the pool's job is ahead of your node's".into());
        }
        let params = json!({ "block": whole });
        let checked: CheckedBlock = self.show_node(node, "checktemplate", params)?;
        if !checked.valid {
            if self.node_info(node)?.tip.0 != self.parent {
                return Ok(None);
            }
            return Err("your node refuses the block of the pool's job".into());
        }
        self.good = Some((work.header.0, block.clone()));
        Ok(Some(block))
    }

    /// Whether the miner's node has the parent of a job as its tip. If it has another block at the same
    /// height, it now takes the pool's choice, because the miners who wait for the end of a tie may be
    /// the only ones who can end it. More work always wins, whatever the pool says.
    ///
    /// Both must also follow the same block. Then they have the same difficulty, and a pool cannot fill
    /// the disk of the miner's node with blocks of little work.
    ///
    /// The miner leaves a block of the pool only for another one of the pool. An operator who also mines
    /// alone could otherwise have the miners work against their own blocks. The pool names the job of
    /// that other block, and [`Miner::check_log`] looks for it.
    fn follow(&mut self, node: SocketAddr, work: &Work) -> Result<bool, Problem> {
        let info = self.node_info(node)?;
        if info.tip.0 == self.parent {
            return Ok(true);
        }
        let tied = (info.tip.0, self.parent);
        if info.height.checked_add(1) != Some(work.height) || self.kept == Some(tied) {
            return Ok(false);
        }
        let asked = Instant::now();
        let params = json!({ "job": work.job });
        let parent: Option<ParentBlock> = self.ask_pool("getparentblock", params)?;
        self.answers += asked.elapsed();
        let Some(ParentBlock { block: parent, job }) = parent else {
            return Ok(false);
        };
        fits(&parent.0)?;
        let block = Block::decode(&parent.0).map_err(|_| "the pool's block does not decode")?;
        if block_id(&sha3, &block.header) != self.parent {
            return Err("the pool's block is not the one before its job".into());
        }
        let params = json!({ "height": info.height });
        let own: Option<BlockAt> = self.ask_node(node, "getblock", params)?;
        let own = own.map(|own| Block::decode(&own.block.0)).transpose();
        let own = own.map_err(|_| "your node's block does not decode")?;
        // The node can have moved on in the meantime.
        let own = own.filter(|own| block_id(&sha3, &own.header) == info.tip.0);
        let Some(own) = own else {
            return Ok(false);
        };
        let pools = job.is_none() && self.log.is_none_or(|log| names(&own, &log));
        if own.header.prev_hash != block.header.prev_hash || pools {
            self.kept = Some(tied);
            return Ok(false);
        }
        let params = json!({ "block": parent, "prefer": true });
        let Submitted { status } = self.show_node(node, "submitblock", params)?;
        if status == "invalid" {
            return Err("your node refuses the block before the pool's job".into());
        }
        // The clock of the miner's node is behind. It may take the block later.
        if status == "too_early" {
            return Ok(false);
        }
        if self.node_info(node)?.tip.0 != self.parent {
            self.kept = Some(tied);
            return Ok(false);
        }
        let rest = parent.0.get(32..144).and_then(|rest| rest.try_into().ok());
        self.jobs.extend(job.zip(rest));
        Ok(true)
    }

    /// Whether the pool refused more shares without a visible reason than it can by accident. `refused` are
    /// those that its log does not have either. Returns their number, and the complaint.
    pub fn judge(&self, refused: &[Refused]) -> Result<(usize, Option<String>), Problem> {
        let mut doubtful = 0;
        let mut complaint = None;
        for share in refused {
            let block = share.block.as_ref();
            let paid = block.map(|block| self.in_chain(block)).transpose()?;
            let paid = paid.unwrap_or(false);
            doubtful += usize::from(paid || share.early);
            if paid && share.new {
                complaint = Some(
                    "The pool refused a share as out of date, but its block is in the chain. The pool \
                     had less than one block's worth of work, so this block can pay the operator alone."
                        .into(),
                );
            }
        }
        if doubtful > DOUBTFUL + self.sent / DOUBTFUL_PART {
            complaint.get_or_insert(format!(
                "The pool refused {doubtful} share(s) as out of date, but your node still had the same \
                 tip, or their blocks are in the chain. That is too often for an accident."
            ));
        }
        Ok((doubtful, complaint))
    }

    /// Whether a block is in the chain of the miner's own node. Without a node, nobody can say no.
    fn in_chain(&self, block: &Hash32) -> Result<bool, Problem> {
        let Some(node) = self.node else {
            return Ok(true);
        };
        let params = json!({ "block_id": Hex(*block) });
        let work: Option<IgnoredAny> =
            call(node, "getworkabove", params).map_err(Problem::of_node)?;
        Ok(work.is_some())
    }

    /// Whether the pool's log has every job that this miner worked on, and every share that was
    /// accepted. Only a miner can know this: a pool that hides a job hides what its block pays.
    /// Gives the refused shares that are not in the log.
    pub fn check_log(&self, log: &str) -> Result<Vec<Refused>, String> {
        if log.is_empty() {
            return Err("the pool's log is empty".into());
        }
        let (mut jobs, mut shares) = (self.jobs.clone(), self.shares.clone());
        let mut refused = self.refused.clone();
        let (mut number, mut payees) = (0, Vec::new());
        // How many shares it takes until they are worth one block.
        let (mut count, mut work, mut enough) = (0, 0u64, usize::MAX);
        for line in log.lines() {
            match parse(line).map_err(|e| format!("the pool's log: {e}"))? {
                Entry::Miner(payee) => payees.push(payee.0),
                Entry::Job {
                    header,
                    shares: counted,
                    ..
                } => {
                    jobs.remove(&(number, header.0));
                    let of_job = refused.iter_mut().filter(|r| r.share.0 == number);
                    of_job.for_each(|r| r.new = counted < enough);
                    number += 1;
                }
                Entry::Share(job, miner, tail) => {
                    count += 1;
                    work = work.saturating_add(units(level(&tail.0).min(32)));
                    if work >= BLOCK_UNITS {
                        enough = enough.min(count);
                    }
                    if payees.get(miner as usize) == Some(&self.payee) {
                        shares.remove(&(job, tail.0));
                        refused.retain(|r| r.share != (job, tail.0));
                    }
                }
                Entry::Pool { .. } | Entry::Block { .. } => {}
            }
        }
        if jobs.is_empty() && shares.is_empty() {
            return Ok(refused);
        }
        let (jobs, shares) = (jobs.len(), shares.len());
        Err(format!(
            "the pool's log lacks {jobs} job(s) and {shares} share(s) of this miner"
        ))
    }

    /// The next nonce that is good enough at this miner's level.
    pub fn search(&mut self, header: &BlockHeader, target: &U256) -> Option<Hash32> {
        let mut levels = (0..=self.level).rev();
        let (level, goal) = levels.find_map(|n| Some((n, share_target(target, n)?)))?;
        let mut header = header.clone();
        for _ in 0..TRIES {
            header.nonce = nonce(&self.payee, &tail(level, self.machine, self.counter));
            self.counter += 1;
            if U256::from_be_bytes(&pow_hash(&sha3, &blake3, &header)) <= goal {
                return Some(header.nonce);
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What passes by itself is no fault of the node: a block whose time has not come, or a full disk.
    #[test]
    fn which_refusals_pass() {
        let is_away = |code| {
            let message = String::new();
            let problem = Problem::from(CallError::Refused { code, message });
            matches!(problem, Problem::Away(_))
        };
        assert!(is_away(RpcError::TOO_EARLY) && is_away(RpcError::INTERNAL) && is_away(NOT_READY));
        assert!(!is_away(RpcError::TRANSACTION_REFUSED) && !is_away(-1));
    }

    /// Nobody listens at port 1. A pool that is away uses up the miner's patience, but not while the
    /// miner is paused.
    #[test]
    fn time_without_a_pool_counts_unless_the_miner_is_paused() {
        let mut miner = Miner::new(([127, 0, 0, 1], 1).into(), [1; 32], 3, [0; 7]);
        let away = |miner: &mut Miner| matches!(miner.try_job(), Err(Problem::Away(_)));
        // It may still be starting.
        assert!(away(&mut miner) && miner.idle.is_zero());

        let pass = |miner: &Miner, seconds| miner.clock.pass(Duration::from_secs(seconds));
        miner.started = Some(miner.clock.now());
        pass(&miner, 6);
        miner.without = Some(miner.clock.now());
        pass(&miner, 14);
        assert!(away(&mut miner), "14 of 20 seconds: 15 are allowed");
        assert!(miner.idle >= Duration::from_secs(14));
        // Ten more are no fault while the miner is paused.
        miner.clock.pause(true);
        pass(&miner, 10);
        miner.clock.pause(false);
        assert!(away(&mut miner));
        pass(&miner, 4);
        assert!(matches!(miner.try_job(), Err(Problem::Wrong(_))));
    }

    /// Nobody listens at either port. When the own node was away and the pool fails first, the miner looks
    /// whether the node is back.
    #[test]
    fn a_pool_that_is_away_too_is_not_blamed_while_the_own_node_is_away() {
        let mut miner = Miner::new(([127, 0, 0, 1], 1).into(), [1; 32], 3, [0; 7]);
        miner.node = Some(([127, 0, 0, 1], 1).into());
        miner.started = Some(miner.clock.now());
        assert!(matches!(miner.try_job(), Err(Problem::Away(_))));
        let node = miner.node.unwrap();
        assert!(miner.node_info(node).is_err() && miner.clock.away());
        for _ in 0..3 {
            miner.clock.pass(Duration::from_secs(60));
            assert!(matches!(miner.try_job(), Err(Problem::NodeAway(_))));
        }
        assert!(miner.idle < Duration::from_secs(1));
    }

    /// The card waits, and the job is good when it comes.
    #[test]
    fn long_waits_for_good_jobs_count() {
        let seconds = Duration::from_secs;
        let mut miner = Miner::new(([127, 0, 0, 1], 1).into(), [1; 32], 3, [0; 7]);
        // Before the pool's first answer.
        miner.clock.pass(seconds(30));
        assert!(miner.had_no_work(seconds(30)).is_ok());
        assert_eq!(miner.idle, Duration::ZERO);

        miner.started = Some(miner.clock.now());
        miner.clock.pass(seconds(20));
        // At every new block.
        assert!((0..100).all(|_| miner.had_no_work(seconds(1)).is_ok()));
        assert_eq!(miner.idle, Duration::ZERO);

        assert!(miner.had_no_work(seconds(9)).is_ok(), "15 are allowed");
        // This part was counted while there was no job at all.
        miner.idle += seconds(3);
        assert!(miner.had_no_work(seconds(4)).is_ok());
        assert_eq!(miner.idle, seconds(13));
        assert!(miner.had_no_work(seconds(4)).is_err());
    }

    /// A run of two hours with 60 blocks: 10 minutes and 10 seconds for each make 20, a sixth of the
    /// time. The limits for the local network allow an hour, and a fifth of the shares.
    #[test]
    fn rare_blocks_need_less_patience() {
        let (seconds, nobody) = (Duration::from_secs, SocketAddr::from(([127, 0, 0, 1], 1)));
        let mut miner = Miner::new(nobody, [1; 32], 3, [0; 7]);
        (miner.started, miner.blocks) = (Some(miner.clock.now()), 60);
        miner.clock.pass(seconds(7_200));
        let limits = |miner: &Miner, idle, late| {
            let mut miner = miner.clone();
            (miner.sent, miner.late, miner.idle) = (1_000, late, seconds(idle));
            let patient = miner.had_no_work(Duration::ZERO).is_ok();
            // The pool is away, and that is a fault only when it has been too long.
            let away = matches!(miner.try_job(), Err(Problem::Away(_)));
            assert_eq!(away, patient, "{idle} seconds");
            (patient, !miner.too_many_late())
        };
        // Without a node, nobody says how many blocks there were.
        assert_eq!(limits(&miner, 3_604, 205), (true, true));
        assert_eq!(limits(&miner, 3_700, 206), (false, false));

        miner.node = Some(nobody);
        assert_eq!(limits(&miner, 1_199, 171), (true, true));
        assert_eq!(limits(&miner, 1_202, 172), (false, false));

        // Many blocks never allow more than before.
        miner.blocks = 10_000;
        assert_eq!(limits(&miner, 3_604, 205), (true, true));
        assert_eq!(limits(&miner, 3_700, 206), (false, false));
        // Nor does a short run.
        (miner.started, miner.blocks) = (Some(miner.clock.now()), 0);
        miner.clock.pass(seconds(20));
        assert_eq!(limits(&miner, 14, 205), (true, true));
        assert_eq!(limits(&miner, 16, 206), (false, false));
    }

    /// A node whose height is what the test says.
    struct At(std::sync::atomic::AtomicU64);

    impl node_rpc::jsonrpc::Service for At {
        fn call(
            &self,
            _: &str,
            _: node_rpc::jsonrpc::Params<'_>,
        ) -> Result<Box<serde_json::value::RawValue>, RpcError> {
            let height = self.0.load(std::sync::atomic::Ordering::SeqCst);
            node_rpc::jsonrpc::result(&json!({ "height": height, "tip": Hex([0u8; 32]) }))
        }
    }

    #[test]
    fn the_own_node_says_how_many_blocks_have_come() {
        let server = node_rpc::server::Server::bind(([127, 0, 0, 1], 0).into()).unwrap();
        let node = server.address().unwrap();
        let at = std::sync::Arc::new(At(0.into()));
        let service = at.clone();
        std::thread::spawn(move || server.serve(service));
        let mut miner = Miner::new(node, [1; 32], 3, [0; 7]);
        let mut blocks = |height, stop: Option<fn(&Clock, bool)>| {
            at.0.store(height, std::sync::atomic::Ordering::SeqCst);
            if let Some(stop) = stop {
                stop(&miner.clock, true);
                stop(&miner.clock, false);
            }
            miner.node_info(node).unwrap();
            miner.blocks
        };
        assert_eq!(blocks(1_000, None), 0, "those before the start");
        assert_eq!(blocks(1_003, None), 3);
        // A reorganization brings no new ones until the chain is longer than before.
        assert_eq!(blocks(1_001, None), 3);
        assert_eq!(blocks(1_004, None), 4);
        assert_eq!(blocks(1_050, Some(Clock::pause)), 4, "those of a pause");
        assert_eq!(blocks(1_060, Some(Clock::set_away)), 4, "the node was away");
        assert_eq!(blocks(1_061, None), 5);
        // A call that was under way when the pause began ends in it. Then the pause goes on.
        miner.clock.pause(true);
        miner.node_info(node).unwrap();
        at.0.store(2_000, std::sync::atomic::Ordering::SeqCst);
        miner.clock.pause(false);
        miner.node_info(node).unwrap();
        assert_eq!(miner.blocks, 5, "those of the rest of the pause");
    }
}
