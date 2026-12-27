//! The miner's side of a pool. It checks what the pool asks it to work on.
//!
//! [`Miner::step`] is a small miner for the local test network. It gives up after a fixed number of
//! hashes, so it is of no use as a real one (`AGENTS.md` §3 item 5). `crates/gpu-miner` searches on a
//! graphics card and uses the rest: [`Miner::try_job`] and [`Miner::send_share`].

use crate::job::{read_coinbase, Checked, Work};
use crate::journal::parse;
use crate::ledger::{Entry, HeaderRest};
use crate::pool::{Accepted, ParentBlock, NOT_READY};
use crate::share::{hashes, level, nonce, share_target, tail, work, Tail};
use core_types::asert::expand;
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

/// A wait for a job that is longer than this is the pool's fault, also if the job is good.
const SLOW: Duration = Duration::from_secs(2);

/// How long a call to a pool can take. The program for pools on other computers waits for a while itself,
/// and only then says why there is no answer. The miner has to hear that.
pub const ANSWER_TIME: Duration = crate::proxy::WAIT.saturating_add(Duration::from_secs(10));

/// Other blocks come too fast for the pool, or somebody holds its jobs back.
pub const NOT_ON_TIP: &str = "the pool's jobs are too often not on the tip of your node";

/// Between two questions for a better job.
const PAUSE: Duration = Duration::from_millis(5);

/// How many shares a pool can refuse as too late: this many, and one in five of all. A pool that waits
/// for the next block with its answers, to refuse more, loses its miners.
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
        CallError::Refused { code, .. } => [NOT_READY, RpcError::INTERNAL].contains(code),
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
    /// The block that the last job was on.
    pub parent: Hash32,
    counter: u64,
    /// The log that the first job names. All others must name the same one.
    log: Option<Hash32>,
    /// A tip that the miner's node keeps, although this other block was the parent of a job.
    kept: Option<(Hash32, Hash32)>,
    /// The last job that the miner's node accepted.
    good: Option<(HeaderRest, Block)>,
    started: Option<Instant>,
    /// Until when the time without a job on the tip is counted, if there is none now.
    without: Option<Instant>,
    /// The time without a job on the tip, and all other time that the pool took to answer.
    idle: Duration,
    answers: Duration,
    /// How much of `idle` came before the last job.
    before: Duration,
    /// What the miner's own node took since then, or was away.
    own: Duration,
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
            parent: [0; 32],
            counter: 0,
            log: None,
            kept: None,
            good: None,
            started: None,
            without: None,
            idle: Duration::ZERO,
            answers: Duration::ZERO,
            before: Duration::ZERO,
            own: Duration::ZERO,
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
    /// late.
    pub fn refused_as_late(&mut self, job: &Job, nonce: Hash32) -> Result<(), Problem> {
        if let Some(node) = self.node {
            if self.node_info(node)?.tip.0 == job.checked.header.prev_hash {
                self.remember_refused(job, nonce, true);
            }
        }
        Ok(())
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
        self.late > LATE + self.sent / LATE_PART
    }

    /// How long this miner has waited for the pool. Not a fault by itself: a real miner goes on
    /// working while an answer is on its way.
    pub fn waited(&self) -> Duration {
        self.idle + self.answers
    }

    /// A job to work on. The miner asks again for a while if there is none on the tip of its node.
    fn job(&mut self) -> Result<Job, String> {
        self.started.get_or_insert_with(Instant::now);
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
        let (asked, answers, own) = (Instant::now(), self.answers, self.own);
        let job = self.ask_job();
        let from = self.without.take().unwrap_or(asked);
        if matches!(job, Err(Problem::NodeAway(_))) {
            // As if the miner had not run in this time.
            let now = Instant::now();
            let time = now.duration_since(from);
            self.answers = answers;
            self.own = own + time;
            self.started = self.started.and_then(|at| at.checked_add(time));
            self.without = self.started.map(|_| now);
            return job;
        }
        if let Ok(Some(_)) = job {
            self.idle += asked.duration_since(from);
            return job;
        }
        let Some(started) = self.started else {
            return job;
        };
        // All of it, also the answers.
        self.answers = answers;
        let now = Instant::now();
        // What the miner's own node took is not the pool's fault, also if the job is then too old.
        let nodes = self.own.saturating_sub(own);
        self.idle += now.duration_since(from).saturating_sub(nodes);
        self.without = Some(now);
        if matches!(job, Err(Problem::Wrong(_))) {
            return job;
        }
        if self.idle > PATIENCE + now.duration_since(started) / 2 {
            return Err(match job {
                Err(e) => Problem::Wrong(format!("the pool was away for too long: {e}")),
                Ok(_) => NOT_ON_TIP.into(),
            });
        }
        job
    }

    /// To call with each new job by a miner that works on while an answer is on its way: how long it had
    /// no work before this job. A pool can also cause that by a slow answer with a good job. Too much of
    /// it is an error, but short waits come with every new block and do not count.
    pub fn had_no_work(&mut self, time: Duration) -> Result<(), Problem> {
        let run = self.started.map_or(Duration::ZERO, |at| at.elapsed());
        // Before its first answer, the pool may still have been starting.
        let time = time.saturating_sub(std::mem::take(&mut self.own)).min(run);
        let counted = self.idle.saturating_sub(self.before);
        if time > SLOW {
            self.idle += time.saturating_sub(counted);
        }
        self.before = self.idle;
        if self.idle > PATIENCE + run / 2 {
            return Err("the pool too often leaves this miner without work".into());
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

    /// Leaves out a time in which the miner did not want to work. Its last job is too old then.
    pub fn paused(&mut self, time: Duration) {
        self.started = self.started.and_then(|at| at.checked_add(time));
        self.without = None;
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
        let asked = Instant::now();
        let answer = call(node, method, params);
        self.own += asked.elapsed();
        answer.map_err(Problem::of_node)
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
        self.ask_node(node, "getchaininfo", json!({}))
    }

    fn ask_job(&mut self) -> Result<Option<Job>, Problem> {
        let asked = Instant::now();
        let work = self.work()?;
        self.answers += asked.elapsed();
        self.started.get_or_insert(asked);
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
        // The check does not look at the clock, and a block from the future is refused at first.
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
        // The hashes that a block takes for each job, and all work so far. A job counts every share before
        // it, or the audit finds a fault.
        let (mut takes, mut done) = (Vec::new(), 0u128);
        for line in log.lines() {
            match parse(line).map_err(|e| format!("the pool's log: {e}"))? {
                Entry::Miner(payee) => payees.push(payee.0),
                Entry::Job { header, .. } => {
                    let whole = [&[0; 32][..], &header.0].concat();
                    // Nobody works on a job without a difficulty. The audit finds it.
                    let target = BlockHeader::decode(&whole).ok();
                    let target = target.and_then(|header| expand(header.n_bits.get()));
                    let block = target.map_or(0, |target| hashes(&target));
                    takes.push(block);
                    jobs.remove(&(number, header.0));
                    let of_job = refused.iter_mut().filter(|r| r.share.0 == number);
                    of_job.for_each(|r| r.new = block == 0 || done < work(block, 0));
                    number += 1;
                }
                Entry::Share(job, miner, tail) => {
                    // Without its job, a share counts for nothing here, and the log lacks a line.
                    let block = takes.get(job as usize).copied().unwrap_or(0);
                    done = done.saturating_add(work(block, level(&tail.0).min(32)));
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
    use core_types::asert::compress;
    use core_types::codec::NBits;

    /// Nobody listens at port 1. A pool that is away uses up the miner's patience, but not while the
    /// miner is paused.
    #[test]
    fn time_without_a_pool_counts_unless_the_miner_is_paused() {
        let mut miner = Miner::new(([127, 0, 0, 1], 1).into(), [1; 32], 3, [0; 7]);
        let away = |miner: &mut Miner| matches!(miner.try_job(), Err(Problem::Away(_)));
        // It may still be starting.
        assert!(away(&mut miner) && miner.idle.is_zero());

        let ago = |seconds| Instant::now().checked_sub(Duration::from_secs(seconds));
        (miner.started, miner.without) = (ago(20), ago(14));
        assert!(away(&mut miner), "14 of 20 seconds: 15 are allowed");
        assert!(miner.idle >= Duration::from_secs(14));
        miner.without = ago(2);
        assert!(matches!(miner.try_job(), Err(Problem::Wrong(_))));

        let mut miner = Miner::new(([127, 0, 0, 1], 1).into(), [1; 32], 3, [0; 7]);
        (miner.started, miner.without) = (ago(60), ago(50));
        miner.paused(Duration::from_secs(50));
        assert!(away(&mut miner));
        assert!(miner.idle < Duration::from_secs(1));
        let run = miner.started.map(|at| at.elapsed());
        assert!(run.is_some_and(|run| run < Duration::from_secs(15)));
    }

    /// The operator did 8 blocks' worth when a block took 15 hashes. That is 120 hashes, less than a block
    /// that takes 127 and more than one that takes 63.
    #[test]
    fn a_job_is_new_by_its_hashes() {
        let job = |target: U256| {
            let mut header = Block::decode(&devnet::genesis::genesis_block().unwrap())
                .unwrap()
                .header;
            header.n_bits = NBits::new(compress(&target)).unwrap();
            assert_eq!(expand(header.n_bits.get()), Some(target));
            let entry = Entry::Job {
                shares: 0,
                height: 1,
                header: Hex(header.encode()[32..].try_into().unwrap()),
                paid: Vec::new(),
                transactions: 1,
                path: Vec::new(),
            };
            serde_json::to_string(&entry).unwrap() + "\n"
        };
        let share = Entry::Share(0, 0, Hex([0; 16]));
        let share = serde_json::to_string(&share).unwrap() + "\n";
        let mut miner = Miner::new(([127, 0, 0, 1], 1).into(), [1; 32], 3, [0; 7]);
        miner.refused.push(Refused {
            share: (1, [0; 16]),
            early: false,
            block: None,
            new: false,
        });
        // The hashes that are good, so that a block takes 2^256 / good.
        for (good, new) in [(U256::ONE.shl(249), true), (U256::ONE.shl(250), false)] {
            let log = job(U256::ONE.shl(252)) + &share.repeat(8) + &job(good);
            assert_eq!(miner.check_log(&log).unwrap()[0].new, new);
        }
    }

    /// The card waits, and the job is good when it comes.
    #[test]
    fn long_waits_for_good_jobs_count_unless_the_own_node_was_slow() {
        let seconds = Duration::from_secs;
        let mut miner = Miner::new(([127, 0, 0, 1], 1).into(), [1; 32], 3, [0; 7]);
        miner.started = Instant::now().checked_sub(seconds(20));
        // At every new block.
        assert!((0..100).all(|_| miner.had_no_work(seconds(1)).is_ok()));
        assert_eq!(miner.idle, Duration::ZERO);

        miner.own = seconds(10);
        assert!(miner.had_no_work(seconds(11)).is_ok());
        assert_eq!(miner.idle, Duration::ZERO);

        assert!(miner.had_no_work(seconds(9)).is_ok(), "15 are allowed");
        // This part was counted while there was no job at all.
        miner.idle += seconds(3);
        assert!(miner.had_no_work(seconds(4)).is_ok());
        assert_eq!(miner.idle, seconds(13));
        assert!(miner.had_no_work(seconds(4)).is_err());
    }
}
