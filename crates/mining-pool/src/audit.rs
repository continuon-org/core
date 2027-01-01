//! Checks a pool from the outside: its log, against the chain of a node that the auditor trusts.

use crate::book::{split, Rules};
use crate::job::{least_payment, least_reward, read_coinbase};
use crate::journal::parse;
use crate::ledger::{Entry as LogEntry, Job, Ledger};
use crate::miner::Problem;
use crate::pool::LogPage;
use crate::share::{level, units, BLOCK_UNITS};
use core_types::asert::expand;
use core_types::block::expected_n_bits;
use core_types::codec::{pow_context, Block, BlockHeader, Wire, MIN_SPENDABLE_ATOMS};
use core_types::u256::U256;
use core_types::Hash32;
use node::rules::sha3;
use node_rpc::client::{call, CallError};
use node_rpc::hex::{self, Hex};
use serde::de::IgnoredAny;
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::net::SocketAddr;
use std::str::FromStr;
use std::time::{Duration, Instant};

/// What to remember of a log: its number of lines, and the digest after them. A log that goes on
/// has the same digest at that place for ever, so nothing that was shown once can be left out later.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Seen {
    pub lines: usize,
    pub head: Hex<Hash32>,
}

/// What a miner gives to others, so that they can look whether the pool shows them the same log: the
/// digest of its first line, which is its name, and what to remember of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mark {
    pub log: Hash32,
    pub seen: Seen,
}

impl fmt::Display for Mark {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Seen { lines, head } = &self.seen;
        write!(
            f,
            "{}-{lines}-{}",
            hex::encode(&self.log),
            hex::encode(&head.0)
        )
    }
}

impl FromStr for Mark {
    type Err = String;

    fn from_str(text: &str) -> Result<Self, String> {
        let digest = |part: &str| Hash32::try_from(hex::decode(part)?).ok();
        let read = || {
            let mut parts = text.split('-');
            let log = digest(parts.next()?)?;
            let lines = parts.next()?.parse().ok().filter(|lines| *lines > 0)?;
            let head = Hex(digest(parts.next()?)?);
            let seen = Seen { lines, head };
            parts.next().is_none().then_some(Mark { log, seen })
        };
        read().ok_or_else(|| "this is not the mark of a log, as audit shows it".into())
    }
}

/// How the log that another miner saw goes with the one of an audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Compared {
    Same,
    /// It has another name.
    OtherPool,
    /// It has the same name, but differs in the first lines that both have.
    OtherLog,
    /// The other miner saw more lines, so nothing is known about them.
    Shorter,
}

/// The largest log that [`copy_log`] takes for the programs, and the longest time.
pub const MOST_LOG_BYTES: usize = 1 << 30;
pub const MOST_LOG_TIME: Duration = Duration::from_secs(600);

/// Copies the whole log of a pool that nobody needs to trust. It could send text without an end, so
/// more than `most` bytes are an error, and so are pages that still come after the time `within`.
pub fn copy_log(pool: SocketAddr, most: usize, within: Duration) -> Result<String, Problem> {
    let start = Instant::now();
    let mut log = String::new();
    loop {
        let from = log.len() as u64;
        let page: LogPage = call(pool, "getlog", json!({ "from": from }))?;
        if page.text.is_empty() {
            return Ok(log);
        }
        if page.text.len() > most - log.len() {
            return Err(Problem::Wrong(format!(
                "the pool's log has more than {most} bytes"
            )));
        }
        if start.elapsed() > within {
            return Err(Problem::Wrong(format!(
                "the pool's log did not end within {within:?}"
            )));
        }
        log.push_str(&page.text);
    }
}

/// The only fault that somebody can cause who holds back the end of a log.
pub const MISSING: &str = "it is missing in the log";

/// So many blocks must follow one before it has to be in the log. A new block takes a moment to the pool's
/// node, and if there are two at the same height, that node can have the other one until the next.
pub const SETTLED: u64 = 2;

/// What an audit found. The pool kept its promises if `faults` is empty.
#[derive(Debug, Default)]
pub struct Report {
    pub shares: usize,
    /// The work of all shares, 2^32 for each block's worth. So many blocks should have been found, by
    /// chance some more or fewer. A pool that hides solved shares has fewer.
    pub units: u128,
    /// Shares on parents that are not in the auditor's chain. Their difficulty can only be
    /// compared with the chain's at about the same height, and which blocks were to be settled
    /// there is not known.
    pub shares_off_chain: usize,
    pub blocks_found: usize,
    /// Those in the auditor's chain.
    pub blocks_active: usize,
    /// Heights of blocks in the chain that name this log but are not in it. The pool hides them, or
    /// it shows other people another log with the same start, or somebody copied its tag. The miners
    /// who found them know, from their jobs.
    pub not_in_log: Vec<u64>,
    /// Heights of blocks for jobs of this log that are not in it, but may only be too new.
    pub too_new: Vec<u64>,
    /// The job that pays for the most cheap work.
    pub cheap: Option<Cheap>,
    /// Payee, and credit or negative advance, without the zeros.
    pub balances: Vec<(Hash32, i64)>,
    pub faults: Vec<String>,
    /// The height of the last job, and that of the auditor's chain. A pool can show a log that ends
    /// before something that it wants to hide.
    pub log_height: u64,
    pub chain_height: u64,
    /// The digest after each line. Empty if the log does not replay.
    pub heads: Vec<Hash32>,
}

/// Work that was less than half as hard as the block of a job that pays for it.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Cheap {
    /// The height of the job.
    pub height: u64,
    /// How much of the job's window is cheap work, and how many blocks' worth that is.
    pub part: f64,
    pub worth: f64,
    /// Blocks that this work found, and those of them in the auditor's chain. Work that was done later
    /// than it seems finds blocks too, but they are too late for the chain.
    pub blocks: usize,
    pub active: usize,
}

impl Report {
    /// What to remember of this log.
    pub fn seen(&self) -> Option<Seen> {
        let head = Hex(*self.heads.last()?);
        let lines = self.heads.len();
        Some(Seen { lines, head })
    }

    /// What to give to others who mine in this pool.
    pub fn mark(&self) -> Option<Mark> {
        let log = *self.heads.first()?;
        Some(Mark {
            log,
            seen: self.seen()?,
        })
    }

    /// Whether another miner saw this log too.
    pub fn compare(&self, other: &Mark) -> Compared {
        if self.heads.first().is_some_and(|log| *log != other.log) {
            Compared::OtherPool
        } else if self.heads.len() < other.seen.lines {
            Compared::Shorter
        } else if self.continues(&other.seen) {
            Compared::Same
        } else {
            Compared::OtherLog
        }
    }

    /// Whether this log goes on from an earlier one.
    pub fn continues(&self, earlier: &Seen) -> bool {
        let last = earlier.lines.checked_sub(1);
        last.and_then(|last| self.heads.get(last)) == Some(&earlier.head.0)
    }
}

/// A reorganization can bring a pool to a lower height, but never by this much.
pub(crate) const DEEPEST_STEP: u64 = 100;

#[derive(Deserialize)]
struct ChainInfo {
    height: u64,
}

#[derive(Deserialize)]
struct BlockAt {
    id: Hex<Hash32>,
    block: Hex<Vec<u8>>,
}

/// What the audit needs of a block of the active chain.
#[derive(Clone)]
struct ChainBlock {
    id: Hash32,
    header: BlockHeader,
    /// The pool's log that it names, if any.
    log: Option<Hash32>,
}

/// The auditor's chain. It asks its node once for each block.
struct Chain {
    node: SocketAddr,
    /// The height of its tip when the audit began.
    height: u64,
    known: BTreeMap<u64, Option<ChainBlock>>,
}

impl Chain {
    fn block(&mut self, height: u64) -> Result<Option<&ChainBlock>, CallError> {
        if let Entry::Vacant(place) = self.known.entry(height) {
            let params = json!({ "height": height });
            let block = match call::<Option<BlockAt>>(self.node, "getblock", params)? {
                None => None,
                Some(at) => {
                    let wrong = || CallError::Connection("a block does not decode".into());
                    let block = Block::decode(&at.block.0).map_err(|_| wrong())?;
                    let first = block.txs.as_slice().first().ok_or_else(wrong)?;
                    Some(ChainBlock {
                        id: at.id.0,
                        log: read_coinbase(first.base()).map(|(_, mark)| mark.log),
                        header: block.header,
                    })
                }
            };
            place.insert(block);
        }
        Ok(self.known.get(&height).and_then(Option::as_ref))
    }

    /// Whether a job's parent is in the active chain, but not where the job says.
    fn at_another_height(&mut self, job: &Job) -> Result<bool, CallError> {
        let parent = self.block(job.height - 1)?;
        if parent.is_some_and(|parent| parent.id == job.header.prev_hash) {
            return Ok(false);
        }
        let params = json!({ "block_id": Hex(job.header.prev_hash) });
        let work: Option<IgnoredAny> = call(self.node, "getworkabove", params)?;
        Ok(work.is_some())
    }

    /// The target after the active block below `height`, or after the tip if that is lower. The
    /// chain can be higher now than when the audit began.
    fn target(&mut self, genesis: &BlockHeader, height: u64) -> Result<Option<U256>, CallError> {
        let known = self.block(height - 1)?.is_some();
        let below = if known { height - 1 } else { self.height };
        let parent = self.block(below)?;
        let n_bits = parent.and_then(|parent| {
            expected_n_bits(
                genesis.n_bits.get(),
                genesis.timestamp.get(),
                parent.header.timestamp.get(),
                below + 1,
            )
        });
        Ok(n_bits.and_then(expand))
    }

    /// Whether a job has the right difficulty, and whether its parent is in the active chain. If it
    /// is not, its time is unknown. Block times differ between branches, by up to two hours at the
    /// tip, and make targets differ by 3%. An eighth allows for eight hours.
    fn difficulty(&mut self, genesis: &BlockHeader, job: &Job) -> Result<(bool, bool), CallError> {
        let parent = self.block(job.height - 1)?;
        let active = parent.is_some_and(|parent| parent.id == job.header.prev_hash);
        let expected = self.target(genesis, job.height)?;
        let own = expand(job.header.n_bits.get());
        let right = expected.zip(own).is_some_and(|(expected, own)| {
            let limit = expected.checked_add(&expected.shr(3));
            own == expected || !active && limit.is_some_and(|limit| own <= limit)
        });
        Ok((right, active))
    }
}

/// The height of the node's chain.
pub fn chain_height(node: SocketAddr) -> Result<u64, CallError> {
    let info: ChainInfo = call(node, "getchaininfo", json!({}))?;
    Ok(info.height)
}

/// Audits the log in `lines`. `height` is the [`chain_height`] from before the log was copied: a
/// copy lacks the blocks that came after it. An error means that the node could not be used.
pub fn audit(
    rules: Rules,
    lines: &str,
    node: SocketAddr,
    height: u64,
) -> Result<Report, CallError> {
    let mut report = Report::default();
    let known = BTreeMap::new();
    let mut chain = Chain {
        node,
        height,
        known,
    };
    let genesis = chain.block(0)?.cloned();
    let genesis = genesis.ok_or(CallError::Connection("the node has no genesis".into()))?;
    if !rules.sound() {
        report.faults.push("the rules are out of range".into());
        return Ok(report);
    }
    let mut ledger = Ledger::new(&genesis.id, rules);
    let mut shares_of: BTreeMap<u32, usize> = BTreeMap::new();
    let mut work = Vec::new();
    for (number, line) in (1..).zip(lines.lines()) {
        let fault = match parse(line) {
            Ok(entry) => {
                let blocks = ledger.book().found().len();
                let fault = ledger.apply(&entry).err();
                if let (None, LogEntry::Share(job, _, tail)) = (fault, &entry) {
                    *shares_of.entry(*job).or_default() += 1;
                    work.push(Past {
                        units: units(level(&tail.0)),
                        target: ledger.jobs()[*job as usize].target,
                        block: Some(blocks).filter(|at| ledger.book().found().len() > *at),
                    });
                }
                fault.map(|e| e.to_string())
            }
            Err(e) => Some(e.to_string()),
        };
        if let Some(fault) = fault {
            // Nothing after this line can be judged.
            report.faults.push(format!("line {number}: {fault}"));
            return Ok(report);
        }
    }
    if ledger.id().is_none() {
        report.faults.push("the log is empty".into());
        return Ok(report);
    }
    let book = ledger.book();
    report.heads = ledger.heads().to_vec();
    report.shares = book.shares();
    report.units = book.units();
    report.log_height = ledger.jobs().last().map_or(0, |job| job.height);
    report.chain_height = chain.height;
    report.blocks_found = book.found().len();

    let mut parents = BTreeSet::new();
    let mut highest = 0;
    for (number, job) in ledger.jobs().iter().enumerate() {
        // The checks below look for a job's block at its height.
        if parents.insert((job.header.prev_hash, job.height)) && chain.at_another_height(job)? {
            let fault = format!("job {number}: its block has another height");
            report.faults.push(fault);
        }
        // Work on an old block can be much easier than work on the tip.
        if job.height.saturating_add(DEEPEST_STEP) < highest {
            let fault = format!("job {number}: it is for an old block");
            report.faults.push(fault);
        }
        highest = highest.max(job.height);
    }

    for (&number, &shares) in &shares_of {
        let job = &ledger.jobs()[number as usize];
        let (right, active) = chain.difficulty(&genesis.header, job)?;
        if !right {
            let fault = format!("job {number}: wrong difficulty");
            report.faults.push(fault);
        }
        if !active {
            report.shares_off_chain += shares;
        }
    }

    // Every block in the chain that solves one of the jobs must be in the log. No other may name it,
    // also where this log has no job. A copy of the log can have jobs below all of these, but not by
    // more than a reorganization. A log without any job is compared with the whole chain: a pool
    // could show only the first line.
    let first = ledger.jobs().iter().map(|job| job.height).min();
    let first = first.unwrap_or(1).saturating_sub(DEEPEST_STEP).max(1);
    let found: BTreeSet<Hash32> = book.found().iter().map(|found| found.id).collect();
    for height in first..=height {
        if let Some(block) = chain.block(height)? {
            if found.contains(&block.id) {
                continue;
            }
            if ledger.job_of(&pow_context(&sha3, &block.header)).is_some() {
                if height.saturating_add(SETTLED) > report.chain_height {
                    report.too_new.push(height);
                } else {
                    let fault = format!("block {height}: {MISSING}");
                    report.faults.push(fault);
                }
            } else if block.log.as_ref() == ledger.id() {
                report.not_in_log.push(height);
            }
        }
    }

    let mut active = Vec::new();
    for found in book.found() {
        let at = chain.block(found.height)?;
        active.push(at.is_some_and(|block| block.id == found.id));
    }
    report.blocks_active = active.iter().filter(|active| **active).count();
    for job in ledger.jobs() {
        let (part, worth, blocks) = cheap_part(&rules, &work[..job.shares], &job.target);
        if part > report.cheap.map_or(0.0, |most| most.part) {
            report.cheap = Some(Cheap {
                height: job.height,
                part,
                worth,
                blocks: blocks.len(),
                active: blocks.iter().filter(|at| active[**at]).count(),
            });
        }
    }
    // Every job, not only those that became blocks. A job that pays something else and wins would
    // not be in the log.
    let mut highest = 0;
    for number in 0..ledger.jobs().len() {
        // No later job is on a block below these, or it has a fault already.
        highest = highest.max(ledger.jobs()[number].height);
        ledger.settle(highest.saturating_sub(DEEPEST_STEP), |at| active[at]);
        let job = &ledger.jobs()[number];
        let parent = chain.block(job.height - 1)?;
        let known = parent.is_some_and(|parent| parent.id == job.header.prev_hash);
        if let Err(fault) = payments_right(&ledger, &active, known, job) {
            report.faults.push(format!("job {number}: {fault}"));
        }
    }
    let accounts = ledger.book().accounts(|at| active[at]);
    let balances = accounts.into_iter().filter(|(_, a)| a.balance != 0);
    report.balances = balances
        .filter_map(|(miner, a)| Some((*ledger.payee(miner)?, a.balance)))
        .collect();
    Ok(report)
}

/// A share as the log has it.
struct Past {
    units: u64,
    /// Of its job.
    target: U256,
    /// Which of the pool's blocks it is.
    block: Option<usize>,
}

/// How much of the window of a job with this `target` is work that was less than half as hard, how many
/// blocks' worth that is, and the blocks that it found. Nothing shows when work was done. An operator can
/// begin a log with old blocks that were easy, and have today's blocks pay for it. In an honest pool it
/// takes a difficulty that doubles while the window lasts.
fn cheap_part(rules: &Rules, work: &[Past], target: &U256) -> (f64, f64, Vec<usize>) {
    let size = rules.window_blocks * BLOCK_UNITS;
    let (mut newer, mut cheap, mut blocks) = (0, 0, Vec::new());
    for share in work.iter().rev() {
        let units = share.units.min(size - newer);
        if units == 0 {
            break;
        }
        newer += units;
        if share.target.shr(1) > *target {
            cheap += units;
            blocks.extend(share.block);
        }
    }
    let worth = cheap as f64 / BLOCK_UNITS as f64;
    (cheap as f64 / newer.max(1) as f64, worth, blocks)
}

/// Whether `job` pays what the log before it says. If its parent is not `known`, only the sum can
/// be checked.
fn payments_right(
    ledger: &Ledger,
    active: &[bool],
    known: bool,
    job: &Job,
) -> Result<(), &'static str> {
    let reward: u64 = job.paid.iter().map(|(_, atoms)| atoms).sum();
    if reward < least_reward(job.height) {
        return Err("it does not pay the whole subsidy");
    }
    if !known {
        return Ok(());
    }
    // Before the first share there is nobody to pay but the first miner.
    if job.shares == 0 && reward >= MIN_SPENDABLE_ATOMS {
        let right = job.paid == [(0, reward)];
        return right
            .then_some(())
            .ok_or("it does not pay what the log says");
    }
    let book = ledger.book();
    let claims = book.claims(&ledger.rules, job.shares, reward, |earlier| {
        // Only the blocks below this one count.
        active[earlier] && book.found()[earlier].height < job.height
    });
    let least = least_payment(job.height, reward);
    if split(&ledger.rules, &claims, reward, least) != job.paid {
        return Err("it does not pay what the log says");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_mark_is_read_as_it_is_written() {
        let head = Hex([0xab; 32]);
        let seen = Seen { lines: 7, head };
        let mark = Mark {
            log: [0x12; 32],
            seen,
        };
        let text = format!("{}-7-{}", "12".repeat(32), "ab".repeat(32));
        assert_eq!(mark.to_string(), text);
        assert_eq!(text.parse(), Ok(mark));
        let wrong = [
            text.replace("-7-", "-0-"),
            text.replace("-7-", "--"),
            format!("{text}-"),
            text[2..].to_owned(),
            text[..text.len() - 2].to_owned(),
            "12".repeat(32),
        ];
        for text in wrong {
            assert!(text.parse::<Mark>().is_err(), "{text}");
        }
    }

    /// An empty log says nothing about the pool yet.
    #[test]
    fn logs_are_compared_line_by_line() {
        let log = |lines: &[u8]| Report {
            heads: lines.iter().map(|line| [*line; 32]).collect(),
            ..Report::default()
        };
        let mark = log(&[1, 2, 3]).mark().unwrap();
        let compared = |lines: &[u8]| log(lines).compare(&mark);
        assert_eq!(compared(&[1, 2, 3]), Compared::Same);
        assert_eq!(compared(&[1, 2, 3, 4]), Compared::Same);
        assert_eq!(compared(&[1, 2, 4, 5]), Compared::OtherLog);
        assert_eq!(compared(&[1, 2]), Compared::Shorter);
        assert_eq!(compared(&[]), Compared::Shorter);
        assert_eq!(compared(&[2, 2, 3]), Compared::OtherPool);
        assert_eq!(log(&[]).mark(), None);
    }

    /// The window is two blocks' worth. From the newest: half a block that was as hard, one that was
    /// exactly half as hard, one that was a little easier, of which half is in the window, and older
    /// work outside.
    #[test]
    fn cheap_work_is_less_than_half_as_hard() {
        let rules = Rules {
            window_blocks: 2,
            ..Rules::DEFAULT
        };
        let now = U256([1_000, 0, 0, 0]);
        let share = |level, target, block| Past {
            units: units(level),
            target: U256([target, 0, 0, 0]),
            block,
        };
        let work = [
            share(0, 9_000, Some(0)),
            share(0, 2_002, Some(1)),
            share(0, 2_000, Some(2)),
            share(1, 1_000, None),
        ];
        assert_eq!(cheap_part(&rules, &work, &now), (0.25, 0.5, vec![1]));
        let nothing = (0.0, 0.0, Vec::new());
        // Harder work is not cheap, and without any work nothing is.
        assert_eq!(cheap_part(&rules, &[share(0, 1, Some(0))], &now), nothing);
        assert_eq!(cheap_part(&rules, &[], &now), nothing);
        // A window that is not full yet.
        assert_eq!(cheap_part(&rules, &work[1..2], &now), (1.0, 1.0, vec![1]));
    }
}
