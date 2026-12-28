//! Where the work comes from: the miner's own node, or a pool.

use crate::hasher::Header;
use core_types::codec::{tx_merkle_root, txid, BaseTx, Block, TxOut, Wire, HEADER_BYTES};
use core_types::emission::subsidy_at_height;
use core_types::u256::U256;
use core_types::Hash32;
use mining_pool::clock::Clock;
use mining_pool::miner::{Job, Miner, Problem, ANSWER_TIME};
use mining_pool::pool::PoolInfo;
use mining_pool::share::{level_for, nonce, share_target, tail};
use mining_pool::watch::{digest_on, warnings, Copied};
use node::rules::sha3;
use node_rpc::client::{call, call_within};
use node_rpc::hex::Hex;
use serde::Deserialize;
use serde_json::json;
use std::net::SocketAddr;
use std::time::Duration;

/// Wanted time between two shares of this miner. Fewer shares make its pay less even, more make the
/// pool's log longer.
const SHARE_TIME: f64 = 10.0;

/// A pool that gives no job for this long is a fault, whatever [`Miner::try_job`] still allows.
pub const LONGEST_WAIT: Duration = Duration::from_secs(600);

/// A block to work on.
pub struct Work {
    pub height: u64,
    pub parent: Hash32,
    pub target: U256,
    /// The whole block, with a zero nonce.
    pub block: Vec<u8>,
    pub header: Header,
    pub pool: Option<Job>,
}

/// What to search for.
pub struct Goal {
    /// With the first 24 bytes of the nonce. The counter follows.
    pub header: Header,
    pub target: U256,
}

pub enum Source {
    Solo {
        node: SocketAddr,
        payee: Hash32,
    },
    Pool {
        miner: Box<Miner>,
        /// Since when there is no job, in [`Time::pools`](mining_pool::clock::Time::pools).
        without: Option<Duration>,
    },
}

/// The part of a search that stays the same while the program runs.
#[derive(Clone)]
pub enum Nonces {
    /// 24 random bytes, so that no two machines do the same work.
    Solo([u8; 24]),
    Pool {
        payee: Hash32,
        machine: [u8; 7],
        max_level: u8,
    },
}

#[derive(Deserialize)]
struct Template {
    height: u64,
    parent: Hex<Hash32>,
    target: Hex<Hash32>,
    block: Hex<Vec<u8>>,
}

#[derive(Deserialize)]
struct Spec {
    network: String,
}

/// What became of a share.
pub enum Sent {
    Accepted,
    Refused {
        reason: String,
        /// The miner's node has a new tip, so all shares of the old one are too late.
        old: bool,
    },
    /// The pool was not reached. It can be sent again.
    Away,
}

fn random<const N: usize>() -> Result<[u8; N], String> {
    let mut bytes = [0; N];
    getrandom::fill(&mut bytes).map_err(|e| e.to_string())?;
    Ok(bytes)
}

/// Mines alone, for a node on this computer.
pub fn solo(node: SocketAddr, address: &str) -> Result<(Source, Nonces), Problem> {
    let spec: Spec = call(node, "getchainspec", json!({}))?;
    let payee = digest_on(&spec.network, address).map_err(Problem::Wrong)?;
    let nonces = Nonces::Solo(random().map_err(Problem::Wrong)?);
    Ok((Source::Solo { node, payee }, nonces))
}

/// Mines in a pool, with a node on this computer that checks its jobs and gets the blocks.
pub fn pool(
    pool: SocketAddr,
    node: SocketAddr,
    address: &str,
) -> Result<(Source, Nonces), Problem> {
    let info = call_within(pool, "getpoolinfo", json!({}), ANSWER_TIME);
    let info: PoolInfo = info.map_err(|e| match Problem::from(e) {
        // The message is the one for a node.
        Problem::Away(e) => Problem::Away(format!("no pool on port {}: {e}", pool.port())),
        wrong => wrong,
    })?;
    let payee = digest_on(&info.network, address).map_err(Problem::Wrong)?;
    let machine = random().map_err(Problem::Wrong)?;
    let max_level = info.rules.max_level;
    let mut miner = Box::new(Miner::new(pool, payee, max_level, machine));
    miner.node = Some(node);
    let nonces = Nonces::Pool {
        payee,
        machine,
        max_level,
    };
    let without = None;
    Ok((Source::Pool { miner, without }, nonces))
}

impl Source {
    /// To call before the first job: from now on, this clock measures how long the miner waits.
    pub fn measure_with(&mut self, clock: &Clock) {
        if let Source::Pool { miner, .. } = self {
            miner.clock = clock.clone();
        }
    }

    /// The latest work, or `None` if there is none on the tip of the miner's node.
    pub fn latest(&mut self) -> Result<Option<Work>, Problem> {
        match self {
            Source::Solo { node, payee } => template(*node, payee).map(Some),
            Source::Pool { miner, without } => {
                let job = miner.try_job();
                if let Ok(Some(job)) = job {
                    *without = None;
                    return Work::of_pool(job).map(Some);
                }
                if matches!(job, Err(Problem::NodeAway(_))) {
                    *without = None;
                    return job?.map(Work::of_pool).transpose();
                }
                // A pool that was never there is not a fault: it may still be starting.
                let now = miner.clock.now().pools;
                let since = *without.get_or_insert(now);
                if miner.has_begun() && now.saturating_sub(since) > LONGEST_WAIT {
                    let why = job.err().map_or(String::new(), |e| format!(": {e}"));
                    let minutes = LONGEST_WAIT.as_secs() / 60;
                    let message = format!("the pool gave no job for {minutes} minutes{why}");
                    return Err(Problem::Wrong(message));
                }
                Ok(job?.map(Work::of_pool).transpose()?)
            }
        }
    }

    /// To call before the search for a pool's job, with the time that the card had no work before it. That
    /// is `None` if the miner is paused, because then the time is not known yet.
    pub fn works_on(&mut self, work: &Work, without: Option<Duration>) -> Result<(), Problem> {
        if let (Source::Pool { miner, .. }, Some(job)) = (self, &work.pool) {
            miner.works_on(job);
            return without.map_or(Ok(()), |time| miner.had_no_work(time));
        }
        Ok(())
    }

    pub fn send_share(&mut self, work: &Work, nonce: Hash32) -> Result<Sent, Problem> {
        let (Source::Pool { miner, .. }, Some(job)) = (self, &work.pool) else {
            return Err("there is no pool for a share".into());
        };
        let late = miner.late;
        match miner.send_share(job, nonce) {
            Ok(_) => Ok(Sent::Accepted),
            Err(e) if miner.late > late => {
                let old = match miner.refused_as_late(job, nonce) {
                    Ok(old) => old,
                    // Then nobody can say, and that is not the pool's fault.
                    Err(Problem::NodeAway(_)) => false,
                    Err(problem) => return Err(problem),
                };
                let reason = e.to_string();
                late_share(miner).map(|()| Sent::Refused { reason, old })
            }
            Err(e) => match Problem::from(e) {
                Problem::Away(_) => Ok(Sent::Away),
                wrong => Err(wrong),
            },
        }
    }

    /// A share that could not be sent before its job was out of date. For the miner that is the same as
    /// a refusal.
    pub fn give_up_share(&mut self) -> Result<(), Problem> {
        let Source::Pool { miner, .. } = self else {
            return Ok(());
        };
        miner.sent += 1;
        miner.late += 1;
        late_share(miner)
    }

    /// After a pause, the ten minutes for a pool that is away start again.
    pub fn paused(&mut self) {
        if let Source::Pool { without, .. } = self {
            *without = None;
        }
    }

    /// What this miner knows of the pool now, to compare with the pool's log.
    pub fn record(&self) -> Option<Miner> {
        match self {
            Source::Solo { .. } => None,
            Source::Pool { miner, .. } => Some((**miner).clone()),
        }
    }
}

fn late_share(miner: &Miner) -> Result<(), Problem> {
    if miner.too_many_late() {
        return Err("the pool refused too many shares of this miner as out of date".into());
    }
    Ok(())
}

fn template(node: SocketAddr, payee: &Hash32) -> Result<Work, Problem> {
    let params = json!({ "locking_digest": Hex(*payee) });
    let template: Template = call(node, "getblocktemplate", params)?;
    let block = template.block.0;
    // Another program on this computer could answer in the node's place.
    if !pays_only(&block, template.height, payee) {
        return Err("the node's block does not pay the whole reward to your address".into());
    }
    Ok(Work {
        height: template.height,
        parent: template.parent.0,
        target: U256::from_be_bytes(&template.target.0),
        header: header_of(&block)?,
        block,
        pool: None,
    })
}

/// Whether the header of this block commits to a coinbase that pays at least the subsidy, all of it to
/// `payee`.
fn pays_only(block: &[u8], height: u64, payee: &Hash32) -> bool {
    let Ok(Block { header, txs }) = Block::decode(block) else {
        return false;
    };
    let txids: Vec<_> = txs
        .as_slice()
        .iter()
        .map(|tx| txid(&sha3, tx.base()))
        .collect();
    let Some(BaseTx::Coinbase(coinbase)) = txs.as_slice().first().map(|tx| tx.base()) else {
        return false;
    };
    let atoms = coinbase.outputs().iter().map(|output| match output {
        TxOut::Spendable(to) if to.locking_digest == *payee => Some(to.amount.get()),
        _ => None,
    });
    // `None` if one output pays somebody else.
    let total: Option<u64> = atoms.sum();
    total.is_some_and(|total| total >= subsidy_at_height(height))
        && coinbase.block_height() == height
        && tx_merkle_root(&sha3, &txids).is_ok_and(|root| root == header.tx_merkle_root)
}

fn header_of(block: &[u8]) -> Result<Header, Problem> {
    let header = block.get(..HEADER_BYTES).and_then(|h| h.try_into().ok());
    header.ok_or_else(|| "the block is shorter than its header".into())
}

impl Work {
    fn of_pool(job: Job) -> Result<Work, Problem> {
        let block = job.block.as_ref().map(Block::encode);
        let block = block.ok_or("a pool's job needs a node that checks it")?;
        Ok(Work {
            height: job.work.height,
            parent: job.checked.header.prev_hash,
            target: job.checked.target,
            header: header_of(&block)?,
            block,
            pool: Some(job),
        })
    }

    /// The whole block with this nonce.
    pub fn solved(&self, nonce: &Hash32) -> Vec<u8> {
        [nonce, &self.block[32..]].concat()
    }

    /// What to search for at `speed` hashes a second.
    pub fn goal(&self, nonces: &Nonces, speed: f64) -> Result<Goal, String> {
        let mut header = self.header;
        let target = match nonces {
            Nonces::Solo(start) => {
                header[..24].copy_from_slice(start);
                self.target
            }
            Nonces::Pool {
                payee,
                machine,
                max_level,
            } => {
                let level = level_for(&self.target, speed * SHARE_TIME, *max_level);
                header[..32].copy_from_slice(&nonce(payee, &tail(level, *machine, 0)));
                share_target(&self.target, level).ok_or("the target is too easy")?
            }
        };
        Ok(Goal { header, target })
    }
}

/// Copies the pool's log, looks for all jobs and shares of `record` in it, and audits the same copy.
/// Gives warnings: what an honest pool can cause too. The pool or the node can also be away.
pub fn check_pool(record: &Miner) -> Result<Vec<String>, Problem> {
    let node = record.node.ok_or("the audit needs a node")?;
    let check = || -> Result<Vec<String>, Box<dyn std::error::Error>> {
        let copy = Copied::get(record.pool, node)?;
        let refused = record.check_log(&copy.log)?;
        let report = copy.audit()?;
        copy.faults(&report)?;
        copy.remember(&report)?;
        let mut warnings = warnings(&report);
        let (doubtful, complaint) = record.judge(&refused)?;
        if let Some(complaint) = complaint {
            return Err(complaint.into());
        }
        if doubtful > 0 {
            warnings.push(format!(
                "{doubtful} of the refused shares did not look late from here. So few can be an accident"
            ));
        }
        Ok(warnings)
    };
    check().map_err(|e| match e.downcast::<Problem>() {
        Ok(problem) => *problem,
        Err(e) => Problem::Wrong(e.to_string()),
    })
}
