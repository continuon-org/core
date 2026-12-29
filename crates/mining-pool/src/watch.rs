//! What a miner or an auditor does with a pool's log: copy it, audit the copy, and remember it for the
//! next time.

use crate::audit::{
    audit, chain_height, copy_log, Report, Seen, MISSING, MOST_LOG_BYTES, MOST_LOG_TIME,
};
use crate::miner::Problem;
use crate::pool::PoolInfo;
use core_types::Hash32;
use node_rpc::client::call;
use serde_json::json;
use std::error::Error;
use std::fmt;
use std::fs::File;
use std::io::ErrorKind;
use std::net::SocketAddr;
use wallet::keys::Network;
use wallet::text::Address;

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

/// The payout digest of an address on the network that a pool or a node names.
pub fn digest_on(network: &str, address: &str) -> Result<Hash32, String> {
    let network = match network {
        "regtest" => Network::Regtest,
        "testnet" => Network::Testnet,
        other => return Err(format!("the unknown network {other}")),
    };
    let address = Address::parse_for(network, address).map_err(|e| format!("{address}: {e}"))?;
    Ok(address.locking_digest)
}

/// A problem that a missing or a changed answer can cause.
#[derive(Debug)]
pub struct Doubtful(pub String);

/// A problem in what the pool has signed. The log is part of that.
#[derive(Debug)]
pub struct Proven(pub String);

impl fmt::Display for Doubtful {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl fmt::Display for Proven {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Error for Doubtful {}
impl Error for Proven {}

/// What an audit found that is no fault of the pool, or not yet.
pub fn warnings(report: &Report) -> Vec<String> {
    let mut warnings = Vec::new();
    if !report.not_in_log.is_empty() {
        warnings.push(format!(
            "{} block(s) in the chain name this log but are not in it: {:?}. The pool \
             hides them, or shows other people another log, or somebody else copied its tag.",
            report.not_in_log.len(),
            report.not_in_log
        ));
    }
    if !report.too_new.is_empty() {
        warnings.push(format!(
            "Block(s) {:?} of this pool are not in its log. They are so new that its node may not have \
             them yet. If they are still missing later, the pool hides them.",
            report.too_new
        ));
    }
    if let Some(cheap) = report.cheap.filter(|cheap| cheap.part >= 0.01) {
        warnings.push(format!(
            "{:.0}% of the work that the pool's block {} pays for was less than half as hard as \
             that block. In an honest pool, the difficulty has more than doubled in the meantime. But \
             an operator can also begin a log with cheap work on old blocks, and be paid for it like \
             for work of today. This was the work of {:.1} blocks. It found {}, and {} of these are in \
             the chain. If there are far fewer, somebody did the work later than it seems.",
            100.0 * cheap.part,
            cheap.height,
            cheap.worth,
            cheap.blocks,
            cheap.active
        ));
    }
    warnings
}

/// A copy of the pool's log, and what was known before it was made. A block can come while the copy
/// is checked.
pub struct Copied {
    pool: SocketAddr,
    node: SocketAddr,
    height: u64,
    earlier: Option<Seen>,
    pub info: PoolInfo,
    pub log: String,
    /// Programs in one directory copy, check and remember the log one after the other. Otherwise the
    /// slower one would forget what the faster one saw.
    _turn: File,
}

impl Copied {
    pub fn get(pool: SocketAddr, node: SocketAddr) -> Result<Self> {
        let turn = File::create(format!("pool-seen-{}.lock", pool.port()))?;
        turn.lock()?;
        let earlier = match std::fs::read(seen_file(pool)) {
            Ok(text) => Some(serde_json::from_slice(&text)?),
            Err(e) if e.kind() == ErrorKind::NotFound => None,
            Err(e) => return Err(e.into()),
        };
        let height = chain_height(node).map_err(Problem::of_node)?;
        // Before it answers, the pool looks for blocks that a miner sent to the node itself.
        let info: PoolInfo = call(pool, "getpoolinfo", json!({})).map_err(Problem::from)?;
        Ok(Self {
            pool,
            node,
            height,
            earlier,
            info,
            log: copy_log(pool, MOST_LOG_BYTES, MOST_LOG_TIME)?,
            _turn: turn,
        })
    }

    /// Whether a program in this directory has seen the pool's log before.
    pub fn seen_before(&self) -> bool {
        self.earlier.is_some()
    }

    pub fn audit(&self) -> Result<Report> {
        audit(self.info.rules, &self.log, self.node, self.height)
            .map_err(|e| Problem::of_node(e).into())
    }

    /// The faults that the audit of this copy found, as an error.
    pub fn faults(&self, report: &Report) -> Result<()> {
        if report.faults.is_empty() {
            return Ok(());
        }
        let faults = report.faults.join("\n");
        if report.faults.iter().all(|fault| fault.ends_with(MISSING)) {
            return Err(Doubtful(faults).into());
        }
        Err(Proven(faults).into())
    }

    /// Remembers the log for the next time. An error if it does not go on from the one before.
    pub fn remember(&self, report: &Report) -> Result<()> {
        let Some(seen) = report.seen() else {
            return Ok(());
        };
        let earlier = self.earlier.as_ref();
        if let Some(earlier) = earlier.filter(|earlier| !report.continues(earlier)) {
            let message = format!(
                "This is another log than the one of {} lines that the pool showed before ({}). \
                 Work in that one is not paid any more.",
                earlier.lines,
                seen_file(self.pool)
            );
            return Err(message.into());
        }
        // Replaces the file in one step, because another miner may read it now.
        let name = seen_file(self.pool);
        let new = format!("{name}.{}", std::process::id());
        std::fs::write(&new, serde_json::to_vec(&seen)?)?;
        Ok(std::fs::rename(&new, &name)?)
    }
}

fn seen_file(pool: SocketAddr) -> String {
    format!("pool-seen-{}.json", pool.port())
}
