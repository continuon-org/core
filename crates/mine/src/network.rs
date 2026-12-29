//! Which test network the owner has chosen. The choice is that of `continuon-node run`, and only that
//! program reads the file of a network.

use crate::{files, Failure, Result};
use core_types::Hash32;
use devnet::genesis::GENESIS_ID;
use node::p2p::sync::MAX_FUTURE;
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::process::Command;
use wallet::file::{hash_from_hex, to_hex};
use wallet::keys::Network;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    /// The one on this computer, with the easiest target.
    Local,
    /// The public one that `continuon-node` knows.
    Public,
    /// A rehearsal. [`files::NETWORK`] is a copy of its file.
    File,
}

/// What the owner asks for.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Choice {
    #[default]
    Local,
    Public,
    File(PathBuf),
}

/// A part of the permission.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TestNetwork {
    pub kind: Kind,
    /// For people. The genesis ID decides.
    pub name: String,
    pub genesis_id: String,
    /// The Unix time of its first block.
    pub opens: u64,
}

/// What `continuon-node network --json` says, as far as it matters here.
#[derive(Deserialize)]
struct Shown {
    name: String,
    genesis_id: String,
    opens: u64,
}

impl TestNetwork {
    pub fn local() -> Self {
        TestNetwork {
            kind: Kind::Local,
            name: Network::Regtest.name().into(),
            genesis_id: to_hex(&GENESIS_ID),
            opens: 0,
        }
    }

    /// Asks the program `node` about any but the local one.
    pub fn find(choice: &Choice, node: &Path) -> Result<Self> {
        let failed = |e: String| Failure::new("network", e);
        let mut command = Command::new(node);
        command.args(["network", "--json"]);
        let kind = match choice {
            Choice::Local => return Ok(Self::local()),
            Choice::Public => Kind::Public,
            Choice::File(file) => {
                // A name that begins with a hyphen would be an option.
                let file = std::path::absolute(file).map_err(|e| failed(e.to_string()))?;
                command.arg(file);
                Kind::File
            }
        };
        let output = command.output().map_err(|e| {
            let message = format!("{} cannot be started: {e}", node.display());
            Failure::new("node_missing", message)
        })?;
        if !output.status.success() {
            let why = String::from_utf8_lossy(&output.stderr);
            let why = format!(
                "{}. For the local test network use --local",
                why.trim().trim_end_matches('.')
            );
            return Err(failed(why));
        }
        let shown: Shown = serde_json::from_slice(&output.stdout)
            .map_err(|e| failed(format!("continuon-node says something unknown: {e}")))?;
        let network = TestNetwork {
            kind,
            name: shown.name,
            genesis_id: shown.genesis_id,
            opens: shown.opens,
        };
        if !network.is_valid() {
            return Err(failed("continuon-node names no good network".into()));
        }
        Ok(network)
    }

    /// Whether it is still the public one that the program `node` knows. A new round needs a new yes, and
    /// the node of the old one is gone.
    pub fn check_round(&self, node: &Path) -> Result<()> {
        if self.kind != Kind::Public {
            return Ok(());
        }
        let now = Self::find(&Choice::Public, node)?;
        if now.genesis_id == self.genesis_id {
            return Ok(());
        }
        let message = format!(
            "the permission is for {} ({}), and this program is for {} ({}). For the new one, the owner \
             has to run this again in their own terminal: continuon-mine allow",
            self.name, self.genesis_id, now.name, now.genesis_id
        );
        Err(Failure::new("permission_unusable", message))
    }

    pub fn is_local(&self) -> bool {
        self.kind == Kind::Local
    }

    pub fn is_valid(&self) -> bool {
        let plain = |c: u8| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-';
        // The ID is a part of a directory's name.
        let good = self.genesis().is_some() && self.name.bytes().all(plain);
        good && (!self.is_local() || *self == Self::local())
    }

    pub fn genesis(&self) -> Option<Hash32> {
        hash_from_hex(&self.genesis_id).ok()
    }

    /// The one that decides how an address begins.
    pub fn addresses(&self) -> Network {
        match self.kind {
            Kind::Local => Network::Regtest,
            Kind::Public | Kind::File => Network::Testnet,
        }
    }

    /// Whether nodes take blocks at this time: they do from 15 minutes before it opens, and a block is
    /// later than the first one.
    pub fn takes_blocks(&self, now: u64) -> bool {
        self.is_local() || now.saturating_add(MAX_FUTURE) > self.opens
    }

    /// Where the wallet, the node's data and what the miner knows of a pool are. Nothing of one network
    /// is of use on another.
    pub fn place(&self, dir: &Path) -> PathBuf {
        match self.kind {
            Kind::Local => dir.into(),
            Kind::Public | Kind::File => dir.join(format!("network-{}", self.genesis_id)),
        }
    }

    /// The options of `continuon-node run` for it.
    pub fn node_options(&self, dir: &Path) -> Vec<PathBuf> {
        match self.kind {
            Kind::Local => vec!["--local".into()],
            Kind::Public => Vec::new(),
            Kind::File => vec!["--network".into(), self.place(dir).join(files::NETWORK)],
        }
    }
}
