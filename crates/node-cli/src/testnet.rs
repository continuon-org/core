//! The file that defines a public test network or a rehearsal of one: its genesis block and its first
//! nodes. `tools/genesis-beacon/testnet.py` writes it, and `docs/testnet.md` explains it.

use core_types::Hash32;
use node::genesis::{FirstText, NetworkConfig, TestnetName};
use node::p2p::finder::Seed;
use node::p2p::peers::Group;
use node::p2p::table::is_public;
use node_rpc::hex::Hex;
use serde::Deserialize;
use std::collections::BTreeSet;
use std::net::SocketAddr;

/// The public test network, once it is open: `Some(include_str!("../testnet.json"))`.
/// `docs/testnet.md` §5 lists what comes first. A test here refuses a file that is not ready.
pub const PUBLIC: Option<&str> = None;

/// The fewest first nodes, operators, address groups and network operators of a public network
/// (`docs/p2p-wire.md` §10).
const SEEDS: usize = 5;
/// `n_bits` of a target of about `2^224`. A block needs `2^32` hashes there, which a graphics card does
/// in seconds.
const TOO_EASY: u32 = 0x1d00_ffff;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    name: String,
    genesis_time: u64,
    genesis_n_bits: u32,
    genesis_id: Hex<Hash32>,
    /// The date of the list below, for people.
    seeds_as_of: Option<String>,
    seeds: Vec<FirstNode>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FirstNode {
    address: SocketAddr,
    operator: String,
    /// The number of the network that it is in.
    asn: u32,
}

#[derive(Debug)]
pub struct Testnet {
    pub name: TestnetName,
    pub config: NetworkConfig,
    pub seeds_as_of: Option<String>,
    seeds: Vec<FirstNode>,
}

impl Testnet {
    /// Fails too if the genesis block does not have the ID in the file.
    pub fn read(file: &str) -> Result<Self, String> {
        let file: File =
            serde_json::from_str(file).map_err(|e| format!("not a network file: {e}"))?;
        let name = TestnetName::new(&file.name)
            .ok_or_else(|| format!("{:?} is no name of a test network", file.name))?;
        let config = NetworkConfig {
            genesis_time: file.genesis_time,
            genesis_n_bits: file.genesis_n_bits,
            first_text: FirstText::Testnet(name.clone()),
            expected_genesis_id: file.genesis_id.0,
        };
        config.genesis_block().map_err(|e| e.to_string())?;
        let mut addresses = BTreeSet::new();
        for seed in &file.seeds {
            let at = seed.address;
            if at.ip().is_unspecified() || at.port() == 0 {
                return Err(format!("no node can be reached at {at}"));
            }
            if seed.operator.is_empty() {
                return Err(format!("the first node {at} has no operator"));
            }
            if !addresses.insert(at) {
                return Err(format!("the first node {at} is there twice"));
            }
        }
        Ok(Testnet {
            name,
            config,
            seeds_as_of: file.seeds_as_of,
            seeds: file.seeds,
        })
    }

    pub fn seeds(&self) -> Vec<Seed> {
        let seeds = self.seeds.iter().map(|seed| Seed {
            addr: seed.address,
            operator: Some(seed.operator.clone()),
        });
        seeds.collect()
    }

    /// Why this network should not be opened to the public yet. A rehearsal needs none of this.
    pub fn missing(&self) -> Vec<String> {
        let mut missing = Vec::new();
        let round = self.name.as_str().strip_prefix("testnet-");
        if !round.is_some_and(|round| round.parse::<u32>().is_ok()) {
            missing.push("a name with a number, such as testnet-1".to_owned());
        }
        // Canonical values are in the order of their targets.
        if self.config.genesis_n_bits >= TOO_EASY {
            missing.push("a first difficulty for graphics cards".to_owned());
        }
        if self.seeds_as_of.is_none() {
            missing.push("the date of the list of first nodes".to_owned());
        }
        for seed in &self.seeds {
            if !is_public(seed.address.ip()) {
                missing.push(format!("a public address instead of {}", seed.address));
            }
        }
        let operators: BTreeSet<_> = self.seeds.iter().map(|seed| &seed.operator).collect();
        let groups = self.seeds.iter().map(|seed| Group::of(seed.address.ip()));
        let networks: BTreeSet<_> = self.seeds.iter().map(|seed| seed.asn).collect();
        for (found, what) in [
            (operators.len(), "operators"),
            (groups.collect::<BTreeSet<_>>().len(), "address groups"),
            (networks.len(), "network numbers (ASN)"),
        ] {
            if found < SEEDS {
                missing.push(format!(
                    "first nodes with {SEEDS} different {what}, not {found}"
                ));
            }
        }
        missing
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, Value};

    const EASY: &str = include_str!("../tests/fixtures/testnet_easy.json");
    const FULL: &str = include_str!("../tests/fixtures/testnet_full.json");

    fn changed(change: impl FnOnce(&mut Value)) -> String {
        let mut file = serde_json::from_str(FULL).unwrap();
        change(&mut file);
        file.to_string()
    }

    /// The one that this program will run by default. Nothing incomplete can be released.
    #[test]
    fn the_public_network_is_ready() {
        if let Some(file) = PUBLIC {
            assert_eq!(Testnet::read(file).unwrap().missing(), [""; 0]);
        }
    }

    #[test]
    fn files_of_the_tool() {
        let full = Testnet::read(FULL).unwrap();
        assert_eq!(full.missing(), [""; 0]);
        assert_eq!(full.seeds().len(), 5);
        assert_eq!(full.seeds()[0].addr, "8.8.1.1:19333".parse().unwrap());
        assert_eq!(full.seeds()[0].operator.as_deref(), Some("ann"));
        // A name without a number, an easy target, no date and no first nodes (three times).
        assert_eq!(Testnet::read(EASY).unwrap().missing().len(), 6);
    }

    #[test]
    fn what_a_public_network_misses() {
        for (field, value, part) in [
            ("address", json!("10.0.0.1:19333"), "public address"),
            ("address", json!("8.8.9.9:19333"), "address groups, not 4"),
            ("operator", json!("ann"), "operators, not 4"),
            ("asn", json!(64500), "(ASN), not 4"),
        ] {
            let file = changed(|file| file["seeds"][1][field] = value);
            let missing = Testnet::read(&file).unwrap().missing();
            assert_eq!(missing.len(), 1, "{missing:?}");
            assert!(missing[0].contains(part), "{missing:?}");
        }
    }

    #[test]
    fn what_no_network_may_have() {
        for (file, part) in [
            (changed(|f| f["name"] = json!("testnet-2")), "expects"),
            (changed(|f| f["name"] = json!("mainnet-1")), "no name"),
            (changed(|f| f["genesis_time"] = json!(1)), "expects"),
            (changed(|f| f["genesis_n_bits"] = json!(1)), "canonical"),
            (changed(|f| f["genesis_id"] = json!("00")), "wrong length"),
            (changed(|f| f["extra"] = json!(1)), "unknown field"),
            (changed(|f| f["seeds"][1] = f["seeds"][0].take()), "null"),
            (
                changed(|f| f["seeds"][1] = f["seeds"][0].clone()),
                "is there twice",
            ),
            (
                changed(|f| f["seeds"][0]["address"] = json!("8.8.1.1:0")),
                "no node",
            ),
            (
                changed(|f| f["seeds"][0]["operator"] = json!("")),
                "no operator",
            ),
            (String::new(), "EOF"),
        ] {
            let error = Testnet::read(&file).unwrap_err();
            assert!(error.contains(part), "{part}: {error}");
        }
    }
}
