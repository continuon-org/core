//! The file that defines a public test network or a rehearsal of one: its genesis block and its first
//! nodes. `tools/genesis-beacon/testnet.py` writes it, and `docs/testnet.md` explains it.

use core_types::asert::{compress, MAX_TARGET, TARGET_SPACING_SECS};
use core_types::u256::U256;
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

/// The block rules of this program. It goes up by one with every change of them, here and in
/// `testnet.py`, so that no program runs a round with other rules. A test below holds the version
/// of the specification that it belongs to.
pub const RULES: u32 = 1;

/// The fewest first nodes, operators, address groups and network operators of a public network
/// (`docs/p2p-wire.md` §10).
const SEEDS: usize = 5;
/// A public network starts at least this many times too hard for the measured speed.
const SAFETY: u64 = 10;
const MAX_SAFETY: u64 = 1_000_000;
/// A public network opens at most this long after the date of its list of first nodes, in seconds: eight
/// weeks. So a wrong year or most wrong months are found without a clock.
const LIST_AGE: u64 = 56 * DAY;
const DAY: u64 = 86_400;
const MAX_OPERATOR: usize = 32;
/// `n_bits` of a target of about `2^224`. A block needs `2^32` hashes there, which a graphics card does
/// in seconds.
const TOO_EASY: u32 = 0x1d00_ffff;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    /// [`Testnet::read`] has compared it already.
    #[serde(rename = "rules")]
    _rules: u32,
    name: String,
    genesis_time: u64,
    /// Measured hashes a second that will surely mine, and how many times too hard it starts for them.
    hashrate: u64,
    safety: u64,
    genesis_n_bits: u32,
    genesis_id: Hex<Hash32>,
    spec_manifest_sha256: Option<Hex<Hash32>>,
    /// The date of the list below.
    seeds_as_of: Option<String>,
    seeds: Vec<FirstNode>,
}

/// Read before the rest, because a file for other rules can have other fields too.
#[derive(Deserialize)]
struct RulesOnly {
    rules: u32,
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
    pub hashrate: u64,
    pub safety: u64,
    pub seeds_as_of: Option<String>,
    seeds: Vec<FirstNode>,
}

/// `GENESIS_NBITS` of wave 2 §6.2, as `first_n_bits` of `testnet.py`.
fn first_n_bits(hashrate: u64, safety: u64) -> Option<u32> {
    if hashrate == 0 || !(1..=MAX_SAFETY).contains(&safety) {
        return None;
    }
    // Below 2^91. It is no power of two, so 2^256 and 2^256 - 1 give the same quotient.
    let hashes = u128::from(hashrate) * u128::from(safety) * TARGET_SPACING_SECS.unsigned_abs();
    let (target, _) = U256::MAX.div_rem(&U256([hashes as u64, (hashes >> 64) as u64, 0, 0]))?;
    let target = target.checked_sub(&U256::ONE)?;
    Some(compress(&target.min(MAX_TARGET)))
}

/// The date of a Unix time, by the algorithm `civil_from_days` of Howard Hinnant.
fn date(unix: u64) -> String {
    let days = unix / DAY + 719_468;
    let (era, day) = (days / 146_097, days % 146_097);
    let year = (day - day / 1_460 + day / 36_524 - day / 146_096) / 365;
    let day = day - (365 * year + year / 4 - year / 100);
    // Years start in March here.
    let month = (5 * day + 2) / 153;
    let day = day - (153 * month + 2) / 5 + 1;
    let month = if month < 10 { month + 3 } else { month - 9 };
    let year = era * 400 + year + u64::from(month <= 2);
    format!("{year:04}-{month:02}-{day:02}")
}

/// A Unix time for people, such as `2027-01-20 16:00:00 UTC`.
pub fn utc(unix: u64) -> String {
    let (hours, rest) = (unix % DAY / 3_600, unix % 3_600);
    format!(
        "{} {hours:02}:{:02}:{:02} UTC",
        date(unix),
        rest / 60,
        rest % 60
    )
}

/// The Unix time at which this day starts, if the text is a date such as 2027-01-13.
fn day_start(text: &str) -> Option<u64> {
    let year: u64 = text.get(..4)?.parse().ok()?;
    // The day lies in the 366 days after this one, or there is no such day.
    let first = year.checked_sub(1970)? * 365;
    let leap_days = (year - 1970) / 4;
    let days = first..first + leap_days + 367;
    days.map(|day| day * DAY).find(|&at| date(at) == text)
}

/// Only plain names are shown, so that a false file cannot write over what the program says.
fn is_plain(name: &str) -> bool {
    let plain = |c: u8| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-';
    (1..=MAX_OPERATOR).contains(&name.len()) && name.bytes().all(plain)
}

impl Testnet {
    /// Fails too if the genesis block does not have the ID in the file, or its difficulty is not the
    /// one for the speed in the file.
    pub fn read(file: &str) -> Result<Self, String> {
        if let Ok(RulesOnly { rules }) = serde_json::from_str(file) {
            if rules != RULES {
                return Err(format!(
                    "the file is for block rules {rules}, and this program has block rules {RULES}. \
                     Use the release for that round"
                ));
            }
        }
        let file: File = serde_json::from_str(file).map_err(|e| {
            // The message can repeat a part of the file.
            let shown = |c: char| {
                if c == ' ' || c.is_ascii_graphic() {
                    c
                } else {
                    '?'
                }
            };
            let why: String = e.to_string().chars().map(shown).collect();
            format!("not a network file: {why}")
        })?;
        let name = TestnetName::new(&file.name)
            .ok_or_else(|| format!("{:?} is no name of a test network", file.name))?;
        let numbered = file.name["testnet-".len()..]
            .bytes()
            .all(|b| b.is_ascii_digit());
        let first_text = match file.spec_manifest_sha256 {
            Some(Hex(hash)) => FirstText::BoundTestnet(name.clone(), hash),
            None if numbered => {
                return Err("a numbered test network needs spec_manifest_sha256".into());
            }
            None => FirstText::Testnet(name.clone()),
        };
        let config = NetworkConfig {
            genesis_time: file.genesis_time,
            genesis_n_bits: file.genesis_n_bits,
            first_text,
            expected_genesis_id: file.genesis_id.0,
        };
        config.genesis_block().map_err(|e| e.to_string())?;
        if first_n_bits(file.hashrate, file.safety) != Some(file.genesis_n_bits) {
            return Err("the first difficulty is not the one for this hashrate and safety".into());
        }
        if let Some(date) = &file.seeds_as_of {
            if day_start(date).is_none() {
                return Err(format!(
                    "seeds_as_of is {date:?}, no date such as 2027-01-13"
                ));
            }
        }
        let mut addresses = BTreeSet::new();
        for seed in &file.seeds {
            let at = seed.address;
            if at.ip().is_unspecified() || at.port() == 0 {
                return Err(format!("no node can be reached at {at}"));
            }
            if !is_plain(&seed.operator) {
                return Err(format!(
                    "the operator of {at} must be up to {MAX_OPERATOR} of a-z, 0-9 and -"
                ));
            }
            if !addresses.insert(at) {
                return Err(format!("the first node {at} is there twice"));
            }
        }
        Ok(Testnet {
            name,
            config,
            hashrate: file.hashrate,
            safety: file.safety,
            seeds_as_of: file.seeds_as_of,
            seeds: file.seeds,
        })
    }

    pub fn manifest(&self) -> Option<&Hash32> {
        match &self.config.first_text {
            FirstText::BoundTestnet(_, digest) => Some(digest),
            _ => None,
        }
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
        if self.safety < SAFETY {
            missing.push(format!(
                "a start {SAFETY} times too hard, not {}",
                self.safety
            ));
        }
        match self.seeds_as_of.as_deref().and_then(day_start) {
            None => missing.push("the date of the list of first nodes".to_owned()),
            Some(day) if !(day..=day + LIST_AGE).contains(&self.config.genesis_time) => {
                missing.push(format!(
                    "an opening in the {} days after the date of the first nodes",
                    LIST_AGE / DAY
                ));
            }
            Some(_) => {}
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

    /// The file has documentation addresses, which no public network may have. Public ones belong to
    /// somebody, so they are only here, where no node runs.
    fn changed(change: impl FnOnce(&mut Value)) -> String {
        let mut file: Value = serde_json::from_str(FULL).unwrap();
        for (seed, at) in ["8.8.1.1", "9.9.1.1", "11.1.1.1", "12.1.1.1", "[2600:1::1]"]
            .iter()
            .enumerate()
        {
            file["seeds"][seed]["address"] = json!(format!("{at}:19333"));
        }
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
        let documentation = Testnet::read(FULL).unwrap().missing();
        assert!(documentation
            .iter()
            .any(|m| m.contains("instead of 192.0.2.1")));
        let full = Testnet::read(&changed(|_| {})).unwrap();
        assert_eq!(full.missing(), [""; 0]);
        assert_eq!(full.seeds().len(), 5);
        assert_eq!(full.seeds()[0].addr, "8.8.1.1:19333".parse().unwrap());
        assert_eq!(full.seeds()[0].operator.as_deref(), Some("ann"));
        // A name without a number, an easy target, no safety, no date and no first nodes (three times).
        assert_eq!(Testnet::read(EASY).unwrap().missing().len(), 7);
    }

    #[test]
    fn numbered_round_binds_the_manifest() {
        let full = Testnet::read(FULL).unwrap();
        assert!(full.manifest().is_some());
        assert!(Testnet::read(EASY).unwrap().manifest().is_none());
        let absent = changed(|f| drop(f.as_object_mut().unwrap().remove("spec_manifest_sha256")));
        assert!(Testnet::read(&absent)
            .unwrap_err()
            .contains("needs spec_manifest_sha256"));
        for (digest, reason) in [
            (Value::Null, "needs spec_manifest_sha256"),
            (json!("00"), "wrong length"),
            (json!("00".repeat(32)), "expects"),
        ] {
            let file = changed(|f| f["spec_manifest_sha256"] = digest);
            assert!(Testnet::read(&file).unwrap_err().contains(reason));
        }
    }

    /// If this fails, the specification has a new version. If a block rule changed, raise `RULES`
    /// here and in `testnet.py` too. If not, only the version below changes.
    #[test]
    fn the_number_belongs_to_the_specification() {
        let spec = include_str!("../../../rfcs/specs/wave2-tier1-consensus.md");
        let version = spec.split("- **Version:** `").nth(1).unwrap();
        let version = version.split('`').next().unwrap();
        assert_eq!((RULES, version), (1, "v5.10"));
    }

    /// The expected values are those of `date -u`.
    #[test]
    fn dates() {
        for (unix, text) in [
            (0, "1970-01-01 00:00:00 UTC"),
            (951_782_399, "2000-02-28 23:59:59 UTC"),
            (951_782_400, "2000-02-29 00:00:00 UTC"),
            (951_868_800, "2000-03-01 00:00:00 UTC"),
            (1_800_460_800, "2027-01-20 16:00:00 UTC"),
            (4_107_542_400, "2100-03-01 00:00:00 UTC"),
        ] {
            assert_eq!(utc(unix), text);
            assert_eq!(day_start(&text[..10]), Some(unix / DAY * DAY), "{text}");
        }
        assert_eq!(day_start("2027-12-31"), Some(1_830_211_200));
        assert_eq!(day_start("2028-12-31"), Some(1_861_833_600));
        for text in [
            "",
            "soon",
            "2027-1-13",
            "2027-02-29",
            "2100-02-29",
            "2027-13-01",
            "2027-01-32",
            "2027-01-00",
            "1969-12-31",
            "2027-01-13 ",
            "+027-01-13",
            "202é-01-13",
        ] {
            assert_eq!(day_start(text), None, "{text}");
        }
    }

    /// Changes what is in the genesis block, and gives the file the ID that belongs to it.
    fn with_new_id(change: impl FnOnce(&mut Value)) -> String {
        let file = changed(change);
        let error = Testnet::read(&file).unwrap_err();
        let id = error
            .split("genesis ID ")
            .nth(1)
            .unwrap()
            .get(..64)
            .unwrap();
        let mut file: Value = serde_json::from_str(&file).unwrap();
        file["genesis_id"] = json!(id);
        file.to_string()
    }

    /// Each mistake that `docs/testnet.md` warns about.
    #[test]
    fn a_public_network_opens_soon_and_hard() {
        let one = |file: &str| {
            let mut missing = Testnet::read(file).unwrap().missing();
            assert_eq!(missing.len(), 1, "{missing:?}");
            missing.remove(0)
        };
        // The list is of 2027-01-13.
        let first = 1_799_798_400;
        for (opens, is_fine) in [
            (0, false),
            (1_768_924_800, false), // 2026-01-20 16:00, the wrong year
            (first - 1, false),
            (first, true),
            (first + 56 * 86_400, true),
            (first + 56 * 86_400 + 1, false),
            (1_831_996_800, false), // 2028-01-20 16:00
        ] {
            let file = with_new_id(|f| f["genesis_time"] = json!(opens));
            if is_fine {
                assert_eq!(Testnet::read(&file).unwrap().missing(), [""; 0]);
            } else {
                assert!(one(&file).contains("an opening in the 56 days"), "{opens}");
            }
        }
        // The same first difficulty with a safety that is too low, so the ID stays.
        let file = changed(|f| {
            f["hashrate"] = json!(34_000_000_000_u64);
            f["safety"] = json!(1);
        });
        assert!(one(&file).contains("10 times too hard, not 1"));
        // By hand: 2^256 / (2^21 * 2^4 * 120) = 2^228 / 15 = 0x1111... (57 digits, 29 bytes).
        let file = with_new_id(|f| {
            f["hashrate"] = json!(1 << 21);
            f["safety"] = json!(16);
            f["genesis_n_bits"] = json!(0x1d01_1111);
        });
        assert!(one(&file).contains("for graphics cards"));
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
            (
                changed(|f| f["rules"] = json!(0)),
                "for block rules 0, and this program has block rules 1",
            ),
            // The rules come first, whatever else a later file has.
            (
                changed(|f| (f["rules"], f["extra"]) = (json!(2), json!(1))),
                "for block rules 2,",
            ),
            (changed(|f| f["rules"] = json!("1")), "invalid type"),
            (
                changed(|f| drop(f.as_object_mut().unwrap().remove("rules"))),
                "missing field `rules`",
            ),
            (changed(|f| f["extra"] = json!(1)), "unknown field"),
            (changed(|f| f["\u{1b}[2J\n"] = json!(1)), "`?[2J?`"),
            (changed(|f| f["hashrate"] = json!(1)), "first difficulty"),
            (changed(|f| f["hashrate"] = json!(0)), "first difficulty"),
            (changed(|f| f["safety"] = json!(0)), "first difficulty"),
            (changed(|f| f["seeds_as_of"] = json!("soon")), "no date"),
            (changed(|f| f["seeds_as_of"] = json!("")), "no date"),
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
                changed(|f| f["seeds"][0]["address"] = json!("0.0.0.0:19333")),
                "no node",
            ),
            (String::new(), "EOF"),
        ] {
            let error = Testnet::read(&file).unwrap_err();
            assert!(error.contains(part), "{part}: {error}");
        }
        let longest = "a".repeat(32);
        for name in [
            "",
            " ",
            "Ann",
            "ann\n",
            "\u{1b}[2J",
            "änn",
            &format!("{longest}a"),
        ] {
            let file = changed(|f| f["seeds"][0]["operator"] = json!(name));
            let error = Testnet::read(&file).unwrap_err();
            assert!(error.contains("the operator of 8.8.1.1:19333"), "{error}");
        }
        assert!(Testnet::read(&changed(|f| f["seeds"][0]["operator"] = json!(longest))).is_ok());
    }
}
