//! What the owner of the computer has allowed.

use crate::computer::{Computer, Host};
use crate::network::TestNetwork;
use crate::{files, Failure, Result};
use serde::{Deserialize, Serialize};
use std::path::Path;
use wallet::text::Address;

pub const VERSION: u32 = 3;

/// Written by [`crate::allow`] only.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Permit {
    pub version: u32,
    /// [`Computer::id`].
    pub computer: String,
    /// The cloud on which the owner says that mining is allowed.
    pub cloud: Option<String>,
    pub network: TestNetwork,
    /// Who gets the coins. The owner has seen it, and nobody else can choose another one.
    pub address: String,
    /// The local port of the pool to mine in. Without one it mines alone. A pool decides who gets the coins
    /// of a block, so nobody else can choose one either.
    pub pool: Option<u16>,
    /// What the card draws at full load, as the owner says. Nothing measures it yet.
    pub card_watts: u32,
    /// The most that it may draw on average while it mines.
    pub max_watts: u32,
    /// Of mining, in any 24 hours.
    pub hours_per_day: u32,
    /// For one kWh, in the owner's currency.
    pub price: Option<f64>,
    pub given_unix: u64,
}

impl Permit {
    /// Says what is wrong with the numbers.
    pub fn check_limits(&self) -> std::result::Result<(), &'static str> {
        if !(1..=10_000).contains(&self.card_watts) {
            return Err("the card's watts must be between 1 and 10,000");
        }
        if self.max_watts > self.card_watts || self.load() == 0 {
            return Err("the most watts must be between 1% and 100% of the card's watts");
        }
        if !(1..=24).contains(&self.hours_per_day) {
            return Err("the hours must be between 1 and 24 a day");
        }
        if self.pool == Some(0) {
            return Err("the port of the pool must not be 0");
        }
        if self.price.is_some_and(|p| !(0.0..=1_000.0).contains(&p)) {
            return Err("the price of a kWh must be between 0 and 1,000");
        }
        Ok(())
    }

    /// The percentage of the time that the card may work, so that its average draw keeps the limit.
    pub fn load(&self) -> u32 {
        (u64::from(self.max_watts) * 100 / u64::from(self.card_watts.max(1))) as u32
    }

    /// The most electricity that the card uses in a day.
    pub fn kwh_per_day(&self) -> f64 {
        f64::from(self.max_watts) * f64::from(self.hours_per_day) / 1000.0
    }

    pub fn cost_per_day(&self) -> Option<f64> {
        Some(self.kwh_per_day() * self.price?)
    }
}

/// Fails where nobody may mine, whatever the owner says.
pub fn host(computer: &Computer) -> Result<Option<String>> {
    match computer.host() {
        Host::Own => Ok(None),
        Host::Cloud(name) => Ok(Some(name)),
        Host::NoMining(name) => Err(Failure::new(
            "mining_forbidden_here",
            format!(
                "{name} is set, so this looks like CI or a hosted sandbox. Their terms forbid \
                 mining. Use a computer that you own"
            ),
        )),
    }
}

/// The owner's permission, if it is good for this computer now. **Nothing may be hashed before
/// this has succeeded.**
pub fn check(dir: &Path, computer: &Computer) -> Result<Permit> {
    let cloud = host(computer)?;
    let unusable = |reason: &str| {
        let message = format!(
            "{reason}. The owner has to run this again in their own terminal: continuon-mine allow"
        );
        Failure::new("permission_unusable", message)
    };
    let text = files::read(&dir.join(files::PERMIT))?.ok_or_else(|| {
        let message = "the owner of this computer has not allowed mining. They have to run this \
                       in their own terminal: continuon-mine allow --local --card-watts <W> \
                       --max-watts <W> --hours <1-24> --price <for one kWh>. --local is the test \
                       network of this computer. Without it, it is the public one, once that is open";
        Failure::new("permission_missing", message)
    })?;
    let permit: Permit =
        serde_json::from_str(&text).map_err(|_| unusable("the permission cannot be read"))?;
    if permit.version != VERSION || !permit.network.is_valid() {
        return Err(unusable("the permission is for another version or network"));
    }
    permit.check_limits().map_err(unusable)?;
    if Address::parse_for(permit.network.addresses(), &permit.address).is_err() {
        return Err(unusable("the address in the permission is wrong"));
    }
    if permit.computer != computer.id()? {
        return Err(unusable("the permission is for another computer"));
    }
    if cloud.is_some() && permit.cloud != cloud {
        return Err(unusable(
            "this is a cloud, and the owner has not confirmed that its provider allows mining",
        ));
    }
    if let (Some(port), Some(fault)) = (permit.pool, files::read(&dir.join(files::POOL_FAULT))?) {
        let message = format!(
            "nothing mines in the pool on port {port} any more, because of its log: {fault}. The owner \
             decides what to do, and has to run this again in their own terminal: continuon-mine allow"
        );
        return Err(Failure::new("owner_needed", message));
    }
    Ok(permit)
}
