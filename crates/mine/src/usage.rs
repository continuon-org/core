//! How long the program has mined, so that a restart does not start a new day.

use crate::{files, Failure, Result};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// Time is written down before it is used, this many seconds at once. A crash or a pause can
/// only make the count too high.
pub const STEP: u64 = 10;
const HOUR: u64 = 3_600;

/// Seconds of mining for each hour since 1970.
type Hours = BTreeMap<u64, u64>;

pub struct Usage {
    path: PathBuf,
    hours: Hours,
}

/// Makes an empty record if there is none that can be read.
pub fn prepare(dir: &Path) -> Result<()> {
    if Usage::open(dir).is_err() {
        files::write(&dir.join(files::USAGE), "{}")?;
    }
    Ok(())
}

impl Usage {
    pub fn open(dir: &Path) -> Result<Self> {
        let path = dir.join(files::USAGE);
        let text = files::read(&path)?.unwrap_or_default();
        let hours = serde_json::from_str(&text).map_err(|_| {
            let message = "the record of the hours is missing or damaged. The owner has to run \
                           this again in their own terminal: continuon-mine allow";
            Failure::new("permission_unusable", message)
        })?;
        Ok(Usage { path, hours })
    }

    /// Seconds in this hour and the 24 before it, so never less than in the last 24 hours. An
    /// hour in the future counts too: the clock was wrong once.
    pub fn seconds(&self, now: u64) -> u64 {
        let first = (now / HOUR).saturating_sub(24);
        let counted = self.hours.range(first..).map(|(_, seconds)| *seconds);
        counted.fold(0, u64::saturating_add)
    }

    /// Whether [`STEP`] more seconds keep the limit.
    pub fn fits(&self, now: u64, hours_per_day: u32) -> bool {
        // All day is no limit. The window above is longer than a day.
        let limit = u64::from(hours_per_day) * HOUR;
        hours_per_day >= 24 || self.seconds(now).saturating_add(STEP) <= limit
    }

    /// Writes [`STEP`] seconds down.
    pub fn take(&mut self, now: u64) -> Result<()> {
        let first = (now / HOUR).saturating_sub(24);
        self.hours.retain(|hour, _| *hour >= first);
        let used = self.hours.entry(now / HOUR).or_default();
        *used = used.saturating_add(STEP);
        let text = serde_json::to_string(&self.hours);
        let text = text.map_err(|e| Failure::new("disk", e.to_string()))?;
        files::write(&self.path, &text)
    }
}
