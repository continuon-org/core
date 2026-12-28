//! From which addresses miners have worked lately, so that they are no newcomers after a new start of the
//! pool. Without it, all of them wait together for the part of the line that strangers share.
//!
//! The file only helps those in it. A damaged one, or none, is as if nobody had worked.

use node::p2p::budget::Payer;
use node_rpc::hex;
use std::collections::BTreeMap;
use std::fs::OpenOptions;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// The name of the file in the pool's directory.
pub const WORKED_NAME: &str = "worked-lately.json";

/// Of the computer, in seconds since 1970.
pub fn clock() -> u64 {
    let since = SystemTime::now().duration_since(UNIX_EPOCH);
    since.map_or(0, |time| time.as_secs())
}

pub struct Worked(PathBuf);

impl Worked {
    pub fn of(directory: &Path) -> Worked {
        Worked(directory.join(WORKED_NAME))
    }

    /// How long ago a share from each address counted, if that is at most `longest`.
    pub fn read(&self, clock: u64, longest: Duration) -> BTreeMap<Payer, Duration> {
        let text = std::fs::read(&self.0).unwrap_or_default();
        let times: BTreeMap<String, u64> = serde_json::from_slice(&text).unwrap_or_default();
        let times = times.iter().filter_map(|(from, at)| {
            // A time in the future means that the clock was set back.
            let ago = Duration::from_secs(clock.checked_sub(*at)?);
            let from = hex::decode(from)?;
            let from = match from.len() {
                4 => Payer::V4(from.try_into().ok()?),
                _ => Payer::V6(from.try_into().ok()?),
            };
            (ago <= longest).then_some((from, ago))
        });
        times.collect()
    }

    /// Replaces the file in one step. Only this user can read it, because it says where the miners are.
    pub fn write(&self, clock: u64, ago: &BTreeMap<Payer, Duration>) -> io::Result<()> {
        let times = ago.iter().map(|(from, ago)| {
            let from = match from {
                Payer::V4(bytes) => hex::encode(bytes),
                Payer::V6(bytes) => hex::encode(bytes),
            };
            (from, clock.saturating_sub(ago.as_secs()))
        });
        let times: BTreeMap<String, u64> = times.collect();
        let new = self.0.with_extension("new");
        // One that an earlier run left could have other permissions.
        let _ = std::fs::remove_file(&new);
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
        options
            .open(&new)?
            .write_all(&serde_json::to_vec(&times)?)?;
        std::fs::rename(&new, &self.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn who_worked_lately_comes_back() {
        let name = format!("mining-pool-worked-{}", std::process::id());
        let place = std::env::temp_dir().join(name);
        std::fs::create_dir(&place).unwrap();
        let (file, seconds) = (Worked::of(&place), Duration::from_secs);
        let read = |clock| file.read(clock, seconds(3_600));
        assert!(read(10_000).is_empty());

        let (v4, v6) = (
            Payer::V4([192, 0, 2, 1]),
            Payer::V6([32, 1, 13, 184, 0, 0, 0, 7]),
        );
        let worked = BTreeMap::from([(v4, seconds(0)), (v6, seconds(600))]);
        for _ in 0..2 {
            // The program was killed before it could rename this one.
            std::fs::write(place.join("worked-lately.new"), "{").unwrap();
            file.write(10_000, &worked).unwrap();
        }
        // 50 minutes later, both are within the hour, and then only one.
        let later = BTreeMap::from([(v4, seconds(3_000)), (v6, seconds(3_600))]);
        assert_eq!(read(13_000), later);
        assert_eq!(read(13_001), BTreeMap::from([(v4, seconds(3_001))]));
        assert!(read(9_000).is_empty(), "the clock was set back");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&file.0).unwrap().permissions().mode();
            assert_eq!(mode & 0o777, 0o600);
        }

        let text = std::fs::read(&file.0).unwrap();
        for damaged in [
            &text[..text.len() - 1],
            b"{\"c0\":9999,\"zz\":9999}",
            b"",
            b"[]",
        ] {
            std::fs::write(&file.0, damaged).unwrap();
            assert!(read(10_000).is_empty());
        }
        std::fs::remove_dir_all(&place).unwrap();
    }
}
