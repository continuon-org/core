//! The file with the log: one JSON object per line. Lines are only ever added.

use crate::ledger::{Entry, Ledger};
use std::fs::{File, OpenOptions};
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::Path;

pub struct Journal {
    file: File,
    length: u64,
    /// Whether the file may hold lines that a loss of power would take away.
    unsynced: bool,
    #[cfg(test)]
    syncs: u32,
    /// The next sync fails, as on a damaged disk.
    #[cfg(test)]
    pub fail_once: bool,
    /// The disk has no room for another line.
    #[cfg(test)]
    pub full: bool,
}

fn damaged(line: usize, reason: impl std::fmt::Display) -> io::Error {
    let message = format!("line {line} of the log: {reason}");
    io::Error::new(io::ErrorKind::InvalidData, message)
}

/// The lines of a log, each without its end. A line of ours ends with `\n` alone. `str::lines` would
/// also hide a `\r` before it, which belongs to the digest.
pub fn lines(text: &str) -> impl Iterator<Item = &str> {
    text.split_terminator('\n')
}

/// Reads one line of a log.
pub fn parse(line: &str) -> Result<Entry, serde_json::Error> {
    serde_json::from_str(line)
}

impl Journal {
    /// Opens or creates the file and applies what it holds to `ledger`. The lock lasts until the
    /// journal is dropped, so that no second pool writes into the same file.
    ///
    /// A last line without its end was being written when the computer stopped. It is cut off.
    pub fn open(path: &Path, ledger: &mut Ledger) -> io::Result<Journal> {
        let file = OpenOptions::new()
            .read(true)
            .append(true)
            .create(true)
            .open(path)?;
        file.try_lock()
            .map_err(|_| io::Error::other("another pool uses this directory"))?;
        let mut length = 0;
        let mut reader = BufReader::new(&file);
        let mut line = String::new();
        for number in 1.. {
            line.clear();
            let bytes = reader.read_line(&mut line)?;
            if !line.ends_with('\n') {
                break;
            }
            let entry = parse(&line).map_err(|e| damaged(number, e))?;
            ledger.apply(&entry).map_err(|e| damaged(number, e))?;
            length += bytes as u64;
        }
        file.set_len(length)?;
        Ok(Journal {
            file,
            length,
            // The program before may have stopped between a line and its sync.
            unsynced: true,
            #[cfg(test)]
            syncs: 0,
            #[cfg(test)]
            fail_once: false,
            #[cfg(test)]
            full: false,
        })
    }

    /// Bytes in the file.
    pub fn length(&self) -> u64 {
        self.length
    }

    /// Adds one entry. It survives the end of the program, but the loss of power only after
    /// [`Journal::sync`].
    pub fn append(&mut self, entry: &Entry) -> io::Result<()> {
        let mut line = serde_json::to_vec(entry)?;
        line.push(b'\n');
        self.unsynced = true;
        #[cfg(test)]
        if self.full {
            return Err(io::ErrorKind::StorageFull.into());
        }
        self.file.write_all(&line)?;
        self.length += line.len() as u64;
        Ok(())
    }

    /// Costs nothing if no line came since the last time. The disk may take milliseconds even without
    /// new data, and anybody can ask for the log as often as they like.
    pub fn sync(&mut self) -> io::Result<()> {
        if self.unsynced {
            #[cfg(test)]
            {
                self.syncs += 1;
                if std::mem::take(&mut self.fail_once) {
                    return Err(io::Error::other("the disk failed"));
                }
            }
            self.file.sync_data()?;
            self.unsynced = false;
        }
        Ok(())
    }

    #[cfg(test)]
    pub fn synced(&self) -> bool {
        !self.unsynced
    }

    /// Whole lines from byte `from` on, about `most` bytes at most.
    pub fn read(&self, from: u64, most: u64) -> io::Result<String> {
        let mut file = &self.file;
        file.seek(SeekFrom::Start(from))?;
        let mut data = Vec::new();
        file.take(most.min(self.length.saturating_sub(from)))
            .read_to_end(&mut data)?;
        let whole = data
            .iter()
            .rposition(|b| *b == b'\n')
            .map_or(0, |at| at + 1);
        data.truncate(whole);
        String::from_utf8(data).map_err(|e| damaged(0, e))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::book::Rules;
    use node_rpc::hex::Hex;

    /// The disk has work once for new lines, and not for each question.
    #[test]
    fn only_new_lines_reach_for_the_disk() {
        let name = format!("mining-pool-journal-{}", std::process::id());
        let path = std::env::temp_dir().join(name);
        let _ = std::fs::remove_file(&path);
        let open = || Journal::open(&path, &mut Ledger::new(&[7; 32], Rules::DEFAULT)).unwrap();
        let mut journal = open();
        let first = Entry::Pool {
            genesis_id: Hex([7; 32]),
            rules: Rules::DEFAULT,
            random: Hex([0; 16]),
            key: None,
        };
        journal.append(&first).unwrap();
        journal.sync().unwrap();
        let before = journal.syncs;
        for _ in 0..3 {
            journal.sync().unwrap();
        }
        assert_eq!(journal.syncs, before);

        journal.append(&Entry::Miner(Hex([1; 32]))).unwrap();
        journal.append(&Entry::Miner(Hex([2; 32]))).unwrap();
        for _ in 0..3 {
            journal.sync().unwrap();
        }
        assert_eq!(journal.syncs, before + 1);
        journal.append(&Entry::Miner(Hex([3; 32]))).unwrap();
        journal.sync().unwrap();
        assert_eq!(journal.syncs, before + 2);

        // This line was not synced before the program stopped. The next one has to do it.
        journal.append(&Entry::Miner(Hex([4; 32]))).unwrap();
        drop(journal);
        let mut journal = open();
        journal.sync().unwrap();
        assert_eq!(journal.syncs, 1);
        drop(journal);
        std::fs::remove_file(&path).unwrap();
    }
}
