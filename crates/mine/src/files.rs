//! The small files in the program's directory.

use crate::{Failure, Result};
use std::fs::{File, OpenOptions, TryLockError};
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const PERMIT: &str = "permission.json";
pub const USAGE: &str = "usage.json";
pub const STATUS: &str = "status.json";
/// What `pause`, `resume` and `stop` ask of the running program.
pub const REQUEST: &str = "request";
pub const WALLET: &str = "wallet.txt";
/// What was wrong with the log of the owner's pool. While it is there, nothing mines in that pool.
pub const POOL_FAULT: &str = "pool-fault.txt";
/// The copy of a network file that the owner has chosen.
pub const NETWORK: &str = "network.json";
/// Locked while the program mines or waits to.
const LOCK: &str = "lock";
/// More than any of these files has.
const MAX_BYTES: u64 = 1 << 16;

fn failed(path: &Path, e: impl std::fmt::Display) -> Failure {
    Failure::new("disk", format!("{}: {e}", path.display()))
}

/// The directory if nobody names another one.
pub fn default_dir() -> Option<PathBuf> {
    Some(std::env::home_dir()?.join(".continuon-mine"))
}

/// Makes the directory. Only its owner can look into it, because the wallet is there.
pub fn make_dir(dir: &Path) -> Result<()> {
    let mut builder = std::fs::DirBuilder::new();
    std::os::unix::fs::DirBuilderExt::mode(builder.recursive(true), 0o700);
    builder.create(dir).map_err(|e| failed(dir, e))
}

/// The file's text, or `None` if there is no such file.
pub fn read(path: &Path) -> Result<Option<String>> {
    let file = match File::open(path) {
        Ok(file) => file,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(failed(path, e)),
    };
    let mut text = String::new();
    let read = file.take(MAX_BYTES).read_to_string(&mut text);
    read.map_err(|e| failed(path, e))?;
    Ok(Some(text))
}

/// Replaces the file. After a crash it has the old text or the new one.
pub fn write(path: &Path, text: &str) -> Result<()> {
    // Commands can write at the same time.
    let new = path.with_extension(format!("new-{}", std::process::id()));
    let written = File::create(&new).and_then(|mut file| {
        file.write_all(text.as_bytes())?;
        file.sync_all()
    });
    let written = written.and_then(|()| std::fs::rename(&new, path));
    written.map_err(|e| failed(path, e))
}

pub fn remove(path: &Path) -> Result<()> {
    match std::fs::remove_file(path) {
        Err(e) if e.kind() != ErrorKind::NotFound => Err(failed(path, e)),
        _ => Ok(()),
    }
}

/// The lock of the directory, held until the file is dropped, or `None` if another program has it.
pub fn lock(dir: &Path) -> Result<Option<File>> {
    let path: PathBuf = dir.join(LOCK);
    let file = OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&path)
        .map_err(|e| failed(&path, e))?;
    // Commands that only look hold it for a moment too.
    for _ in 0..20 {
        match file.try_lock() {
            Ok(()) => return Ok(Some(file)),
            Err(TryLockError::WouldBlock) => std::thread::sleep(Duration::from_millis(10)),
            Err(TryLockError::Error(e)) => return Err(failed(&path, e)),
        }
    }
    Ok(None)
}
