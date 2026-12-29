//! Messages for the operator of a program that runs for weeks.

use std::fmt::Display;
use std::io::{self, Write};
use std::sync::mpsc::{sync_channel, SyncSender};
use std::sync::OnceLock;

/// Messages that wait for a slow reader. More are dropped.
const MOST_WAITING: usize = 100;

/// Shows a line on the standard error. The caller goes on at once in any case, so this is also right while
/// a lock is held.
///
/// `eprintln!` ends its thread when nobody can read the line, for example because the terminal is closed or
/// the file is on a full disk. And it waits as long as somebody has stopped the terminal.
pub fn tell(line: impl Display) {
    static LINES: OnceLock<SyncSender<String>> = OnceLock::new();
    let lines = LINES.get_or_init(|| {
        let (lines, queue) = sync_channel::<String>(MOST_WAITING);
        // Without this thread the queue is closed, and every message is dropped.
        let _ = std::thread::Builder::new().spawn(move || {
            for line in queue {
                let _ = writeln!(io::stderr(), "{line}");
            }
        });
        lines
    });
    let _ = lines.try_send(line.to_string());
}
