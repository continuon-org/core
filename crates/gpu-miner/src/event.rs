//! What the program says: one JSON object on each line, or text for people.

use serde::Serialize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Activity {
    Mining,
    /// It may work, but has no job.
    Waiting,
    Paused,
}

#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(tag = "event", rename_all = "snake_case")]
pub enum Event {
    Ready {
        device: String,
    },
    Status {
        state: Activity,
        /// Since the start, without the checks of the card.
        hashes: u64,
        /// Since the last status, with the breaks of `--load`. Null if nothing was hashed.
        hashes_per_second: Option<u64>,
        /// Accepted by the pool.
        shares: u64,
        /// In the chain of the miner's node when it got them.
        blocks: u64,
        /// The card's power. Always null: no reading was tested on a card yet.
        watts: Option<f64>,
        /// Why there is no job.
        reason: Option<String>,
    },
    Block {
        height: u64,
        /// What the miner's node said.
        status: String,
    },
    Share {
        accepted: bool,
        reason: Option<String>,
    },
    /// The miner goes on, but somebody should know.
    Warning {
        message: String,
    },
    /// Nothing is hashed from here on.
    Stopping,
    Stopped {
        hashes: u64,
    },
    Error {
        code: &'static str,
        message: String,
    },
}

impl Event {
    pub fn json(&self) -> String {
        serde_json::to_string(self).unwrap_or_default()
    }

    pub fn text(&self) -> String {
        match self {
            Event::Ready { device } => format!("Mining with {device}."),
            Event::Status {
                state,
                hashes,
                hashes_per_second,
                shares,
                blocks,
                reason,
                ..
            } => {
                let state = match state {
                    Activity::Mining => "Mining",
                    Activity::Waiting => "Waiting for work",
                    Activity::Paused => "Paused",
                };
                let speed = hashes_per_second.map_or(String::new(), |speed| {
                    format!(", {:.3} million a second", speed as f64 / 1e6)
                });
                let reason = reason.as_ref().map_or(String::new(), |r| format!(" ({r})"));
                format!(
                    "{state}{reason}: {hashes} hashes{speed}, {blocks} block(s), {shares} share(s)"
                )
            }
            Event::Block { height, status } => format!("Block {height}: {status}"),
            Event::Share { accepted: true, .. } => "Share accepted".into(),
            Event::Share { reason, .. } => {
                format!(
                    "Share refused: {}",
                    reason.as_deref().unwrap_or("no reason")
                )
            }
            Event::Warning { message } => format!("Warning: {message}"),
            Event::Stopping => "Stopping.".into(),
            Event::Stopped { hashes } => format!("Stopped after {hashes} hashes."),
            Event::Error { message, .. } => format!("Error: {message}"),
        }
    }
}
