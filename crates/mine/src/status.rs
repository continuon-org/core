//! The commands that look at a running program or ask something of it. None of them hashes.

use crate::computer::{Computer, Host};
use crate::run::{limits, LAST_CHECK};
use crate::{files, permit, Failure, Result};
use serde_json::{json, Value};
use std::path::Path;
use std::time::{Duration, Instant};

/// For the miner to pause, or for everything to stop. The miner may check a pool's log first.
const PAUSE: Duration = Duration::from_secs(15);
const STOP: Duration = LAST_CHECK.saturating_add(Duration::from_secs(100));

fn is_running(dir: &Path) -> Result<bool> {
    Ok(dir.exists() && files::lock(dir)?.is_none())
}

fn last_status(dir: &Path) -> Result<Value> {
    let text = files::read(&dir.join(files::STATUS))?.unwrap_or_default();
    Ok(serde_json::from_str(&text).unwrap_or_default())
}

/// Everything an agent needs to know before its next step. `node` is the program `continuon-node`.
pub fn status(dir: &Path, computer: &Computer, node: &Path) -> Result<Value> {
    let running = is_running(dir)?;
    let permit = permit::check(dir, computer).and_then(|permit| {
        permit.network.check_round(node)?;
        Ok(permit)
    });
    let next = match (&permit, running) {
        (Err(failure), _) => failure.message.clone(),
        (Ok(_), true) => "continuon-mine stop, pause or resume".into(),
        (Ok(_), false) => "continuon-mine start".into(),
    };
    let host = match computer.host() {
        Host::Own => json!("no sign of a cloud"),
        Host::Cloud(name) => json!(format!("cloud: {name}")),
        Host::NoMining(name) => json!(format!("no mining here: {name} is set")),
    };
    Ok(json!({
        "running": running,
        "network": permit.as_ref().ok().map(|permit| &permit.network),
        "coins_have_value": false,
        "computer": host,
        "allowed": permit.is_ok(),
        "problem": permit.as_ref().err().map(|failure| failure.code),
        "limits": permit.as_ref().ok().map(limits),
        "address": permit.as_ref().ok().map(|permit| &permit.address),
        "pool_port": permit.as_ref().ok().map(|permit| permit.pool),
        "last_status": last_status(dir)?,
        "next": next,
    }))
}

/// Asks the running program to `pause`, `resume` or `stop`, and waits until it has.
pub fn ask(dir: &Path, request: &'static str) -> Result<Value> {
    if !is_running(dir)? {
        if request == "stop" {
            return Ok(json!({ "running": false }));
        }
        return Err(Failure::new("not_running", "nothing is running"));
    }
    files::write(&dir.join(files::REQUEST), request)?;
    let patience = if request == "stop" { STOP } else { PAUSE };
    let until = Instant::now() + patience;
    while Instant::now() < until {
        std::thread::sleep(Duration::from_millis(100));
        let running = is_running(dir)?;
        let status = last_status(dir)?;
        let state = status["state"].as_str().unwrap_or_default();
        let done = match request {
            "stop" => !running,
            "pause" => state == "paused",
            _ => state != "paused" || status["reason"] != "asked_to_pause",
        };
        if done || !running {
            return Ok(json!({ "running": running, "last_status": status }));
        }
    }
    let message = format!("it did not {request} in {} seconds", patience.as_secs());
    Err(Failure::new("no_answer", message))
}

/// Takes the permission back. A running program sees it within about a second and stops.
pub fn revoke(dir: &Path) -> Result<Value> {
    files::remove(&dir.join(files::PERMIT))?;
    ask(dir, "stop")
}
