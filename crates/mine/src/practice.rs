//! A miner for the local test network that uses the processor and the interface of
//! `continuon-gpu-miner`. It shows how the one command works on a computer without a graphics card.
//!
//! It is of no use anywhere else: it gives up on a block after [`TRIES`] tries, while the easiest
//! target needs 16 on average.

use core_types::u256::U256;
use core_types::Hash32;
use node_rpc::client::call;
use node_rpc::hex::Hex;
use node_rpc::mining::solve;
use serde::Deserialize;
use serde_json::{json, Value};
use std::io::{BufRead, Write};
use std::net::{Ipv4Addr, SocketAddr};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::Duration;
use wallet::keys::Network;
use wallet::text::Address;

/// Most blocks of one run on the local test network.
pub const MOST_BLOCKS: u32 = 1_000;
const TRIES: u64 = 100_000;
/// Between two blocks, so that a person can watch, and so that the disk does not fill.
const PAUSE: Duration = Duration::from_millis(100);
/// Without a job it tries again after this.
const WAIT: Duration = Duration::from_secs(1);

pub struct Job {
    pub to: String,
    pub node: u16,
    pub count: u32,
}

#[derive(Deserialize)]
struct Template {
    height: u64,
    target: Hex<Hash32>,
    block: Hex<Vec<u8>>,
}

#[derive(Deserialize)]
struct Submitted {
    status: String,
}

fn say(event: &Value) {
    let _ = writeln!(std::io::stdout(), "{event}");
}

/// Reads commands on standard input and mines, until the count is reached or it should stop.
pub fn mine(job: &Job) -> Result<(), String> {
    let to = Address::parse_for(Network::Regtest, &job.to);
    let to = to.map_err(|e| format!("{}: {e}", job.to))?;
    if !(1..=MOST_BLOCKS).contains(&job.count) {
        return Err(format!("the count must be between 1 and {MOST_BLOCKS}"));
    }
    let node: SocketAddr = (Ipv4Addr::LOCALHOST, job.node).into();
    let payee = json!({ "locking_digest": Hex(to.locking_digest) });
    let (lines, commands) = mpsc::channel();
    // It ends with the input, which ends when the program that started this one is gone.
    std::thread::spawn(move || {
        let input = std::io::stdin().lock().lines().map_while(Result::ok);
        input.for_each(|line| drop(lines.send(line)));
    });

    say(&json!({ "event": "ready", "device": "the processor, for practice only" }));
    let (mut blocks, mut state, mut wait) = (0, "paused", Duration::ZERO);
    let status = |state: &str, blocks: u32, reason: Option<&str>| {
        say(
            &json!({ "event": "status", "state": state, "hashes": null, "blocks": blocks,
                     "shares": 0, "watts": null, "reason": reason }),
        );
    };
    status(state, blocks, None);
    while blocks < job.count {
        let patience = if state == "paused" { WAIT } else { wait };
        match commands.recv_timeout(patience).as_deref() {
            Ok("resume") => state = "mining",
            Ok("pause") => state = "paused",
            Ok("stop") | Err(RecvTimeoutError::Disconnected) => break,
            Ok(_) => continue,
            Err(RecvTimeoutError::Timeout) if state == "paused" => {
                status(state, blocks, None);
                continue;
            }
            Err(RecvTimeoutError::Timeout) => {
                let mined = one_block(node, &payee);
                wait = if mined.is_ok() { PAUSE } else { WAIT };
                match mined {
                    Ok(event) => {
                        blocks += 1;
                        say(&event);
                    }
                    Err(reason) => status("waiting", blocks, Some(&reason)),
                }
                continue;
            }
        }
        status(state, blocks, None);
    }
    say(&json!({ "event": "stopping" }));
    say(&json!({ "event": "stopped", "hashes": null }));
    Ok(())
}

fn one_block(node: SocketAddr, payee: &Value) -> Result<Value, String> {
    let template: Template = call(node, "getblocktemplate", payee).map_err(|e| e.to_string())?;
    let (mut block, target) = (template.block.0, U256::from_be_bytes(&template.target.0));
    if !solve(&mut block, &target, TRIES) {
        return Err("the target is too hard for this practice miner".into());
    }
    let submitted: Submitted =
        call(node, "submitblock", json!({ "block": Hex(block) })).map_err(|e| e.to_string())?;
    Ok(json!({ "event": "block", "height": template.height, "status": submitted.status }))
}
