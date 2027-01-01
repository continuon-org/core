//! `start`: runs a node and a miner, and keeps the miner within the owner's limits.
//!
//! The miner is a process of its own with the interface of `continuon-gpu-miner`: it reads
//! `resume`, `pause` and `stop` on standard input, and writes one JSON object on each line. It
//! starts paused, and it stops when its input ends. So it never outlives this program, whatever
//! happens to it.

use crate::computer::Computer;
use crate::network::TestNetwork;
use crate::permit::{self, Permit};
use crate::practice::MOST_BLOCKS;
use crate::usage::{Usage, STEP};
use crate::{files, Failure, Result};
use node_rpc::client::{call, CallError};
use node_rpc::hex::Hex;
use serde::Deserialize;
use serde_json::{json, Value};
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::net::{Ipv4Addr, SocketAddr};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// How often the limits are looked at.
const TICK: Duration = Duration::from_millis(200);
/// How often the permission is read again.
const LOOK_EVERY: Duration = Duration::from_secs(1);
/// How often a status is printed if nothing changes.
const TELL_EVERY: Duration = Duration::from_secs(10);
/// The miner must have stopped hashing after this. Otherwise it is ended.
const OBEY: Duration = Duration::from_secs(10);
/// It writes a status every 5 seconds.
const SILENCE: Duration = Duration::from_secs(30);
/// For its check of a pool's log after it has stopped hashing. A copy can take 10 minutes with a
/// slow pool, and there are two if one of those in between is under way.
pub(crate) const LAST_CHECK: Duration = Duration::from_secs(1500);
/// From the end of its output to the end of the miner.
const LAST_MOMENT: Duration = Duration::from_secs(2);
/// For a new node to answer.
const NODE_START: Duration = Duration::from_secs(60);
/// For the node to finish its last block and stop.
const NODE_STOP: Duration = Duration::from_secs(60);

pub struct Setup {
    pub dir: PathBuf,
    pub computer: Computer,
    /// The program `continuon-node`.
    pub node: PathBuf,
    pub node_port: u16,
    /// The miner and the arguments before the ones that every miner gets.
    pub miner: Vec<String>,
    pub device: Option<u32>,
    /// It stops after this many blocks, or shares with a pool. Without a number it goes on until it is
    /// stopped, but on the local test network, where a block takes milliseconds, after 10.
    pub count: Option<u32>,
}

pub fn unix_now() -> u64 {
    // A clock before 1970 is wrong, and 0 is as good as any other value then.
    let since = SystemTime::now().duration_since(UNIX_EPOCH);
    since.map_or(0, |time| time.as_secs())
}

/// Prints without ever waiting for the reader: a full pipe must not stop the watch over the miner.
struct Output {
    lines: Option<SyncSender<String>>,
    done: Receiver<()>,
}

impl Output {
    fn new(mut to: impl Write + Send + 'static) -> Self {
        let (lines, queue) = mpsc::sync_channel::<String>(1_000);
        let (ended, done) = mpsc::channel();
        std::thread::spawn(move || {
            for line in queue {
                let _ = writeln!(to, "{line}").and_then(|()| to.flush());
            }
            drop(ended);
        });
        let lines = Some(lines);
        Output { lines, done }
    }

    fn say(&self, event: &Value) {
        if let Some(lines) = &self.lines {
            let _ = lines.try_send(event.to_string());
        }
    }
}

impl Drop for Output {
    fn drop(&mut self) {
        self.lines = None;
        let _ = self.done.recv_timeout(Duration::from_secs(2));
    }
}

/// A node that this program has started. It is stopped with it.
struct Node(Child);

impl Drop for Node {
    fn drop(&mut self) {
        // The standard library can only kill. The node survives that too, but forgets more.
        let asked = Command::new("kill").arg(self.0.id().to_string()).status();
        let until = Instant::now() + NODE_STOP;
        while asked.is_ok() && Instant::now() < until {
            if !matches!(self.0.try_wait(), Ok(None)) {
                return;
            }
            std::thread::sleep(TICK);
        }
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

struct Miner {
    child: Child,
    input: ChildStdin,
    /// `None` for a line that is no event. It is disconnected when the miner has ended.
    events: Receiver<Option<Value>>,
}

impl Drop for Miner {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Miner {
    fn start(setup: &Setup, permit: &Permit, count: Option<u32>) -> Result<Self> {
        let failed = |e: String| {
            let name = setup.miner.first().map_or("the miner", String::as_str);
            Failure::new("miner_missing", format!("{name} cannot be started: {e}"))
        };
        let (program, first) = setup
            .miner
            .split_first()
            .ok_or_else(|| failed("it has no name".into()))?;
        let log = setup.dir.join("miner.log");
        let log = File::create(&log).map_err(|e| failed(format!("{}: {e}", log.display())))?;
        // The miner works in the network's place, so that it finds what it remembers of a pool's log.
        let dir = std::path::absolute(&setup.dir).map_err(|e| failed(e.to_string()))?;
        let mut command = Command::new(program);
        command.args(first).args(["mine", "--to", &permit.address]);
        command
            .arg("--permission")
            .arg(&dir)
            .current_dir(permit.network.place(&dir));
        match permit.pool {
            Some(port) => command.args(["--pool", &port.to_string()]),
            None => command.arg("--solo"),
        };
        if let Some(device) = setup.device {
            command.args(["--device", &device.to_string()]);
        }
        command
            .args(["--node", &setup.node_port.to_string()])
            .args(["--load", &permit.load().to_string()])
            .args(count.map_or_else(Vec::new, |n| vec!["--count".into(), n.to_string()]))
            .args(["--json", "--control"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(log)
            // Ctrl-C reaches only this program, which then stops the miner in order.
            .process_group(0);
        let mut child = command.spawn().map_err(|e| failed(e.to_string()))?;
        let (Some(input), Some(output)) = (child.stdin.take(), child.stdout.take()) else {
            return Err(failed("it has no input or output".into()));
        };
        let (sender, events) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(output).lines().map_while(|line| line.ok()) {
                let event = serde_json::from_str(&line).ok().filter(Value::is_object);
                if sender.send(event).is_err() {
                    return;
                }
            }
        });
        Ok(Miner {
            child,
            input,
            events,
        })
    }

    /// Fails silently if the miner has ended. The end of its output shows that.
    fn tell(&mut self, command: &str) {
        let _ = writeln!(self.input, "{command}").and_then(|()| self.input.flush());
    }
}

/// What an event says about the work.
enum Said {
    Mines,
    /// Paused, or without a job.
    Rests,
    Nothing,
}

/// Why the run ended without a failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Asked,
    Signal,
    Count,
}

impl End {
    fn name(self) -> &'static str {
        match self {
            End::Asked => "asked_to_stop",
            End::Signal => "signal",
            End::Count => "count_reached",
        }
    }
}

/// Mines until the count is reached, `stop` is set or asked for, or something fails. Nothing is
/// started before the permission has been checked.
pub fn run(setup: &Setup, out: impl Write + Send + 'static, stop: &AtomicBool) -> Result<()> {
    let permit = permit::check(&setup.dir, &setup.computer)?;
    permit.network.check_round(&setup.node)?;
    let count = if permit.network.is_local() {
        Some(setup.count.unwrap_or(10))
    } else {
        setup.count
    };
    if count == Some(0) || permit.network.is_local() && count > Some(MOST_BLOCKS) {
        let message = format!(
            "--blocks must be at least 1, and at most {MOST_BLOCKS} on the local test network"
        );
        return Err(Failure::new("usage", message));
    }
    let usage = Usage::open(&setup.dir)?;
    let _lock = files::lock(&setup.dir)?.ok_or_else(|| {
        let message = "it runs already. See: continuon-mine status";
        Failure::new("already_running", message)
    })?;
    // An older request was for an older run.
    files::remove(&setup.dir.join(files::REQUEST))?;
    let mut watch = Watch {
        setup,
        permit,
        count,
        usage,
        stop,
        stopping: None,
        output: Output::new(out),
        looked: Instant::now(),
        told: None,
        state: "starting".into(),
        reason: None,
        blocks: 0,
        shares: 0,
        hashes: Value::Null,
    };
    let done = watch.all();
    match &done {
        Ok(end) => watch.change("stopped", Some(end.name())),
        Err(failure) => watch.change("stopped", Some(failure.code)),
    }
    done.map(drop)
}

struct Watch<'a> {
    setup: &'a Setup,
    permit: Permit,
    count: Option<u32>,
    usage: Usage,
    stop: &'a AtomicBool,
    /// When the miner said that it stops.
    stopping: Option<Instant>,
    output: Output,
    looked: Instant,
    told: Option<Instant>,
    state: String,
    reason: Option<String>,
    blocks: u64,
    shares: u64,
    hashes: Value,
}

impl Watch<'_> {
    fn all(&mut self) -> Result<End> {
        self.output.say(&json!({
            "event": "started",
            "network": self.permit.network,
            "until_blocks_or_shares": self.count,
            "coins_have_value": false,
            "address": self.permit.address,
            "pool_port": self.permit.pool,
            "limits": limits(&self.permit),
            "stop_with": "continuon-mine stop",
        }));
        self.change("starting", None);
        let mut node = match self.node()? {
            Ok(node) => node,
            Err(end) => return Ok(end),
        };
        let mut miner = Miner::start(self.setup, &self.permit, self.count)?;
        let done = self.mine(&mut miner, &mut node);
        // First the miner: the node can take a while to stop, and nobody watches the limits then.
        drop(miner);
        drop(node);
        done
    }

    /// Reports a new state, and the old one from time to time.
    fn change(&mut self, state: &str, reason: Option<&str>) {
        let same = self.state == state && self.reason.as_deref() == reason;
        if same && self.told.is_some_and(|told| told.elapsed() < TELL_EVERY) {
            return;
        }
        self.told = Some(Instant::now());
        self.state = state.into();
        self.reason = reason.map(str::to_owned);
        let now = unix_now();
        let status = json!({
            "event": "status",
            "state": self.state,
            "reason": self.reason,
            "pool_port": self.permit.pool,
            "blocks": self.blocks,
            "shares": self.shares,
            "hashes": self.hashes,
            "minutes_used_in_24_hours": self.usage.seconds(now).div_ceil(60),
            "minutes_allowed_in_24_hours": self.permit.hours_per_day * 60,
            "unix_time": now,
        });
        // Only for people who look. The limits do not depend on it.
        let _ = files::write(&self.setup.dir.join(files::STATUS), &status.to_string());
        self.output.say(&status);
    }

    /// Whether to stop: a signal, or a request. Fails if the permission is gone or different.
    fn look(&mut self) -> Result<Option<End>> {
        if self.stop.load(Ordering::Relaxed) {
            return Ok(Some(End::Signal));
        }
        if self.request()?.as_deref() == Some("stop") {
            return Ok(Some(End::Asked));
        }
        if self.looked.elapsed() >= LOOK_EVERY {
            self.looked = Instant::now();
            if permit::check(&self.setup.dir, &self.setup.computer)? != self.permit {
                let message = "the owner has changed the permission. Start again";
                return Err(Failure::new("permission_changed", message));
            }
        }
        Ok(None)
    }

    fn request(&self) -> Result<Option<String>> {
        files::read(&self.setup.dir.join(files::REQUEST))
    }

    /// Finds or starts the node, and waits until it has caught up with the others.
    fn node(&mut self) -> Result<std::result::Result<Option<Node>, End>> {
        let address: SocketAddr = (Ipv4Addr::LOCALHOST, self.setup.node_port).into();
        let mut node = match genesis(address) {
            Some(found) => {
                right_network(found, &self.permit.network)?;
                None
            }
            None => Some(self.start_node()?),
        };
        let until = Instant::now() + NODE_START;
        loop {
            if let Some(end) = self.look()? {
                return Ok(Err(end));
            }
            self.node_lives(&mut node)?;
            match genesis(address) {
                Some(found) => {
                    right_network(found, &self.permit.network)?;
                    if has_synced(address) {
                        return Ok(Ok(node));
                    }
                    self.change("syncing", None);
                }
                None if Instant::now() > until => {
                    let message = "the node does not answer. Its messages are in node.log";
                    return Err(Failure::new("node_failed", message));
                }
                None => {}
            }
            std::thread::sleep(TICK);
        }
    }

    fn start_node(&self) -> Result<Node> {
        let program = &self.setup.node;
        let failed = |e: String| {
            let message = format!("{} cannot be started: {e}", program.display());
            Failure::new("node_missing", message)
        };
        let log = File::create(self.setup.dir.join("node.log"));
        let log = log.map_err(|e| failed(e.to_string()))?;
        let errors = log.try_clone().map_err(|e| failed(e.to_string()))?;
        let child = Command::new(program)
            .arg("run")
            .arg(self.permit.network.place(&self.setup.dir).join("node"))
            .args(self.permit.network.node_options(&self.setup.dir))
            .args(["--rpc-port", &self.setup.node_port.to_string()])
            .stdin(Stdio::null())
            .stdout(log)
            .stderr(errors)
            .process_group(0)
            .spawn();
        Ok(Node(child.map_err(|e| failed(e.to_string()))?))
    }

    fn node_lives(&self, node: &mut Option<Node>) -> Result<()> {
        let ended = node.as_mut().map(|node| node.0.try_wait());
        if matches!(ended, None | Some(Ok(None))) {
            return Ok(());
        }
        let message = format!(
            "the node has ended. Its last messages: {}",
            last_lines(&self.setup.dir.join("node.log"))
        );
        Err(Failure::new("node_failed", message))
    }

    /// The watch over the miner. It never waits for anything but a tick.
    fn mine(&mut self, miner: &mut Miner, node: &mut Option<Node>) -> Result<End> {
        let mut allowed = false;
        // The time that is written down as used ends here.
        let mut paid_until = Instant::now();
        // Until it has said that it rests.
        let mut paused_by = None;
        // Since when it may not mine, also if it says something else in between.
        let mut told_to_rest = Instant::now();
        let mut heard = Instant::now();
        loop {
            match miner.events.recv_timeout(TICK) {
                Ok(event) => {
                    heard = Instant::now();
                    match self.event(event, allowed)? {
                        // One can still be on its way when it is told to pause.
                        Said::Mines if !allowed && told_to_rest.elapsed() > OBEY => {
                            let message = "the miner mined in a pause, so it was ended";
                            return Err(Failure::new("miner_failed", message));
                        }
                        Said::Rests => paused_by = None,
                        _ => {}
                    }
                }
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => return self.ended(miner),
            }
            if let Some(end) = self.look()? {
                self.finish(miner)?;
                return Ok(end);
            }
            if self.stopping.is_some() {
                // It has reached its count, and may still check a pool's log.
                self.ends_in_time()?;
                continue;
            }
            if paused_by.is_some_and(|by| Instant::now() > by) {
                let message = "the miner did not pause, so it was ended";
                return Err(Failure::new("miner_failed", message));
            }
            self.node_lives(node)?;
            if heard.elapsed() > SILENCE {
                let message = "the miner says nothing any more, so it was ended";
                return Err(Failure::new("miner_failed", message));
            }

            let rest = match self.request()?.as_deref() {
                Some("pause") => Some("asked_to_pause"),
                // A block would be thrown away, and the hours used up for nothing.
                _ if !self.permit.network.takes_blocks(unix_now()) => Some("network_not_open_yet"),
                _ => {
                    // Early, so that the next tick does not come too late.
                    let soon = Instant::now() + 2 * TICK;
                    let now = unix_now();
                    if allowed && soon < paid_until {
                        None
                    } else if self.usage.fits(now, self.permit.hours_per_day) {
                        self.usage.take(now)?;
                        let from = if allowed { paid_until } else { Instant::now() };
                        paid_until = from + Duration::from_secs(STEP);
                        None
                    } else {
                        Some("hours_used_up")
                    }
                }
            };
            match rest {
                None if !allowed => {
                    allowed = true;
                    paused_by = None;
                    miner.tell("resume");
                }
                Some(_) if allowed => {
                    allowed = false;
                    told_to_rest = Instant::now();
                    paused_by = Some(told_to_rest + OBEY);
                    miner.tell("pause");
                }
                _ => {}
            }
            if let Some(reason) = rest.filter(|_| paused_by.is_none()) {
                self.change("paused", Some(reason));
            }
        }
    }

    /// Fails if the miner takes too long after it has said that it stops.
    fn ends_in_time(&self) -> Result<()> {
        if self.stopping.is_some_and(|at| at.elapsed() > LAST_CHECK) {
            return Err(Failure::new("miner_failed", "the miner does not end"));
        }
        Ok(())
    }

    /// Takes in what the miner says.
    fn event(&mut self, event: Option<Value>, allowed: bool) -> Result<Said> {
        let Some(event) = event else {
            let message = "the miner says something that is no event, so it was ended";
            return Err(Failure::new("miner_failed", message));
        };
        let text = |name: &str| event.get(name).and_then(Value::as_str).unwrap_or_default();
        match text("event") {
            "status" => {
                self.hashes = event.get("hashes").cloned().unwrap_or_default();
                let state = text("state");
                // Its reason for a pause is known better here.
                if allowed && state != "paused" && self.stopping.is_none() {
                    let reason = Some(text("reason")).filter(|reason| !reason.is_empty());
                    self.change(state, reason);
                }
                if state != "mining" {
                    return Ok(Said::Rests);
                }
                // One can still be on its way when it stops.
                if self.stopping.is_some_and(|at| at.elapsed() > OBEY) {
                    let message = "the miner said that it stops and mined on, so it was ended";
                    return Err(Failure::new("miner_failed", message));
                }
                return Ok(Said::Mines);
            }
            "block" => {
                // Another block can have been faster.
                self.blocks += u64::from(text("status") == "active");
                self.output.say(&event);
            }
            "share" => {
                self.shares += u64::from(event.get("accepted") == Some(&Value::Bool(true)));
                self.output.say(&event);
            }
            "warning" => self.output.say(&event),
            "stopping" => {
                self.stopping.get_or_insert_with(Instant::now);
                self.change("stopping", None);
            }
            "stopped" => self.hashes = event.get("hashes").cloned().unwrap_or_default(),
            "error" => {
                let mut message = format!("{} ({})", text("message"), text("code"));
                let code = match text("code") {
                    "wrong_network" => "wrong_network",
                    "pool_log" => {
                        // Otherwise the next start would give this pool the same again.
                        let fault: String = text("message").chars().take(500).collect();
                        let file = self.setup.dir.join(files::POOL_FAULT);
                        if let Err(e) = files::write(&file, &fault) {
                            message +=
                                &format!(". And this could not be written down: {}", e.message);
                        }
                        "pool_log"
                    }
                    _ => "miner_failed",
                };
                return Err(Failure::new(code, message));
            }
            _ => {}
        }
        Ok(Said::Nothing)
    }

    /// The miner has closed its output, so it should end by itself at once.
    fn ended(&self, miner: &mut Miner) -> Result<End> {
        let until = Instant::now() + LAST_MOMENT;
        while matches!(miner.child.try_wait(), Ok(None)) {
            if Instant::now() > until {
                let message = "the miner has closed its output and goes on, so it was ended";
                return Err(Failure::new("miner_failed", message));
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        let status = miner.child.wait();
        if self.stopping.is_some() && status.as_ref().is_ok_and(|status| status.success()) {
            return Ok(End::Count);
        }
        let status = status.map_or_else(|e| e.to_string(), |status| status.to_string());
        let message = format!(
            "the miner has ended by itself, {status}. Its last messages: {}",
            last_lines(&self.setup.dir.join("miner.log"))
        );
        Err(Failure::new("miner_failed", message))
    }

    /// Stops the miner and waits for its end.
    fn finish(&mut self, miner: &mut Miner) -> Result<()> {
        miner.tell("stop");
        let asked = Instant::now();
        loop {
            match miner.events.recv_timeout(TICK) {
                Ok(event) => {
                    self.event(event, false)?;
                }
                Err(RecvTimeoutError::Disconnected) => return Ok(()),
                Err(RecvTimeoutError::Timeout) => {}
            }
            self.ends_in_time()?;
            if self.stopping.is_none() && asked.elapsed() > OBEY {
                let message = "the miner did not stop in time, so it was ended";
                return Err(Failure::new("miner_failed", message));
            }
        }
    }
}

/// The owner's limits, for programs.
pub fn limits(permit: &Permit) -> Value {
    json!({
        "hours_per_day": permit.hours_per_day,
        "max_watts": permit.max_watts,
        "card_watts_stated_by_owner": permit.card_watts,
        "load_percent": permit.load(),
        "kwh_per_day_at_most": permit.kwh_per_day(),
        "cost_per_day_at_most": permit.cost_per_day(),
    })
}

/// The first block of the node at this address, or `None` if none answers.
fn genesis(address: SocketAddr) -> Option<[u8; 32]> {
    #[derive(Deserialize)]
    struct Info {
        genesis_id: Hex<[u8; 32]>,
    }
    let info: Info = call(address, "getchaininfo", json!({})).ok()?;
    Some(info.genesis_id.0)
}

fn right_network(genesis: [u8; 32], allowed: &TestNetwork) -> Result<()> {
    if allowed.genesis() == Some(genesis) {
        return Ok(());
    }
    let message =
        "the node on this port belongs to another network than the permission. Stop that node, \
                   or use another --node-port";
    Err(Failure::new("wrong_network", message))
}

fn has_synced(address: SocketAddr) -> bool {
    match call::<Value>(address, "getnetworkinfo", json!({})) {
        Ok(info) => info.get("first_sync_done") == Some(&Value::Bool(true)),
        // `continuon-devnet` has no such method, and no other nodes.
        Err(CallError::Refused { code, .. }) => code == -32601,
        Err(CallError::Connection(_)) => false,
    }
}

fn last_lines(path: &Path) -> String {
    let text = std::fs::read(path).unwrap_or_default();
    let text = String::from_utf8_lossy(&text);
    let lines: Vec<&str> = text.lines().rev().take(3).collect();
    let lines: Vec<&str> = lines.into_iter().rev().collect();
    lines.join(" / ").chars().take(500).collect()
}
