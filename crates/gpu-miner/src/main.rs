//! `continuon-gpu-miner`: a miner for graphics cards. `docs/gpu-miner.md` is its guide.
#![forbid(unsafe_code)]

use core_types::codec::HEADER_BYTES;
use gpu_miner::engine::{connect, run, Control, Settings, Shared, LOG_CHECK};
use gpu_miner::event::Event;
use gpu_miner::source::{self, LONGEST_WAIT};
use pow_gpu::{hosted, list_devices, DeviceInfo, Miner};
use serde_json::json;
use signal_hook::consts::{SIGINT, SIGTERM};
use signal_hook::flag;
use std::io::{BufRead, Write};
use std::net::{Ipv4Addr, SocketAddr};
use std::process::ExitCode;
use std::sync::atomic::AtomicBool;
use std::sync::Arc;

const USAGE: &str = "\
continuon-gpu-miner: a miner for graphics cards. FOR TESTS ONLY: no public network exists yet, and coins of
the test networks have no value. Use it only on a computer whose owner has agreed.

  list [--json]
      Lists the devices and their numbers.
  mine --to <address> --solo [options]
      Mines alone. The blocks come from a running node on this computer and pay to the address.
  mine --to <address> --pool <port> [options]
      Mines in the pool at this port of this computer (continuon-pool run or connect). It needs a
      node too, which checks the pool's jobs and gets the blocks.

  --node <port>     The port of the node, 19332 if it is left out
  --device <n>      The number of the device. Otherwise the first graphics card
  --load <percent>  The part of the time in which the card works, 1 to 100. This is no limit in watts
  --count <n>       Stop after so many blocks, or shares in a pool
  --max-hashes <n>  Stop after so many hashes
  --json            One JSON object on each line instead of text
  --control         Start paused, and read the lines resume, pause, stop and load <percent> from the
                    standard input. When it ends, the miner stops

Ctrl-C stops the miner after the current run of the card. It never asks for a key or a seed.
";

/// The most hashes on a hosted machine, and on a device that is no graphics card.
const TEST_HASHES: u64 = 1 << 24;

const NODE_PORT: u16 = 19332;

/// Low for a card, so that a slow one has shares too. A fast one sends too many for a few seconds.
const FIRST_SPEED: f64 = 1e6;

struct Options {
    to: String,
    pool: Option<u16>,
    node: u16,
    device: Option<usize>,
    json: bool,
    control: bool,
    load: u8,
    count: Option<u64>,
    max_hashes: Option<u64>,
}

type Fault = (&'static str, String);

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    // Also for the messages about wrong arguments.
    let json = args.contains(&"--json");
    let done = match args[..] {
        ["list"] | ["list", "--json"] => list(json).map(|()| true),
        ["mine", ref options @ ..] => parse(options).and_then(mine),
        _ => Err(("usage", USAGE.into())),
    };
    match done {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err((code, message)) => {
            say(json, &Event::Error { code, message });
            ExitCode::FAILURE
        }
    }
}

fn say(json: bool, event: &Event) {
    let line = if json { event.json() } else { event.text() };
    // A reader that has gone away also closes the standard input, or the owner sees no text.
    if json || !matches!(event, Event::Error { .. }) {
        let mut out = std::io::stdout().lock();
        let _ = writeln!(out, "{line}").and_then(|()| out.flush());
    } else {
        eprintln!("{line}");
    }
}

fn number<T: std::str::FromStr>(name: &str, text: &str) -> Result<T, Fault> {
    let wrong = |_| ("usage", format!("{text} is no good value for {name}"));
    text.parse().map_err(wrong)
}

fn percent(text: &str) -> Option<u8> {
    text.parse().ok().filter(|load| (1..=100).contains(load))
}

fn parse(args: &[&str]) -> Result<Options, Fault> {
    let usage = |message: String| ("usage", message);
    let mut options = Options {
        to: String::new(),
        pool: None,
        node: NODE_PORT,
        device: None,
        json: false,
        control: false,
        load: 100,
        count: None,
        max_hashes: None,
    };
    let mut solo = false;
    let mut args = args.iter();
    while let Some(name) = args.next() {
        match *name {
            "--solo" => solo = true,
            "--json" => options.json = true,
            "--control" => options.control = true,
            _ => {
                let value = args.next();
                let value = value.ok_or_else(|| usage(format!("{name} needs a value")))?;
                match *name {
                    "--to" => options.to = (*value).to_owned(),
                    "--pool" => options.pool = Some(number(name, value)?),
                    "--node" => options.node = number(name, value)?,
                    "--device" => options.device = Some(number(name, value)?),
                    "--count" => options.count = Some(number(name, value)?),
                    "--max-hashes" => options.max_hashes = Some(number(name, value)?),
                    "--load" => {
                        let load = percent(value);
                        options.load =
                            load.ok_or_else(|| usage("--load must be 1 to 100".into()))?;
                    }
                    _ => return Err(usage(format!("there is no option {name}\n\n{USAGE}"))),
                }
            }
        }
    }
    if options.to.is_empty() {
        return Err(usage("--to is missing: the address that is paid".into()));
    }
    if solo == options.pool.is_some() {
        return Err(usage("choose one of --solo and --pool <port>".into()));
    }
    Ok(options)
}

fn devices() -> Result<Vec<DeviceInfo>, Fault> {
    list_devices().map_err(|e| ("no_device", e.to_string()))
}

fn list(json: bool) -> Result<(), Fault> {
    let devices = devices()?;
    if json {
        let all = devices.iter().enumerate().map(|(i, d)| {
            json!({ "device": i, "name": d.name, "vendor": d.vendor, "driver": d.driver, "graphics_card": d.is_gpu })
        });
        println!("{}", json!({ "devices": all.collect::<Vec<_>>() }));
        return Ok(());
    }
    for (i, d) in devices.iter().enumerate() {
        let kind = if d.is_gpu { "" } else { ", no graphics card" };
        println!("{i}: {} ({}, driver {}{kind})", d.name, d.vendor, d.driver);
    }
    Ok(())
}

/// The device's number, if the program may hash that much on it.
fn choose(options: &Options) -> Result<usize, Fault> {
    let devices = devices()?;
    let first = devices.iter().position(|d| d.is_gpu);
    let index = options.device.or(first);
    let index = index.ok_or(("no_device", "there is no graphics card".to_owned()))?;
    let device = devices.get(index);
    let device = device.ok_or_else(|| ("no_device", format!("there is no device {index}")))?;
    allowed(hosted(), device.is_gpu, options.max_hashes)?;
    Ok(index)
}

/// Whether so many hashes are allowed: only a short test on a hosted machine (`AGENTS.md` §3 item 5), and
/// on a device that is no graphics card.
fn allowed(hosted: Option<&str>, is_gpu: bool, max_hashes: Option<u64>) -> Result<(), Fault> {
    let why = match hosted {
        Some(name) => format!("{name} is set, so this looks like a hosted machine"),
        None if !is_gpu => "this device is no graphics card".into(),
        None => return Ok(()),
    };
    if max_hashes.is_some_and(|most| most <= TEST_HASHES) {
        return Ok(());
    }
    Err((
        "tests_only",
        format!("{why}. Only short tests are allowed: --max-hashes of at most {TEST_HASHES}"),
    ))
}

fn local(port: u16) -> SocketAddr {
    (Ipv4Addr::LOCALHOST, port).into()
}

/// The commands on the standard input.
fn control(line: &str) -> Option<Control> {
    match line.split_whitespace().collect::<Vec<_>>()[..] {
        ["resume"] => Some(Control::Resume),
        ["pause"] => Some(Control::Pause),
        ["stop"] => Some(Control::Stop),
        ["load", text] => percent(text).map(Control::Load),
        _ => None,
    }
}

fn listen(shared: &Shared, json: bool, input: impl BufRead) {
    for line in input.lines() {
        let Ok(line) = line else { break };
        match control(&line) {
            Some(control) => shared.control(control),
            None => {
                let message = "a line on the standard input is no command".into();
                say(json, &Event::Warning { message });
            }
        }
    }
    shared.control(Control::Stop);
}

fn mine(options: Options) -> Result<bool, Fault> {
    let json = options.json;
    let index = choose(&options)?;
    let mut miner = Miner::new(index, HEADER_BYTES).map_err(|e| ("card", e.to_string()))?;

    let stop = Arc::new(AtomicBool::new(false));
    for signal in [SIGINT, SIGTERM] {
        // A second signal ends the program at once. This one must be registered first.
        let registered = flag::register_conditional_shutdown(signal, 1, stop.clone())
            .and_then(|_| flag::register(signal, stop.clone()));
        registered.map_err(|e| ("internal", e.to_string()))?;
    }
    let settings = Settings {
        node: local(options.node),
        speed: FIRST_SPEED,
        load: options.load,
        paused: options.control,
        count: options.count,
        max_hashes: options.max_hashes,
        log_check: LOG_CHECK,
        log_wait: LONGEST_WAIT,
    };
    let shared = Arc::new(Shared::new(&settings, stop));
    if options.control {
        let shared = shared.clone();
        std::thread::spawn(move || listen(&shared, json, std::io::stdin().lock()));
    }

    let tell = |event: Event| say(json, &event);
    let reached = connect(&shared, &tell, || match options.pool {
        None => source::solo(settings.node, &options.to),
        Some(pool) => source::pool(local(pool), settings.node, &options.to),
    });
    let Some((source, nonces)) = reached.map_err(|message| ("start", message))? else {
        tell(Event::Stopping);
        tell(Event::Stopped { hashes: 0 });
        return Ok(true);
    };
    let device = miner.info().name.clone();
    tell(Event::Ready { device });
    Ok(run(&mut miner, source, &nonces, &settings, &shared, &tell))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commands() {
        assert_eq!(control("resume"), Some(Control::Resume));
        assert_eq!(control(" pause "), Some(Control::Pause));
        assert_eq!(control("stop"), Some(Control::Stop));
        assert_eq!(control("load 1"), Some(Control::Load(1)));
        assert_eq!(control("load 100"), Some(Control::Load(100)));
        for wrong in ["", "load", "load 0", "load 101", "load 5 5", "Resume", "go"] {
            assert_eq!(control(wrong), None, "{wrong}");
        }
    }

    /// The miner must not outlive the program that started it.
    #[test]
    fn the_end_of_the_input_stops_the_miner() {
        let settings = Settings {
            node: local(1),
            speed: FIRST_SPEED,
            load: 100,
            paused: true,
            count: None,
            max_hashes: None,
            log_check: LOG_CHECK,
            log_wait: LONGEST_WAIT,
        };
        let shared = Shared::new(&settings, Arc::new(AtomicBool::new(false)));
        assert!(!shared.stopped());
        listen(&shared, true, &b"resume\nload 5\n"[..]);
        assert!(shared.stopped());
    }

    #[test]
    fn only_a_graphics_card_at_home_may_work_without_a_limit() {
        let good = |hosted, is_gpu, most| allowed(hosted, is_gpu, most).is_ok();
        assert!(good(None, true, None));
        for (hosted, is_gpu) in [(Some("CI"), true), (None, false), (Some("CI"), false)] {
            assert!(!good(hosted, is_gpu, None));
            assert!(!good(hosted, is_gpu, Some(TEST_HASHES + 1)));
            assert!(good(hosted, is_gpu, Some(TEST_HASHES)));
        }
    }

    #[test]
    fn options_are_checked() {
        let code = |args: &[&str]| parse(args).err().map(|(code, _)| code);
        assert_eq!(code(&["--to", "a", "--solo"]), None);
        assert_eq!(code(&["--to", "a", "--pool", "5", "--load", "7"]), None);
        for wrong in [
            &["--solo"][..],
            &["--to", "a"],
            &["--to", "a", "--solo", "--pool", "5"],
            &["--to", "a", "--solo", "--load", "0"],
            &["--to", "a", "--solo", "--count"],
            &["--to", "a", "--solo", "--seed", "x"],
            &["--to", "a", "--pool", "65536"],
        ] {
            assert_eq!(code(wrong), Some("usage"), "{wrong:?}");
        }
    }
}
