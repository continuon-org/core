//! `continuon-mine`: mines with one command, within the limits that the computer's owner has set.
#![forbid(unsafe_code)]

use mine::allow::{allow, Wish};
use mine::computer::Computer;
use mine::network::Choice;
use mine::practice::{self, Job};
use mine::run::{run, unix_now, Setup};
use mine::{files, permit, status, Failure, Result};
use serde_json::json;
use signal_hook::consts::{SIGHUP, SIGINT, SIGTERM, SIGTSTP};
use signal_hook::flag;
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::atomic::AtomicBool;
use std::sync::Arc;
use wallet::cli::Args;

const USAGE: &str = "\
continuon-mine: mines with one command, within the limits that the owner of the computer has set.
FOR TESTS ONLY: it knows only test networks, whose coins have no value. Pre-launch: no coin exists yet.

For the owner, in a terminal:
  allow [--local | --network <file>] --card-watts <W> [--max-watts <W>] [--hours <1-24>]
        [--price <for one kWh>] [--address <rctn1... or tctn1...>] [--pool <port>]
      Shows what you allow, and asks. --card-watts is what the graphics card draws at full load.
      Without --hours it is 8 in any 24 hours. Without --address it makes a wallet.
      --local is the test network on this computer, and --network one from a file (docs/testnet.md).
      Without either it is the public test network, once it is open. Each needs its own yes.
      --pool is the port of a pool on this computer (continuon-pool). Without it, it mines alone.
  revoke
      Takes the permission back and stops.

For the owner and for agents, with answers in JSON:
  status      what is allowed, what is running, and what to do next
  start [--blocks <n>] [--device <n>] [--practice]
      Mines on the network and in the pool that the owner has allowed, until it is stopped or has as
      many blocks, or shares of the pool, as given. On the local test network it mines 10 blocks, or
      at most 1,000. It keeps running, one JSON object on each line. Ctrl-C stops it. It starts a node
      if none is running. --practice uses the processor in place of a graphics card, with --local only.
  pause, resume, stop

Everywhere: --dir <directory> in place of ~/.continuon-mine, and for start --node-port <port>.
Exit codes: 0 done, 3 only the owner can go on, 1 anything else.
";

fn main() -> ExitCode {
    let args: std::result::Result<Vec<_>, _> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string())
        .collect();
    let done = args
        .map_err(|_| usage("an argument is not valid Unicode"))
        .and_then(|args| command(&args));
    let Err(failure) = done else {
        return ExitCode::SUCCESS;
    };
    let error = json!({ "event": "error", "code": failure.code, "message": failure.message,
                        "needs_owner": failure.needs_owner() });
    let _ = writeln!(std::io::stdout(), "{error}");
    ExitCode::from(if failure.needs_owner() { 3 } else { 1 })
}

fn usage(reason: impl std::fmt::Display) -> Failure {
    Failure::new("usage", format!("{reason}. See: continuon-mine help"))
}

fn number(args: &mut Args, name: &str) -> Result<Option<u32>> {
    let text = args.option(name).map_err(usage)?;
    let number = text.map(|text| text.parse::<u32>());
    number
        .transpose()
        .map_err(|_| usage(format_args!("{name} needs a whole number")))
}

fn port(args: &mut Args, name: &str) -> Result<Option<u16>> {
    let port = number(args, name)?.map(u16::try_from).transpose();
    port.map_err(|_| usage(format_args!("{name} needs a number up to 65,535")))
}

fn command(args: &[String]) -> Result<()> {
    let Some((command, rest)) = args.split_first() else {
        print!("{USAGE}");
        return Ok(());
    };
    let mut args = Args::new(rest);
    if command == "practice-miner" {
        return practice_miner(&mut args);
    }
    let dir = match args.option("--dir").map_err(usage)? {
        Some(dir) => PathBuf::from(dir),
        None => files::default_dir().ok_or_else(|| usage("--dir is missing"))?,
    };
    let computer = Computer::this();
    let none = |args: &mut Args| args.files([]).map(drop).map_err(usage);
    let answer = match command.as_str() {
        "help" | "--help" | "-h" => {
            print!("{USAGE}");
            return Ok(());
        }
        "allow" => {
            let card_watts = number(&mut args, "--card-watts")?;
            let card_watts = card_watts.ok_or_else(|| usage("--card-watts is missing"))?;
            let price = args.option("--price").map_err(usage)?;
            let price = price.map(|text| text.parse::<f64>()).transpose();
            let network = match (
                args.flag("--local"),
                args.option("--network").map_err(usage)?,
            ) {
                (true, None) => Choice::Local,
                (false, Some(file)) => Choice::File(file.into()),
                (false, None) => Choice::Public,
                (true, Some(_)) => return Err(usage("choose one of --local and --network")),
            };
            let wish = Wish {
                network,
                node: beside("continuon-node")?,
                card_watts,
                max_watts: number(&mut args, "--max-watts")?.unwrap_or(card_watts),
                hours_per_day: number(&mut args, "--hours")?.unwrap_or(8),
                price: price.map_err(|_| usage("--price needs a number such as 0.30"))?,
                address: args.option("--address").map_err(usage)?,
                pool: port(&mut args, "--pool")?,
            };
            none(&mut args)?;
            let (mut input, mut output) = (std::io::stdin().lock(), std::io::stdout());
            return allow(&dir, &computer, &wish, unix_now(), &mut input, &mut output);
        }
        "start" => {
            let practice = args.flag("--practice");
            let setup = setup(&mut args, dir, computer, practice)?;
            none(&mut args)?;
            return start(&setup, practice);
        }
        "status" => {
            none(&mut args)?;
            status::status(&dir, &computer, &beside("continuon-node")?)?
        }
        "revoke" => {
            none(&mut args)?;
            status::revoke(&dir)?
        }
        "pause" | "resume" | "stop" => {
            none(&mut args)?;
            let request = match command.as_str() {
                "pause" => "pause",
                "resume" => "resume",
                _ => "stop",
            };
            status::ask(&dir, request)?
        }
        _ => return Err(usage(format_args!("there is no command {command}"))),
    };
    println!("{answer:#}");
    Ok(())
}

fn this() -> Result<PathBuf> {
    let this = std::env::current_exe();
    this.map_err(|e| Failure::new("disk", format!("this program's place: {e}")))
}

/// The programs belong together, so another one with the same name is never used.
fn beside(name: &str) -> Result<PathBuf> {
    Ok(this()?.with_file_name(name))
}

fn setup(args: &mut Args, dir: PathBuf, computer: Computer, practice: bool) -> Result<Setup> {
    let text = |path: PathBuf| path.to_string_lossy().into_owned();
    let count = number(args, "--blocks")?;
    if count == Some(0) {
        return Err(usage("--blocks must be at least 1"));
    }
    if args.option("--pool").map_err(usage)?.is_some() {
        let message = "a pool decides who gets the coins, so only the owner chooses one, in their own \
                       terminal: continuon-mine allow --pool <port>, with the other options of allow";
        return Err(Failure::new("owner_needed", message));
    }
    Ok(Setup {
        dir,
        computer,
        node: beside("continuon-node")?,
        node_port: port(args, "--node-port")?.unwrap_or(19332),
        miner: match practice {
            true => vec![text(this()?), "practice-miner".into()],
            false => vec![text(beside("continuon-gpu-miner")?)],
        },
        device: number(args, "--device")?,
        count,
    })
}

fn start(setup: &Setup, practice: bool) -> Result<()> {
    // Before anything else, also before a word about programs that are missing.
    let permit = permit::check(&setup.dir, &setup.computer)?;
    if practice && !permit.network.is_local() {
        let message =
            "--practice is only for the local test network, and the owner has allowed another";
        return Err(usage(message));
    }
    if practice && permit.pool.is_some() {
        return Err(usage(
            "--practice mines alone, and the owner has allowed a pool",
        ));
    }
    let miner = setup.miner.first().map(PathBuf::from).unwrap_or_default();
    if !miner.exists() {
        let message = format!(
            "{} is not there. Build it with: cargo build --release --locked -p gpu-miner",
            miner.display()
        );
        return Err(Failure::new("miner_missing", message));
    }
    files::make_dir(&setup.dir)?;
    let stop = Arc::new(AtomicBool::new(false));
    let failed = |e: std::io::Error| Failure::new("signals", e.to_string());
    // Ctrl-Z too: a program that sleeps cannot watch over the miner.
    for signal in [SIGINT, SIGTERM, SIGHUP, SIGTSTP] {
        // A second signal ends the program at once. The miner then stops by itself.
        // Not so for a closed terminal: the shell and the system both tell of it.
        if signal != SIGHUP {
            flag::register_conditional_shutdown(signal, 1, stop.clone()).map_err(failed)?;
        }
        flag::register(signal, stop.clone()).map_err(failed)?;
    }
    run(setup, std::io::stdout(), &stop)
}

/// Started by `start --practice` only.
fn practice_miner(args: &mut Args) -> Result<()> {
    let to = args.option("--to").map_err(usage)?;
    let node = port(args, "--node")?;
    let count = number(args, "--count")?;
    // The rest of the interface of `continuon-gpu-miner`.
    for name in ["--load", "--device", "--permission"] {
        let _ = args.option(name);
    }
    let _ = [
        args.flag("--solo"),
        args.flag("--json"),
        args.flag("--control"),
    ];
    let [_mine] = args.files(["mine"]).map_err(usage)?;
    let (Some(to), Some(node), Some(count)) = (to, node, count) else {
        return Err(usage("this command is for continuon-mine start --practice"));
    };
    let job = Job { to, node, count };
    practice::mine(&job).map_err(|e| Failure::new("practice", e))
}
