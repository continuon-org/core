//! `continuon-pool`: a mining pool for the local test network, a miner for it, and its auditor.
#![forbid(unsafe_code)]

use mining_pool::audit::{Compared, Mark, Report};
use mining_pool::book::Rules;
use mining_pool::miner::{Miner, NOT_ON_TIP};
use mining_pool::pool::{AccountInfo, Pool, PoolInfo};
use mining_pool::proxy::Proxy;
use mining_pool::remote::{Limits, Remote};
use mining_pool::share::BLOCK_UNITS;
use mining_pool::sign::PoolKey;
use mining_pool::tell::tell;
use mining_pool::watch::{digest_on, warnings, Copied, Doubtful, Proven};
use mining_pool::wire::clean;
use node_rpc::client::call;
use node_rpc::hex::Hex;
use node_rpc::server::Server;
use serde_json::json;
use std::error::Error;
use std::io::Write;
use std::net::{Ipv4Addr, SocketAddr, TcpListener};
use std::path::Path;
use std::process::ExitCode;
use std::sync::Arc;
use std::time::{Duration, Instant};
use wallet::keys::Network;
use wallet::text::{coins_text, Address};

/// It would end the thread that makes the jobs. See [`tell`].
#[allow(unused_macros)]
macro_rules! eprintln {
    ($($any:tt)*) => {
        compile_error!("use `tell`, which goes on when nobody reads the message")
    };
}

const USAGE: &str = "\
continuon-pool: a mining pool that never holds miners' coins. FOR TESTS ONLY: a prototype for the local
test network, whose coins have no value. Pre-launch: no coin exists yet.

  run <directory> [port] [node port]
      Runs a pool that keeps its log in the directory. It needs a running node (continuon-devnet run).
  run <directory> <port> <node port> <host:port> [address]
      The same, and miners on other computers can connect at this host and port. It prints the
      pool's name, which they need. As long as the pool has no share, a block pays its whole reward
      to the address, so a new pool needs one, for example your own (rctn1...).
  connect <directory> <name>@<host:port> [port] [node port]
      Connects to a pool on another computer, checks what it sends, and looks like a pool on this
      one. The directory keeps a copy of the pool's log. Then use mine and audit with this port.
      It takes transactions from a node on this computer, if there is one.
  mine <address> <count> [port] [node port]
      Finds up to 10,000 shares for the address (rctn1...). Then it looks for them in the pool's
      log, and audits the same copy of it.
  account <address> [port]
      Shows an address's work in the window, and its credit or advance.
  audit [port] [node port]
      Checks the pool's whole log against the chain of a node that you trust.
  compare <mark> [port] [node port]
      The same, and checks that the pool shows you the log that another miner saw. The mark is what
      audit and mine show at the end. Get it from the other miner, not from the pool's operator.
      Run this in the directory in which you mine, and again from time to time with new marks.

mine and audit remember the log in the file pool-seen-<port>.json of the current directory. The
next time, the pool must still show what it showed then.
";

const POOL_PORT: u16 = 19333;
const NODE_PORT: u16 = 19332;

/// How often the pool looks for a new tip, and how old a job can get.
const POLL: Duration = Duration::from_millis(250);
/// The log has the payments of every job, and nobody loses anything by an older one: shares count from
/// the next job on, and a new tip has a new job at once.
const JOB_AGE: Duration = Duration::from_secs(15);

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let done = match args[..] {
        ["run", dir] => run(dir, POOL_PORT, NODE_PORT, None),
        ["run", dir, port] => number(port).and_then(|p| run(dir, p, NODE_PORT, None)),
        ["run", dir, port, node] => number(port).and_then(|p| run(dir, p, number(node)?, None)),
        ["run", dir, port, node, open] => {
            number(port).and_then(|p| run(dir, p, number(node)?, Some((open, None))))
        }
        ["run", dir, port, node, open, first] => {
            number(port).and_then(|p| run(dir, p, number(node)?, Some((open, Some(first)))))
        }
        ["connect", dir, pool] => connect(dir, pool, POOL_PORT, NODE_PORT),
        ["connect", dir, pool, port] => number(port).and_then(|p| connect(dir, pool, p, NODE_PORT)),
        ["connect", dir, pool, port, node] => {
            number(port).and_then(|p| connect(dir, pool, p, number(node)?))
        }
        ["mine", to, count] => {
            number(count).and_then(|n| fair(POOL_PORT, mine(to, n, POOL_PORT, NODE_PORT)))
        }
        ["mine", to, count, port] => {
            number(count).and_then(|n| fair(number(port)?, mine(to, n, number(port)?, NODE_PORT)))
        }
        ["mine", to, count, port, node] => number(count)
            .and_then(|n| fair(number(port)?, mine(to, n, number(port)?, number(node)?))),
        ["account", of] => account(of, POOL_PORT),
        ["account", of, port] => number(port).and_then(|p| account(of, p)),
        ["audit"] => fair(POOL_PORT, check(POOL_PORT, NODE_PORT)),
        ["audit", port] => number(port).and_then(|p| fair(p, check(p, NODE_PORT))),
        ["audit", port, node] => number(port).and_then(|p| fair(p, check(p, number(node)?))),
        ["compare", mark] => fair(POOL_PORT, compare(mark, POOL_PORT, NODE_PORT)),
        ["compare", mark, port] => number(port).and_then(|p| fair(p, compare(mark, p, NODE_PORT))),
        ["compare", mark, port, node] => {
            number(port).and_then(|p| fair(p, compare(mark, p, number(node)?)))
        }
        _ => Err(USAGE.into()),
    };
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            // It can quote a line that somebody else wrote.
            for line in e.to_string().lines() {
                let _ = writeln!(std::io::stderr(), "{}", clean(line, 1_000));
            }
            ExitCode::FAILURE
        }
    }
}

fn number(text: &str) -> Result<u16> {
    text.parse()
        .map_err(|_| format!("{text} is not a number up to 65,535").into())
}

fn local(port: u16) -> SocketAddr {
    (Ipv4Addr::LOCALHOST, port).into()
}

/// `open` is where miners on other computers connect, and who is paid before the first share.
fn run(dir: &str, port: u16, node: u16, open: Option<(&str, Option<&str>)>) -> Result<()> {
    let pool = Arc::new(Pool::open(Path::new(dir), local(node), Rules::DEFAULT)?);
    let server = Server::bind(local(port))?;
    let info = pool.info()?;
    println!(
        "Test network only: these coins have no value.\nListening on {}, {} shares and {} blocks in the log.",
        server.address()?,
        info.shares,
        info.blocks_found
    );
    if let Some((open, first)) = open {
        match first {
            Some(first) => pool.pay_first(&digest_on(&info.network, first)?)?,
            // Otherwise anybody who comes, or who is on the way, could name themselves.
            None if info.shares == 0 => {
                return Err("a pool without a share needs an address that its blocks pay".into());
            }
            None => {}
        }
        let listener = TcpListener::bind(open)?;
        let at = listener.local_addr()?;
        let remote = Remote::new(
            pool.clone(),
            PoolKey::open(Path::new(dir))?,
            Limits::DEFAULT,
        )?;
        remote.serve(listener)?;
        let name = node_rpc::hex::encode(remote.log());
        println!("Miners on other computers can connect to {name}@{at}");
    }
    let maker = pool.clone();
    std::thread::spawn(move || keep_up_to_date(&maker));
    server.serve(pool)
}

fn connect(dir: &str, pool: &str, port: u16, node: u16) -> Result<()> {
    let name = pool.split_once('@');
    let name = name.and_then(|(name, at)| Some((node_rpc::hex::decode(name)?, at)));
    let name = name.and_then(|(name, at)| Some((<[u8; 32]>::try_from(name).ok()?, at)));
    let (log, at) = name.ok_or("a pool is its name of 64 digits, @, its host, : and its port")?;
    let proxy = Proxy::open(Path::new(dir), at.to_owned(), log)?;
    let server = Server::bind(local(port))?;
    proxy.use_node(local(node));
    proxy.start()?;
    println!(
        "Test network only: these coins have no value.\nThe pool at {at} is on {} now.",
        server.address()?
    );
    server.serve(proxy)
}

/// Makes a new job at each new tip, and when the last one is [`JOB_AGE`] old.
fn keep_up_to_date(pool: &Pool) {
    let mut made: Option<Instant> = None;
    let mut problem = String::new();
    loop {
        let old = made.is_none_or(|made| made.elapsed() > JOB_AGE);
        let done = pool.up_to_date().and_then(|current| {
            if old || !current {
                pool.refresh()?;
                made = Some(Instant::now());
            }
            Ok(())
        });
        // Each problem is shown once, not four times a second.
        let now = done.err().map_or_else(String::new, |e| e.to_string());
        if now != problem && !now.is_empty() {
            tell(format_args!("No new job: {now}"));
        }
        problem = now;
        std::thread::sleep(POLL);
    }
}

fn digest_of(address: &str, port: u16) -> Result<[u8; 32]> {
    let info: PoolInfo = call(local(port), "getpoolinfo", json!({}))?;
    Ok(digest_on(&info.network, address)?)
}

/// Nobody can change a pool's jobs or its log on the way, but they can change its other answers, and hold
/// back all of them. So this says who can have caused a problem with a pool on another computer.
fn who(problem: &(dyn Error + 'static)) -> Option<&'static str> {
    if problem.is::<Doubtful>() {
        Some(
            "The pool is on another computer. Somebody on the way can cause this too, by holding back \
             or changing what it says. Try again on another connection before you blame the pool.",
        )
    } else if problem.is::<Proven>() {
        Some("The pool has signed this, so nobody else can have caused it.")
    } else {
        None
    }
}

fn fair(port: u16, done: Result<()>) -> Result<()> {
    let Err(problem) = done else { return Ok(()) };
    let Some(note) = who(&*problem) else {
        return Err(problem);
    };
    let far: std::result::Result<bool, _> = call(local(port), "isremote", json!({}));
    if far.is_ok_and(|far| far) {
        return Err(format!("{problem}\n{note}").into());
    }
    Err(problem)
}

fn mine(to: &str, count: u16, port: u16, node: u16) -> Result<()> {
    if count > 10_000 {
        return Err("at most 10,000 shares".into());
    }
    let payee = digest_of(to, port)?;
    // Two machines with one number and one payee would do the same work.
    let mut machine = [0; 7];
    getrandom::fill(&mut machine).map_err(|e| e.to_string())?;
    let mut miner = Miner::new(local(port), payee, Rules::DEFAULT.max_level, machine);
    miner.node = Some(local(node));
    let (mut shares, mut blocks, mut problem) = (0, 0, None);
    for _ in 0..count {
        let late = miner.late;
        match miner.step() {
            Ok(accepted) => {
                shares += 1;
                blocks += usize::from(accepted.block.is_some());
            }
            // Another miner's block came first. Or the pool only says so, to count less work.
            Err(_) if miner.late > late => {
                if miner.too_many_late() {
                    let message = "the pool refused too many shares of this miner as out of date";
                    problem = Some(Doubtful(message.into()).into());
                    break;
                }
            }
            // The log is still checked: a pool that hides a job could answer with an error.
            Err(e) => {
                problem = Some(if e == NOT_ON_TIP {
                    Doubtful(e).into()
                } else {
                    e.into()
                });
                break;
            }
        }
    }
    println!(
        "Found {shares} share(s), {blocks} of them blocks.\n\
         {} more came too late, says the pool. It pays only for those that are blocks.\n\
         This miner waited {:.1} seconds for the pool.",
        miner.late,
        miner.waited().as_secs_f64()
    );
    let copy = Copied::get(local(port), local(node))?;
    let refused = miner.check_log(&copy.log)?;
    println!("The pool's log has all of them, and every job.");
    // The same copy. A pool could show this miner another log than the auditors.
    judge(&copy)?;
    let (doubtful, complaint) = miner.judge(&refused)?;
    if let Some(complaint) = complaint {
        return Err(Doubtful(complaint).into());
    }
    if doubtful > 0 {
        println!(
            "{doubtful} of the refused shares did not look late from here. So few can be an accident."
        );
    }
    problem.map_or(Ok(()), Err)
}

fn account(of: &str, port: u16) -> Result<()> {
    let payee = digest_of(of, port)?;
    let params = json!({ "locking_digest": Hex(payee) });
    let info: AccountInfo = call(local(port), "getaccount", params)?;
    let percent = 100.0 * info.units as f64 / (info.window_units as f64).max(1.0);
    println!(
        "Work in the window: {percent:.2}%\n{}",
        balance(info.balance_atoms)
    );
    Ok(())
}

fn balance(atoms: i64) -> String {
    let kind = if atoms < 0 { "Advance" } else { "Credit" };
    format!("{kind}: {}", coins_text(atoms.unsigned_abs()))
}

fn check(port: u16, node: u16) -> Result<()> {
    judge(&Copied::get(local(port), local(node))?).map(|_| ())
}

fn compare(mark: &str, port: u16, node: u16) -> Result<()> {
    let mark: Mark = mark.parse()?;
    let copy = Copied::get(local(port), local(node))?;
    let report = judge(&copy)?;
    if !copy.seen_before() {
        println!(
            "WARNING: no program in this directory has seen this pool before, so it may show you \
             another log here than your miner. Run this in the directory in which you mine."
        );
    }
    let lines = mark.seen.lines;
    match report.compare(&mark) {
        Compared::Same => {
            println!(
                "The pool shows both of you the same log, up to line {lines}. It can part after \
                 that, so compare again later, with new marks."
            );
            Ok(())
        }
        Compared::OtherPool => Err("The other miner is in another pool, whose log has another name. \
             If you were told that it is the same pool, and the other miner is honest, each of you has \
             a log of your own, and only the operator gains from that. Leave it."
            .into()),
        Compared::OtherLog => Err(format!(
            "The other miner saw another log of this pool: one of the first {lines} lines is \
             different. If the mark is copied without a mistake and the other miner is honest, \
             the pool shows people different logs. Leave it."
        )
        .into()),
        Compared::Shorter => Err(Doubtful(format!(
            "The pool shows you {} lines, and the other miner saw {lines}. So this says nothing yet. \
             Give the other miner your own mark, which is shown above: whoever sees the longer log gets \
             an answer.",
            report.heads.len()
        ))
        .into()),
    }
}

fn judge(copy: &Copied) -> Result<Report> {
    let info = &copy.info;
    let report = copy.audit()?;
    println!(
        "Rules: {:?}\n{} shares, {} of them on blocks outside the chain.\n\
         {} blocks found, {} in the chain. The shares are worth {:.1} blocks.\n\
         The last job is for block {}, and the chain has {}.",
        info.rules,
        report.shares,
        report.shares_off_chain,
        report.blocks_found,
        report.blocks_active,
        report.units as f64 / BLOCK_UNITS as f64,
        report.log_height,
        report.chain_height
    );
    for (payee, atoms) in &report.balances {
        let network = if info.network == "regtest" {
            Network::Regtest
        } else {
            Network::Testnet
        };
        let address = Address {
            network,
            locking_digest: *payee,
        };
        println!("{address}  {}", balance(*atoms));
    }
    for warning in warnings(&report) {
        println!("WARNING: {warning}");
    }
    copy.faults(&report)?;
    println!(
        "Every share is real work, and every job on a block of the chain pays what the log says."
    );
    copy.remember(&report)?;
    if let Some(mark) = report.mark() {
        println!("Others in this pool can check that they see the same log:\n  continuon-pool compare {mark}");
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A mistake in the command is nobody's fault but the user's, and a signed one only the pool's.
    #[test]
    fn a_message_names_the_right_one() {
        let note = |problem: Box<dyn Error>| who(&*problem);
        assert_eq!(note(USAGE.into()), None);
        let doubtful = note(Doubtful(String::new()).into()).unwrap();
        assert!(doubtful.contains("Somebody on the way"));
        let proven = note(Proven(String::new()).into()).unwrap();
        assert!(proven.contains("nobody else"));
    }
}
