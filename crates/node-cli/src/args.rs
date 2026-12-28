//! The command line.

use node::p2p::finder::Seed;
use std::net::SocketAddr;
use std::path::PathBuf;

pub const USAGE: &str = "\
continuon-node: runs a node. FOR TESTS ONLY: its coins have no value and its rules can still change.
Pre-launch: no coin exists yet, and the public test network is not open yet.

  run <directory> [options]
      Runs a node that keeps its data in the directory. Ctrl-C or SIGTERM stops it.
      Without one of the next three options it joins the public test network.
        --local                    the local test network, on computers of your own
        --network <file>           the test network in this file (docs/testnet.md)
        --launch <file>            a rehearsed launch. The file holds the answer \"ready\" of
                                   tools/genesis-beacon/launch.py
        --private                  with --network or --launch: the nodes have private addresses
        --listen <address:port>    accept connections from other nodes, for example 0.0.0.0:19333
        --announce <address:port>  the address at which others reach this node, to pass on
        --seed <address:port[=operator]>
                                   a node to connect to first; can be repeated. These take the
                                   place of the first nodes that the network names
        --drop-signatures          delete the signatures of blocks older than about 15 days, once
                                   the node has checked them. Only another download brings them
                                   back, and new nodes then need others to get the old blocks
        --rpc-port <port>          where programs on this computer reach the node (default 19332)
  status [--rpc-port <port>]
      Shows the chain and the connections of the node that runs on this computer.
  network [file] [--json]
      Shows the public test network, or the one in this file, and what it still needs before it can
      be opened to the public. With --json for programs, which get an error if none is open.
  version
";

const RPC_PORT: u16 = 19332;

/// Which network a node runs.
#[derive(Debug, PartialEq, Eq)]
pub enum Choice {
    Public,
    Local,
    /// The file of a test network.
    File(PathBuf),
    /// The answer of `launch.py`.
    Launch(PathBuf),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Options {
    pub dir: PathBuf,
    pub listen: Option<SocketAddr>,
    pub announce: Option<SocketAddr>,
    pub seeds: Vec<Seed>,
    pub rpc_port: u16,
    pub network: Choice,
    /// Whether the nodes have private addresses.
    pub private: bool,
    /// Whether to delete the signatures of old blocks.
    pub drop_signatures: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Command {
    Help,
    Run(Options),
    Status { rpc_port: u16 },
    Network { file: Option<PathBuf>, json: bool },
    Version,
}

pub fn parse(args: &[String]) -> Result<Command, String> {
    let mut args = args.iter().map(String::as_str);
    match args.next() {
        None | Some("help" | "--help" | "-h") => Ok(Command::Help),
        Some("run") => run(args).map(Command::Run),
        Some("status") => {
            let mut rpc_port = None;
            while let Some(name) = args.next() {
                match name {
                    "--rpc-port" => set(&mut rpc_port, name, port(value(name, args.next())?)?)?,
                    _ => return Err(format!("status does not know {name}")),
                }
            }
            let rpc_port = rpc_port.unwrap_or(RPC_PORT);
            Ok(Command::Status { rpc_port })
        }
        Some("network") => {
            let (mut file, mut json) = (None, false);
            for name in args {
                match name {
                    "--json" => json = true,
                    _ if file.is_none() && !name.starts_with('-') => file = Some(name.into()),
                    _ => return Err(format!("network does not know {name}")),
                }
            }
            Ok(Command::Network { file, json })
        }
        Some("version" | "--version") => {
            nothing_more("version", args)?;
            Ok(Command::Version)
        }
        Some(other) => Err(format!("there is no command {other}")),
    }
}

fn nothing_more<'a>(command: &str, mut args: impl Iterator<Item = &'a str>) -> Result<(), String> {
    match args.next() {
        None => Ok(()),
        Some(more) => Err(format!("{command} does not know {more}")),
    }
}

fn run<'a>(mut args: impl Iterator<Item = &'a str>) -> Result<Options, String> {
    let (mut dir, mut listen, mut announce, mut rpc_port, mut network) =
        (None, None, None, None, None);
    let mut seeds: Vec<Seed> = Vec::new();
    let mut private = false;
    let mut drop_signatures = false;
    while let Some(name) = args.next() {
        match name {
            "--private" => private = true,
            "--drop-signatures" => drop_signatures = true,
            "--listen" => set(&mut listen, name, address(value(name, args.next())?)?)?,
            "--announce" => set(&mut announce, name, address(value(name, args.next())?)?)?,
            "--rpc-port" => set(&mut rpc_port, name, port(value(name, args.next())?)?)?,
            "--local" => choose(&mut network, Choice::Local)?,
            "--network" => {
                let file = value(name, args.next())?.into();
                choose(&mut network, Choice::File(file))?;
            }
            "--launch" => {
                let file = value(name, args.next())?.into();
                choose(&mut network, Choice::Launch(file))?;
            }
            "--seed" => {
                let seed = seed(value(name, args.next())?)?;
                if seeds.iter().any(|known| known.addr == seed.addr) {
                    return Err(format!("the seed {} is there twice", seed.addr));
                }
                seeds.push(seed);
            }
            _ if name.starts_with('-') => return Err(format!("run does not know {name}")),
            _ => set(&mut dir, "the directory", name.into())?,
        }
    }
    if let Some(at) = announce {
        if listen.is_none() {
            return Err("--announce needs --listen, or nobody can connect".into());
        }
        if at.ip().is_unspecified() || at.port() == 0 {
            return Err(format!(
                "nobody can connect to {at}, so it cannot be announced"
            ));
        }
    }
    let network = network.unwrap_or(Choice::Public);
    if private && matches!(network, Choice::Local | Choice::Public) {
        return Err(
            "--private is only for --network and --launch: the local test network is always private"
                .into(),
        );
    }
    Ok(Options {
        dir: dir.ok_or("run needs a directory")?,
        listen,
        announce,
        seeds,
        rpc_port: rpc_port.unwrap_or(RPC_PORT),
        private: private || network == Choice::Local,
        drop_signatures,
        network,
    })
}

fn value<'a>(name: &str, value: Option<&'a str>) -> Result<&'a str, String> {
    let value = value.filter(|value| !value.starts_with("--"));
    value.ok_or_else(|| format!("{name} needs a value"))
}

fn set<T>(place: &mut Option<T>, name: &str, value: T) -> Result<(), String> {
    match place.replace(value) {
        None => Ok(()),
        Some(_) => Err(format!("{name} is there twice")),
    }
}

fn choose(place: &mut Option<Choice>, network: Choice) -> Result<(), String> {
    match place.replace(network) {
        None => Ok(()),
        Some(_) => Err("a node runs only one of --local, --network and --launch".into()),
    }
}

fn port(text: &str) -> Result<u16, String> {
    let port = text.parse();
    port.map_err(|_| format!("{text} is not a port: it must be a number up to 65,535"))
}

fn address(text: &str) -> Result<SocketAddr, String> {
    let address = text.parse();
    address.map_err(|_| format!("{text} is not an IP address with a port, such as 10.0.0.1:19333"))
}

fn seed(text: &str) -> Result<Seed, String> {
    let (at, operator) = match text.split_once('=') {
        Some((_, "")) => return Err(format!("{text} names no operator after the =")),
        Some((at, operator)) => (at, Some(operator.to_owned())),
        None => (text, None),
    };
    let addr = address(at)?;
    if addr.ip().is_unspecified() || addr.port() == 0 {
        return Err(format!("no node can be reached at {addr}"));
    }
    Ok(Seed { addr, operator })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parsed(line: &str) -> Result<Command, String> {
        let args: Vec<_> = line.split_whitespace().map(str::to_owned).collect();
        parse(&args)
    }

    #[test]
    fn every_option() {
        let line = "run --listen 0.0.0.0:1 data --announce 1.2.3.4:2 --seed 5.6.7.8:3=ann \
                    --seed [2001:db8::1]:4 --rpc-port 5 --launch a.json --private --drop-signatures";
        let at = |text: &str| text.parse().unwrap();
        let seed = |addr, operator: Option<&str>| Seed {
            addr: at(addr),
            operator: operator.map(str::to_owned),
        };
        let expected = Options {
            dir: "data".into(),
            listen: Some(at("0.0.0.0:1")),
            announce: Some(at("1.2.3.4:2")),
            seeds: vec![
                seed("5.6.7.8:3", Some("ann")),
                seed("[2001:db8::1]:4", None),
            ],
            rpc_port: 5,
            network: Choice::Launch("a.json".into()),
            private: true,
            drop_signatures: true,
        };
        assert_eq!(parsed(line), Ok(Command::Run(expected)));
    }

    #[test]
    fn what_is_left_out() {
        let expected = Options {
            dir: "data".into(),
            listen: None,
            announce: None,
            seeds: vec![],
            rpc_port: 19332,
            network: Choice::Public,
            private: false,
            drop_signatures: false,
        };
        assert_eq!(parsed("run data"), Ok(Command::Run(expected)));
        assert_eq!(parsed("status"), Ok(Command::Status { rpc_port: 19332 }));
        assert_eq!(
            parsed("status --rpc-port 7"),
            Ok(Command::Status { rpc_port: 7 })
        );
        assert_eq!(parsed(""), Ok(Command::Help));
        assert_eq!(parsed("version"), Ok(Command::Version));
        for (line, file, json) in [
            ("network", None, false),
            ("network a", Some("a".into()), false),
            ("network --json", None, true),
            ("network a --json", Some("a".into()), true),
        ] {
            assert_eq!(parsed(line), Ok(Command::Network { file, json }));
        }
    }

    /// Only the local test network is private without being told.
    #[test]
    fn which_network() {
        for (line, network, private) in [
            ("run data", Choice::Public, false),
            ("run data --local", Choice::Local, true),
            ("run data --network a", Choice::File("a".into()), false),
            (
                "run data --network a --private",
                Choice::File("a".into()),
                true,
            ),
            ("run data --launch a", Choice::Launch("a".into()), false),
        ] {
            let Ok(Command::Run(options)) = parsed(line) else {
                panic!("{line}");
            };
            assert_eq!((options.network, options.private), (network, private));
        }
    }

    #[test]
    fn mistakes_are_named() {
        for (line, part) in [
            ("walk", "walk"),
            ("run", "directory"),
            ("run a b", "twice"),
            ("run a --listen", "--listen needs"),
            ("run a --listen --private", "--listen needs"),
            ("run a --listen example.org:1", "example.org"),
            ("run a --listen 1.2.3.4", "1.2.3.4"),
            ("run a --rpc-port 65536", "65536"),
            (
                "run a --rpc-port 1 --rpc-port 2",
                "--rpc-port is there twice",
            ),
            ("run a --announce 1.2.3.4:5", "--announce needs --listen"),
            ("run a --listen 0.0.0.0:1 --announce 0.0.0.0:1", "0.0.0.0:1"),
            ("run a --listen 0.0.0.0:1 --announce 1.2.3.4:0", "1.2.3.4:0"),
            (
                "run a --seed 1.2.3.4:5 --seed 1.2.3.4:5=ann",
                "1.2.3.4:5 is there twice",
            ),
            ("run a --seed 1.2.3.4:5=", "operator"),
            ("run a --seed 1.2.3.4:0", "1.2.3.4:0"),
            ("run a --seed 0.0.0.0:5", "0.0.0.0:5"),
            ("run a --private", "--private"),
            ("run a --local --private", "--private"),
            ("run a --local --network b", "only one"),
            ("run a --launch b --network b", "only one"),
            ("run a --network", "--network needs"),
            ("network a b", "network does not know b"),
            ("network --jso", "network does not know --jso"),
            ("version a", "version does not know a"),
            ("run a --peers 5", "--peers"),
            ("status a", "status does not know a"),
        ] {
            let error = parsed(line).unwrap_err();
            assert!(error.contains(part), "{line}: {error}");
        }
    }
}
