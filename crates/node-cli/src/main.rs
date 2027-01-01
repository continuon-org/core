//! `continuon-node`: a whole node, which finds other nodes, syncs with them and serves programs on the same
//! computer. `docs/running-a-node.md` says how to use it.
//!
//! **For tests only.** Testnet v0 has not started, so it runs only the local test network and
//! rehearsals (`docs/testnet.md`). Coins there have no value.
#![forbid(unsafe_code)]

mod args;
mod link;
mod run;
mod testnet;

use args::{Command, USAGE};
use node_rpc::hex::encode;
use serde_json::{json, Value};
use std::error::Error;
use std::net::{Ipv4Addr, SocketAddr};
use std::path::Path;
use std::process::ExitCode;
use testnet::{utc, Testnet, PUBLIC, RULES};

/// The release of this program.
const VERSION: &str = env!("CARGO_PKG_VERSION");

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let done = match args::parse(&args) {
        Ok(Command::Help) => {
            print!("{USAGE}");
            Ok(())
        }
        Ok(Command::Run(options)) => run::run(&options),
        Ok(Command::Network { file, json }) => network(file.as_deref(), json),
        Ok(Command::Version) => {
            println!("continuon-node {VERSION}");
            Ok(())
        }
        Ok(Command::Status { rpc_port }) => status(rpc_port),
        Err(e) => Err(format!("{e}\n\n{USAGE}").into()),
    };
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn local(port: u16) -> SocketAddr {
    (Ipv4Addr::LOCALHOST, port).into()
}

fn status(port: u16) -> Result<()> {
    let ask = |method| node_rpc::client::call::<Value>(local(port), method, json!({}));
    println!("chain {:#}", ask("getchaininfo")?);
    println!("network {:#}", ask("getnetworkinfo")?);
    Ok(())
}

/// Shows a test network, so that people can compare it, or a program can use it.
fn network(file: Option<&Path>, json: bool) -> Result<()> {
    let text = match (file, PUBLIC) {
        (Some(file), _) => {
            std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?
        }
        (None, Some(text)) => text.into(),
        (None, None) if json => return Err("The public test network is not open yet.".into()),
        (None, None) => {
            println!("The public test network is not open yet.");
            return Ok(());
        }
    };
    let testnet = Testnet::read(&text)?;
    let config = &testnet.config;
    let manifest = testnet.manifest().map(|digest| encode(digest));
    if json {
        let nodes = testnet.seeds().into_iter();
        let nodes = nodes.map(|node| json!({ "address": node.addr, "operator": node.operator }));
        let network = json!({
            "rules": RULES,
            "name": testnet.name.as_str(),
            "genesis_id": encode(&config.expected_genesis_id),
            "spec_manifest_sha256": manifest,
            "opens": config.genesis_time,
            "hashrate": testnet.hashrate,
            "safety": testnet.safety,
            "first_nodes_as_of": testnet.seeds_as_of,
            "first_nodes": nodes.collect::<Vec<_>>(),
            "not_ready_for_the_public": testnet.missing(),
        });
        println!("{network:#}");
        return Ok(());
    }
    println!("name           {}", testnet.name.as_str());
    println!("block rules    {RULES}");
    println!("genesis ID     {}", encode(&config.expected_genesis_id));
    println!("first text     {}", testnet.name.text());
    println!(
        "spec SHA-256   {}",
        manifest.as_deref().unwrap_or("unbound")
    );
    let opens = config.genesis_time;
    println!("opens          {} (Unix time {opens})", utc(opens));
    println!("hashrate       {} a second, measured", testnet.hashrate);
    println!("safety         {} times too hard", testnet.safety);
    println!("first n_bits   {:#010x}", config.genesis_n_bits);
    let date = testnet.seeds_as_of.as_deref();
    println!("first nodes    as of {}", date.unwrap_or("(no date)"));
    for seed in testnet.seeds() {
        println!("  {} {}", seed.addr, seed.operator.unwrap_or_default());
    }
    for what in testnet.missing() {
        println!("not ready for the public, it needs {what}");
    }
    Ok(())
}
