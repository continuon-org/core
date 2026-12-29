//! The owner gives the permission, in a terminal.

use crate::computer::Computer;
use crate::network::{Choice, Kind, TestNetwork};
use crate::permit::{self, Permit, VERSION};
use crate::{files, usage, Failure, Result};
use core_types::codec::SchemeId;
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use wallet::cli;
use wallet::keys::{Branch, KeyPath};
use wallet::text::Address;

/// What the owner wants to allow. An agent can suggest it, as a command for the owner to run.
#[derive(Clone, Debug, Default)]
pub struct Wish {
    pub card_watts: u32,
    pub max_watts: u32,
    pub hours_per_day: u32,
    pub price: Option<f64>,
    /// Without one, the coins go to a wallet in the program's directory.
    pub address: Option<String>,
    /// The local port of a pool. Without one it mines alone.
    pub pool: Option<u16>,
    pub network: Choice,
    /// The program `continuon-node`, which knows the networks.
    pub node: PathBuf,
}

/// Shows everything, asks, and writes the permission.
pub fn allow(
    dir: &Path,
    computer: &Computer,
    wish: &Wish,
    now: u64,
    input: &mut dyn BufRead,
    output: &mut dyn Write,
) -> Result<()> {
    let cloud = permit::host(computer)?;
    if let Some(name) = computer.agent() {
        return Err(Failure::new(
            "owner_needed",
            format!(
                "{name} is set, so an AI agent seems to run this. Only the owner of the computer \
                 can allow mining: they run the same command in a terminal window of their own"
            ),
        ));
    }
    if !computer.terminal {
        let message = "only the owner of the computer can allow mining, by typing in a terminal";
        return Err(Failure::new("owner_needed", message));
    }
    let network = TestNetwork::find(&wish.network, &wish.node)?;
    // Before the question, so that nothing is allowed that cannot be kept.
    let file = match &wish.network {
        Choice::File(path) => files::read(path)?,
        _ => None,
    };
    let mut permit = Permit {
        version: VERSION,
        computer: computer.id()?,
        cloud: cloud.clone(),
        network,
        address: String::new(),
        pool: wish.pool,
        card_watts: wish.card_watts,
        max_watts: wish.max_watts,
        hours_per_day: wish.hours_per_day,
        price: wish.price,
        given_unix: now,
    };
    let wrong = |reason: &str| Failure::new("usage", reason);
    permit.check_limits().map_err(wrong)?;
    if let Some(address) = &wish.address {
        let parsed = Address::parse_for(permit.network.addresses(), address);
        parsed.map_err(|e| wrong(&format!("{address}: {e}")))?;
        permit.address.clone_from(address);
    }

    print(output, &describe(dir, &permit))?;
    if let Some(cloud) = cloud {
        let question = format!(
            "\nThis computer seems to be rented from {cloud}. Some providers forbid mining: AWS \
             always, Google Cloud without written approval.\nType allowed if the provider allows \
             it and you pay the bill: "
        );
        ask(&question, "allowed", input, output)?;
    }
    ask(
        "\nType yes to allow this on your computer: ",
        "yes",
        input,
        output,
    )?;

    files::make_dir(dir)?;
    let place = permit.network.place(dir);
    files::make_dir(&place)?;
    if let Some(file) = file {
        // If it has changed since, the node's first block is not the one of the permission.
        files::write(&place.join(files::NETWORK), &file)?;
    }
    if permit.address.is_empty() {
        permit.address = own_wallet(&place, &permit.network)?;
        print(output, &format!("The coins go to {}.\n", permit.address))?;
    }
    usage::prepare(dir)?;
    // The owner has read about it in the answer to `start`, and has chosen anew.
    files::remove(&dir.join(files::POOL_FAULT))?;
    let text = serde_json::to_string_pretty(&permit);
    let text = text.map_err(|e| Failure::new("disk", e.to_string()))?;
    files::write(&dir.join(files::PERMIT), &text)?;
    print(
        output,
        "Allowed. You or your agent can start it now: continuon-mine start\n\
         To stop it: continuon-mine stop. To take the permission back: continuon-mine revoke\n",
    )
}

fn describe(dir: &Path, permit: &Permit) -> String {
    let to = match permit.address.as_str() {
        "" => format!(
            "a wallet in {} that you control. Its file is not encrypted",
            permit.network.place(dir).join(files::WALLET).display()
        ),
        address => address.to_owned(),
    };
    let cost = match permit.cost_per_day() {
        Some(cost) => format!("{cost:.2} a day in your currency"),
        None => "unknown, because you gave no price".into(),
    };
    let network = &permit.network;
    let on = match network.kind {
        Kind::Local => "the local test network".into(),
        Kind::Public => format!("the public test network {}", network.name),
        Kind::File => format!("the test network {} from your file", network.name),
    };
    let id = match network.kind {
        Kind::Local => String::new(),
        _ => format!("Its genesis ID is {}.\n", network.genesis_id),
    };
    let who = match permit.pool {
        None => format!(
            "- as long as the node on this computer is honest, the coins go to\n  {to}\n  \
             It mines alone. For a pool, you would have to allow it with --pool"
        ),
        Some(port) => format!(
            "- to mine in the pool on port {port} of this computer. Each block of the pool pays its\n  \
             miners, and your part goes to\n  {to}\n  \
             The pool decides who is paid. If it is dishonest, or if another program takes its\n  \
             port, you can get nothing for your work until the next check of the pool's log.\n  \
             The checks come at the start, then after 1, 2, 4 minutes and so on, and at last\n  \
             every 6 hours. After a false log it does not start again without a new yes"
        ),
    };
    format!(
        "Continuon mining, on {on}. These coins have NO VALUE.\n{id}\
         \n\
         What you allow, for you and for programs that you run, such as an AI agent:\n\
         - to start and stop mining on this computer\n\
         - up to {} hours of mining in any 24 hours\n\
         - up to {} watts for the card on average, by letting it work {}% of the time.\n  \
           This rests on the {} watts that you gave for full load. Nothing measures it.\n\
         {who}.\n\
         \n\
         Electricity of the card: at most {:.2} kWh a day. Cost: {cost}.\n\
         The rest of the computer comes on top. No income is promised.\n\
         It never starts by itself. It never asks for a key or a recovery phrase.\n",
        permit.hours_per_day,
        permit.max_watts,
        permit.load(),
        permit.card_watts,
        permit.kwh_per_day(),
    )
}

/// The first address of the wallet in the directory, which is made if it is not there.
fn own_wallet(dir: &Path, network: &TestNetwork) -> Result<String> {
    let path = dir.join(files::WALLET);
    let failed = |e: String| Failure::new("wallet", e);
    let name = path
        .to_str()
        .ok_or_else(|| failed("the directory's name is not valid Unicode".into()))?;
    if !path.exists() {
        let args = [
            "new",
            name,
            "--network",
            network.addresses().name(),
            "--genesis",
            &network.genesis_id,
        ];
        let args = args.map(str::to_owned);
        cli::run(&args, &mut std::io::empty(), &mut std::io::sink()).map_err(failed)?;
    }
    let wallet = cli::read_wallet(name).map_err(failed)?;
    if wallet.network != network.addresses() || Some(wallet.genesis_id) != network.genesis() {
        return Err(failed(format!("{name} is for another network")));
    }
    let first = KeyPath {
        scheme: SchemeId::Shake128s,
        branch: Branch::Receive,
        index: 0,
    };
    Ok(cli::address_of(&wallet, &first).to_string())
}

fn print(output: &mut dyn Write, text: &str) -> Result<()> {
    let written = output.write_all(text.as_bytes());
    let written = written.and_then(|()| output.flush());
    written.map_err(|e| Failure::new("disk", format!("output: {e}")))
}

fn ask(
    question: &str,
    wanted: &str,
    input: &mut dyn BufRead,
    output: &mut dyn Write,
) -> Result<()> {
    print(output, question)?;
    let mut answer = String::new();
    let read = std::io::Read::take(input, 100).read_line(&mut answer);
    read.map_err(|e| Failure::new("owner_needed", format!("input: {e}")))?;
    if answer.trim() == wanted {
        return Ok(());
    }
    Err(Failure::new("owner_needed", "nothing was allowed"))
}
