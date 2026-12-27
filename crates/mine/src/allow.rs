//! The owner gives the permission, in a terminal.

use crate::computer::Computer;
use crate::permit::{self, Permit, NETWORK, VERSION};
use crate::{files, usage, Failure, Result};
use core_types::codec::SchemeId;
use devnet::genesis::GENESIS_ID;
use std::io::{BufRead, Write};
use std::path::Path;
use wallet::cli;
use wallet::file::to_hex;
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
    let mut permit = Permit {
        version: VERSION,
        computer: computer.id()?,
        cloud: cloud.clone(),
        network: NETWORK.name().into(),
        address: String::new(),
        card_watts: wish.card_watts,
        max_watts: wish.max_watts,
        hours_per_day: wish.hours_per_day,
        price: wish.price,
        given_unix: now,
    };
    let wrong = |reason: &str| Failure::new("usage", reason);
    permit.check_limits().map_err(wrong)?;
    if let Some(address) = &wish.address {
        let parsed = Address::parse_for(NETWORK, address);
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
    if permit.address.is_empty() {
        permit.address = own_wallet(dir)?;
        print(output, &format!("The coins go to {}.\n", permit.address))?;
    }
    usage::prepare(dir)?;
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
            dir.join(files::WALLET).display()
        ),
        address => address.to_owned(),
    };
    let cost = match permit.cost_per_day() {
        Some(cost) => format!("{cost:.2} a day in your currency"),
        None => "unknown, because you gave no price".into(),
    };
    format!(
        "Continuon mining, on the local test network. These coins have NO VALUE.\n\
         \n\
         What you allow, for you and for programs that you run, such as an AI agent:\n\
         - to start and stop mining on this computer\n\
         - up to {} hours of mining in any 24 hours\n\
         - up to {} watts for the card on average, by letting it work {}% of the time.\n  \
           This rests on the {} watts that you gave for full load. Nothing measures it.\n\
         - as long as the node on this computer is honest, the coins go to\n  {to}\n\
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
fn own_wallet(dir: &Path) -> Result<String> {
    let path = dir.join(files::WALLET);
    let failed = |e: String| Failure::new("wallet", e);
    let name = path
        .to_str()
        .ok_or_else(|| failed("the directory's name is not valid Unicode".into()))?;
    if !path.exists() {
        let genesis = to_hex(&GENESIS_ID);
        let args = [
            "new",
            name,
            "--network",
            NETWORK.name(),
            "--genesis",
            &genesis,
        ];
        let args = args.map(str::to_owned);
        cli::run(&args, &mut std::io::empty(), &mut std::io::sink()).map_err(failed)?;
    }
    let wallet = cli::read_wallet(name).map_err(failed)?;
    if wallet.network != NETWORK || wallet.genesis_id != GENESIS_ID {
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
