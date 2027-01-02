//! The commands against a node of the local test network, through its real server: a restore on a
//! clean machine finds every coin (item T6 of the testnet work list), and a payment arrives.

use core_types::codec::{txid, Block, Transaction, Wire};
use core_types::u256::U256;
use core_types::Hash32;
use devnet::genesis::{genesis_block, GENESIS_ID};
use devnet::rules::regtest;
use node::chain::ChainStore;
use node::fs::DirFs;
use node::index::MemoryIndex;
use node::rules::Rules;
use node::spending::Spending;
use node_rpc::client::call;
use node_rpc::hex::Hex;
use node_rpc::jsonrpc::{result, Params, RpcError, Service};
use node_rpc::mining::solve;
use node_rpc::server::Server;
use node_rpc::service::Node;
use serde::Deserialize;
use serde_json::value::RawValue;
use serde_json::{json, Value};
use std::net::{Ipv4Addr, SocketAddr};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, AtomicU8, Ordering};
use std::sync::Arc;
use wallet::file::to_hex;
use wallet::tagged_sha3;
use wallet::text::{coins_text, Address};

/// A directory for the test, removed at the end.
struct Dir(PathBuf);

impl Dir {
    fn new() -> Self {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let index = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("pqr-restore-{}-{index}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        Dir(dir)
    }

    fn file(&self, name: &str) -> String {
        self.0.join(name).to_str().unwrap().to_owned()
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

type TestNode = Node<DirFs, MemoryIndex, Rules<Spending>>;

/// What a method answers instead of the truth: a result, or an error code and message.
type Fault = (&'static str, Result<Value, (i32, &'static str)>);

/// A node with these faults.
struct Faulty(Arc<TestNode>, Vec<Fault>);

impl Service for Faulty {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        match self.1.iter().find(|(name, _)| *name == method) {
            Some((_, Ok(answer))) => result(answer),
            Some((_, Err((code, message)))) => Err(RpcError::new(*code, *message)),
            None => self.0.call(method, params),
        }
    }
}

const REFUSES: Fault = (
    "sendtransaction",
    Err((RpcError::TRANSACTION_REFUSED, "not today")),
);

/// A node whose tip is another one at each page of the waiting transactions.
struct Restless(AtomicU8);

impl Service for Restless {
    fn call(&self, method: &str, _: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        assert_eq!(method, "getpending");
        let tip = to_hex(&[self.0.fetch_add(1, Ordering::Relaxed); 32]);
        result(&json!({ "tip": tip, "transactions": [], "next": 5 }))
    }
}

/// A node that asks for 1,000 more for each block, and refuses payments.
struct Rising(Arc<TestNode>);

impl Service for Rising {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        #[derive(Deserialize)]
        struct Within {
            blocks: u64,
        }
        match method {
            "getfeerate" => {
                let within: Within = params.read()?;
                result(&json!({ "rate": 1_000 * within.blocks }))
            }
            "sendtransaction" => Err(RpcError::new(RpcError::TRANSACTION_REFUSED, "not today")),
            _ => self.0.call(method, params),
        }
    }
}

/// Serves on a free port until the test ends.
fn serve<S: Service + Send + 'static>(service: Arc<S>) -> SocketAddr {
    let server = Server::bind((Ipv4Addr::LOCALHOST, 0).into()).unwrap();
    let address = server.address().unwrap();
    std::thread::spawn(move || server.serve(service));
    address
}

fn new_node(dir: &Path) -> TestNode {
    std::fs::create_dir(dir).unwrap();
    let fs = DirFs::open(dir).unwrap();
    let (index, rules) = (MemoryIndex::default(), regtest(Spending::REAL));
    let genesis = genesis_block().unwrap();
    let store = ChainStore::open(fs, 1 << 24, index, rules, GENESIS_ID, &genesis).unwrap();
    Node::new("regtest", GENESIS_ID, store, || 1_798_070_400)
}

#[derive(Deserialize)]
struct Template {
    reward_atoms: u64,
    target: Hex<Hash32>,
    block: Hex<Vec<u8>>,
}

/// Mines one block and returns its reward.
fn mine(node: SocketAddr, payee: Hash32) -> u64 {
    let payee = json!({ "locking_digest": Hex(payee) });
    let mut template: Template = call(node, "getblocktemplate", payee).unwrap();
    let target = U256::from_be_bytes(&template.target.0);
    assert!(solve(&mut template.block.0, &target, 10_000));
    let block = json!({ "block": template.block });
    let submitted: Value = call(node, "submitblock", block).unwrap();
    assert_eq!(submitted["status"], "active");
    template.reward_atoms
}

type Run = fn(&[String], &mut dyn std::io::BufRead, &mut dyn std::io::Write) -> Result<(), String>;

fn run(program: Run, args: &[&str], input: &str) -> Result<String, String> {
    let args: Vec<String> = args.iter().map(|&arg| arg.to_owned()).collect();
    let mut output = Vec::new();
    program(&args, &mut input.as_bytes(), &mut output)?;
    Ok(String::from_utf8(output).unwrap())
}

const STRANGER: Hash32 = [0x33; 32];

#[test]
fn a_restored_wallet_finds_its_coins_and_pays() {
    let dir = Dir::new();
    let service = Arc::new(new_node(&dir.0.join("node")));
    let refusing = serve(Arc::new(Faulty(service.clone(), vec![REFUSES])));
    let node = serve(service.clone());
    let offline = |args: &[&str], input: &str| run(wallet::cli::run, args, input).unwrap();
    let at = |node: SocketAddr, args: &[&str], input: &str| {
        let port = node.port().to_string();
        let args = [args, &["--port", &port]].concat();
        run(wallet_online::run, &args, input)
    };
    let online = |args: &[&str]| at(node, args, "").unwrap();
    let genesis = to_hex(&GENESIS_ID);
    let (lost, restored, other) = (dir.file("lost"), dir.file("restored"), dir.file("other"));
    for wallet in [&lost, &other] {
        let network = ["--network", "regtest", "--genesis", &genesis];
        offline(&[&["new", wallet][..], &network].concat(), "");
    }
    let address = |wallet: &str, options: &[&str]| -> String {
        let args = [&["address", wallet], options].concat();
        offline(&args, "").trim().to_owned()
    };

    // Coins on every branch of every scheme, at the ends of what is searched. Index 38 comes
    // before 19, without which it is out of reach.
    let mut coins = Vec::new();
    for options in [
        &["--index", "38", "--scheme", "sha2"][..],
        &["--index", "19", "--scheme", "sha2"],
        &["--index", "0", "--scheme", "sha2"],
        &["--index", "19", "--scheme", "sha2", "--change"],
        &["--index", "0"],
        &["--index", "1", "--change"],
    ] {
        let to: Address = address(&lost, options).parse().unwrap();
        coins.push(mine(node, to.locking_digest));
    }
    // Further than the usual search goes.
    let far = address(&other, &["--index", "20", "--scheme", "sha2"]);
    let far = mine(node, far.parse::<Address>().unwrap().locking_digest);
    // The coins of the blocks 1 to 4 can be spent in block 724.
    for _ in 8..=723 {
        mine(node, STRANGER);
    }

    // A clean machine knows the recovery text, the genesis ID and the node, and nothing else.
    let text = offline(&["backup", &lost], "");
    std::fs::remove_file(&lost).unwrap();
    offline(&["restore", &restored, "--genesis", &genesis], &text);
    let balance = |height: u32, [ready, mined, coming]: [&[u64]; 3]| {
        let total = |coins: &[u64]| {
            let atoms = coins_text(coins.iter().sum());
            format!("{atoms} in {} coin(s)", coins.len())
        };
        format!(
            "Height   {height}\nReady    {}\nMined    {}, less than 720 blocks ago\n\
             Coming   {}, in payments that wait for a block\n",
            total(ready),
            total(mined),
            total(coming)
        )
    };
    assert_eq!(
        online(&["balance", &restored]),
        balance(723, [&coins[..4], &coins[4..], &[]])
    );

    let to = address(&other, &[]);
    let (first, second) = (dir.file("first"), dir.file("second"));
    let (never, last) = (dir.file("never"), dir.file("last"));
    let send = |node, amount: &str, options: &[&str]| {
        let payment = ["send", &restored, &to, amount, "--fee", "0.0002"];
        at(node, &[&payment[..], options].concat(), "yes\n")
    };
    // A node that asks for 5,000 gets five times the lowest fee, and more than 100 times nothing.
    let asks = |rate: u64| {
        let faults = vec![("getfeerate", Ok(json!({ "rate": rate }))), REFUSES];
        let node = serve(Arc::new(Faulty(service.clone(), faults)));
        let file = dir.file(&format!("rate-{rate}"));
        let args = ["send", &restored, &to, "10", "--out", &file, "--yes"];
        let mut output = Vec::new();
        let port = node.port().to_string();
        let args = [&args[..], &["--port", &port]].concat();
        let args: Vec<_> = args.into_iter().map(str::to_owned).collect();
        let error = wallet_online::run(&args, &mut &b""[..], &mut output).unwrap_err();
        (
            String::from_utf8(output).unwrap(),
            error,
            Path::new(&file).exists(),
        )
    };
    for (rate, fee) in [(5_000, "0.00084500"), (100_000, "0.01690000")] {
        let (output, _, _) = asks(rate);
        assert!(output.contains(&format!("Fee      {fee} CTN")), "{output}");
    }
    let rising = serve(Arc::new(Rising(service.clone())));
    let port = rising.port().to_string();
    for (options, fee) in [(&[][..], "0.00050700"), (&["--within", "7"], "0.00118300")] {
        let file = dir.file(fee);
        let args = [
            "send", &restored, &to, "10", "--out", &file, "--yes", "--port", &port,
        ];
        let args = [&args[..], options].concat();
        let args: Vec<_> = args.into_iter().map(str::to_owned).collect();
        let mut output = Vec::new();
        wallet_online::run(&args, &mut &b""[..], &mut output).unwrap_err();
        let output = String::from_utf8(output).unwrap();
        assert!(output.contains(&format!("Fee      {fee} CTN")), "{output}");
    }
    let (output, error, signed) = asks(100_001);
    assert!(output.is_empty() && !signed, "{output}");
    assert!(
        error.contains("more than 100 times the lowest fee"),
        "{error}"
    );
    // The first try waits when the next one takes its place, and pays the default fee: 16,900 for
    // two inputs and two outputs. The next one pays for both.
    let early = dir.file("early");
    let payment = ["send", &restored, &to, "10", "--out", &early, "--yes"];
    let sent = online(&payment);
    assert!(sent.contains("Fee      0.00016900 CTN"), "{sent}");
    let payment = ["send", &restored, &to, "10.5", "--out", &first];
    let sent = at(
        node,
        &[&payment[..], &["--instead-of", &early]].concat(),
        "yes\n",
    );
    let sent = sent.unwrap();
    let info: Value = call(node, "getchaininfo", json!({})).unwrap();
    assert_eq!(info["pending_transactions"], 1);
    // It spends the two largest coins, which are the oldest ones.
    let change = coins[0] + coins[1] - 1_050_033_800;
    for line in [
        format!("Pays     10.50000000 CTN to {to}"),
        format!(
            "Change   {} back to this wallet, shake change key 2",
            coins_text(change)
        ),
        "Leaves   10.50033800 CTN in total, with 1 payment(s)".into(),
        "Type yes to sign: Signed.".into(),
    ] {
        assert!(sent.lines().any(|l| l == line), "{line}\n{sent}");
    }
    // The pending payment consumes two mature inputs. Its change is not ready,
    // and neither are the two immature rewards. Match against the mined amounts.
    let breakdown = online(&["balance", &restored, "--json"]);
    assert_eq!(
        serde_json::from_str::<Value>(&breakdown).unwrap(),
        json!({
            "height": "723",
            "gap": 20,
            "scope": "finite_search_with_node_pending",
            "ready_atoms": (coins[2] + coins[3]).to_string(),
            "immature_reward_atoms": (coins[4] + coins[5]).to_string(),
            "pending_including_change_atoms": change.to_string(),
        })
    );

    let text = std::fs::read_to_string(&first).unwrap();
    let transaction = json!({ "transaction": text.trim() });
    let known: Value = call(node, "sendtransaction", transaction).unwrap();
    let id = known["txid"].as_str().unwrap();
    let waiting = sent.lines().last().unwrap();
    assert_eq!(waiting, format!("Waiting for a block: {id}"));
    // Submitting it again is harmless.
    assert_eq!(online(&["submit", &first]).trim(), waiting);

    // This one never gets to the node. The wallet says how to pay anew without paying twice.
    let error = send(refusing, "9", &["--out", &never]).unwrap_err();
    for part in [
        "refuses the payment, which is in no block: not today",
        &format!("still in {never} and can go through at any time"),
        &format!("--instead-of {never},"),
    ] {
        assert!(error.contains(part), "{error}");
    }
    // Faults of the node are not refusals, and nothing it says is taken for a proof.
    let other_id = json!({ "txid": to_hex(&STRANGER), "fee_atoms": 7 });
    let damaged = json!({ "id": to_hex(&GENESIS_ID), "block": "00" });
    for (faults, reason) in [
        (
            vec![("sendtransaction", Err((RpcError::INTERNAL, "disk full")))],
            "disk full (code -32603)",
        ),
        (
            vec![("sendtransaction", Ok(other_id))],
            "the node answered for another payment",
        ),
        (
            vec![REFUSES, ("getchaininfo", Ok(json!({ "height": 724 })))],
            "the node does not give block 724",
        ),
        (
            vec![REFUSES, ("getblock", Ok(damaged))],
            "block 0 from the node is damaged",
        ),
    ] {
        let node = serve(Arc::new(Faulty(service.clone(), faults)));
        let error = at(node, &["submit", &never], "").unwrap_err();
        assert!(error.starts_with(reason), "{error}");
        assert!(error.contains(&format!("still in {never}")), "{error}");
    }

    let tip = to_hex(&GENESIS_ID);
    for (answer, reason) in [
        (
            json!({ "tip": tip, "transactions": ["00"], "next": null }),
            "a waiting transaction",
        ),
        (
            json!({ "tip": tip, "transactions": [], "next": 5 }),
            "repeats",
        ),
    ] {
        let faults = vec![("getpending", Ok(answer))];
        let node = serve(Arc::new(Faulty(service.clone(), faults)));
        let error = at(node, &["balance", &restored], "").unwrap_err();
        assert!(error.contains(reason), "{error}");
    }

    let restless = serve(Arc::new(Restless(AtomicU8::new(0))));
    let error = at(restless, &["balance", &restored], "").unwrap_err();
    assert!(error.contains("the chain kept changing"), "{error}");

    let replace = ["--out", &second, "--instead-of", &never];
    let sent = send(node, "11", &replace).unwrap();
    let waiting = sent.lines().last().unwrap();
    let second_id = waiting.strip_prefix("Waiting for a block: ").unwrap();
    let changes = [change, coins[2] + coins[3] - 1_100_020_000];
    assert_eq!(
        online(&["balance", &restored]),
        balance(723, [&[], &coins[4..], &changes])
    );

    mine(node, STRANGER);
    assert_eq!(
        online(&["balance", &other, "--gap", "21"]),
        balance(724, [&[1_050_000_000, 1_100_000_000], &[far], &[]])
    );
    let received = online(&["balance", &other, "--gap", "21", "--json"]);
    let received: Value = serde_json::from_str(&received).unwrap();
    assert_eq!(received["gap"], 21);
    assert_eq!(received["ready_atoms"], "2150000000");
    assert_eq!(received["immature_reward_atoms"], far.to_string());
    assert_eq!(received["pending_including_change_atoms"], "0");
    // The node refuses a payment that is in a block. For the wallet it is paid.
    for _ in 0..2 {
        let paid = format!("Paid in block 724: {id}\n");
        assert_eq!(online(&["submit", &first]), paid);
        mine(node, STRANGER);
    }
    // So it cannot be replaced any more.
    let replace = ["--out", &last, "--instead-of", &first];
    let error = send(node, "9", &replace).unwrap_err();
    assert!(error.contains("a new one could pay twice"), "{error}");
    // This one lost its coins to its replacement, so the payee has been paid.
    let error = at(node, &["submit", &never], "").unwrap_err();
    assert!(error.starts_with("Not paid: "), "{error}");
    let by =
        format!("Block 724 contains another payment that spent a coin of this one: {second_id}\n");
    let advice = "If both were meant to pay the same thing, for example because one was sent \
                  instead of the other, the other one has paid it, so do not pay anew. Otherwise, if \
                  this one was sent instead of an older one, that one may still go through. Submit \
                  it, or, if its address or amount was wrong, use send with --instead-of and its \
                  file. You can pay anew when this message comes for every payment you signed for \
                  the same thing, and some more blocks have followed each block that it names.";
    for part in [&by, advice] {
        assert!(error.contains(part), "{error}");
    }

    // Without an answer the wallet cannot know, so it says so and warns.
    let error = run(wallet_online::run, &["submit", &never, "--port", "1"], "").unwrap_err();
    for part in ["the node cannot be used", "Submit that file again."] {
        assert!(error.contains(part), "{error}");
    }

    // All coins but one CTN, also the far one, with the default fee and without a question. The fee
    // is for three inputs and two outputs.
    let all = coins_text(1_050_000_000 + 1_100_000_000 + far - 100_000_000);
    let all = all.trim_end_matches(" CTN");
    let to = address(&restored, &["--index", "2"]);
    let options = ["--out", &last, "--gap", "21", "--scheme", "sha2", "--yes"];
    let sent = online(&[&["send", &other, &to, all][..], &options].concat());
    for line in [
        "Change   0.99975170 CTN back to this wallet, sha2 change key 0",
        "Fee      0.00024830 CTN",
    ] {
        assert!(sent.lines().any(|l| l == line), "{sent}");
    }
    let next = online(&["receive", &other, "--scheme", "sha2"]);
    assert_eq!(next.trim(), address(&other, &["--scheme", "sha2"]));
    let next = online(&["receive", &other]);
    assert_eq!(next.trim(), address(&other, &["--index", "1"]));
}

#[test]
fn wrong_arguments_are_refused() {
    let dir = Dir(std::env::temp_dir().join(format!("pqr-online-{}", std::process::id())));
    std::fs::create_dir(&dir.0).unwrap();
    let wallet = dir.file("wallet");
    let new = ["new", &wallet, "--network", "regtest", "--genesis"];
    let genesis = to_hex(&GENESIS_ID);
    run(wallet::cli::run, &[&new[..], &[&genesis]].concat(), "").unwrap();
    let damaged = dir.file("damaged");
    std::fs::write(&damaged, "00ff\n").unwrap();
    // A transaction that pays a miner is not a payment.
    let mined = dir.file("mined");
    let genesis = Block::decode(&genesis_block().unwrap()).unwrap();
    std::fs::write(&mined, to_hex(&genesis.txs.as_slice()[0].encode())).unwrap();
    let regtest = "rctn1qqenxvenxvenxvenxvenxvenxvenxvenxvenxvenxvenxvenxvenxg6kf5k";
    let testnet = "tctn1qqnpsdkxj7lshxm6knc3hx6p4prjghnahghgtxqvc26a640cdcls6780wgv";
    for (args, error) in [
        (&[][..], "continuon-wallet-online"),
        (&["spend"], "no command spend"),
        (&["balance", &wallet, "--port", "65536"], "--port needs"),
        // Nothing listens on port 1.
        (
            &["balance", &wallet, "--port", "1"],
            "the node cannot be used",
        ),
        (&["balance"], "exactly: the wallet file"),
        (&["balance", &wallet, "--gap", "19"], "--gap needs"),
        (&["send", &wallet, regtest, "1"], "--out is missing"),
        (
            &["send", &wallet, regtest, "1", "--out", "x", "--within", "0"],
            "--within needs a number from 1",
        ),
        (
            &["send", &wallet, regtest, "--out", "x"],
            "exactly: the wallet file, the address",
        ),
        (
            &["send", &wallet, regtest, "1,5", "--out", "x"],
            "1,5 is not an amount",
        ),
        (
            &["send", &wallet, regtest, "1", "--out", "x", "--fee", "-1"],
            "-1 is not an amount",
        ),
        (
            &["send", &wallet, testnet, "1", "--out", "x"],
            "it belongs to another network",
        ),
        (&["submit", &wallet], "not hexadecimal"),
        (&["submit", &damaged], "is not a payment"),
        (&["submit", &mined], "is not a payment"),
        (
            &[
                "send",
                &wallet,
                regtest,
                "1",
                "--out",
                "x",
                "--instead-of",
                &damaged,
            ],
            "is not a payment",
        ),
    ] {
        let refusal = run(wallet_online::run, args, "").unwrap_err();
        assert!(refusal.contains(error), "{args:?}: {refusal}");
    }
}

/// Paying anew instead of a payment that never arrived must not take back another one that waits.
#[test]
fn paying_anew_leaves_other_payments_alone() {
    let name = format!("pqr-instead-{}", std::process::id());
    let dir = Dir(std::env::temp_dir().join(name));
    std::fs::create_dir(&dir.0).unwrap();
    let service = Arc::new(new_node(&dir.0.join("node")));
    let refusing = serve(Arc::new(Faulty(service.clone(), Vec::from([REFUSES]))));
    let node = serve(service);
    let offline = |args: &[&str]| run(wallet::cli::run, args, "").unwrap();
    let genesis = to_hex(&GENESIS_ID);
    let new_wallet = |name: &str| {
        let file = dir.file(name);
        offline(&["new", &file, "--network", "regtest", "--genesis", &genesis]);
        let address = offline(&["address", &file]).trim().to_owned();
        (file, address)
    };
    let (me, mine_at) = new_wallet("me");
    let ((_, alice), (_, bob)) = (new_wallet("alice"), new_wallet("bob"));
    for _ in 0..3 {
        mine(node, mine_at.parse::<Address>().unwrap().locking_digest);
    }
    for _ in 0..720 {
        mine(node, STRANGER);
    }
    let pay = |node: SocketAddr, to: &str, out: &str, more: &[&str]| {
        let port = node.port().to_string();
        let args = ["send", &me, to, "3", "--out", out, "--yes", "--port", &port];
        run(wallet_online::run, &[&args[..], more].concat(), "")
    };
    let [first, second, third] = ["first", "second", "third"].map(|name| dir.file(name));
    let waiting = || {
        let answer: Value = call(node, "getpending", json!({})).unwrap();
        answer["transactions"].as_array().unwrap().clone()
    };

    // The payment to Alice does not arrive. The one to Bob waits, with the same coin.
    pay(refusing, &alice, &first, &["--fee", "0.0001794"]).unwrap_err();
    pay(node, &bob, &second, &[]).unwrap();
    let to_bob = waiting();
    assert_eq!(to_bob.len(), 1);
    let bytes: Hex<Vec<u8>> = serde_json::from_value(to_bob[0].clone()).unwrap();
    let paid = Transaction::decode(&bytes.0).unwrap();
    let id = to_hex(&txid(&tagged_sha3, paid.base()));
    // Submitting Alice's again must not cancel Bob's.
    let port = node.port().to_string();
    let error = run(wallet_online::run, &["submit", &first, "--port", &port], "").unwrap_err();
    assert!(waiting() == to_bob, "{error}");
    assert!(error.starts_with("Not submitted: "), "{error}");
    for part in [
        &format!("spends the same coin: {id}\n"),
        &format!("still in {first} and can go through"),
    ] {
        assert!(error.contains(part), "{error}");
    }
    // Alice's again, as the program says. It may refuse, but Bob's payment has to stay.
    let answer = pay(node, &alice, &third, &["--instead-of", &first]);
    assert!(waiting() == to_bob, "{answer:?}");
    let error = answer.unwrap_err();
    assert!(
        error.starts_with("This would also cancel another payment"),
        "{error}"
    );
    assert!(error.contains(&format!("for a block: {id}\n")), "{error}");
    // Bob's payment itself can be replaced.
    pay(node, &bob, &third, &["--instead-of", &second]).unwrap();
    assert_eq!(waiting().len(), 1);
    assert!(waiting() != to_bob);
}

/// A replacement can spend more coins than the payment before it. If a block takes one of those, the
/// replacement is dead but the first payment is not, so the program must not send the user to a new
/// payment yet.
#[test]
fn a_lost_replacement_leads_back_to_the_first_payment() {
    let name = format!("pqr-lost-{}", std::process::id());
    let dir = Dir(std::env::temp_dir().join(name));
    std::fs::create_dir(&dir.0).unwrap();
    let service = Arc::new(new_node(&dir.0.join("node")));
    let refusing = serve(Arc::new(Faulty(service.clone(), Vec::from([REFUSES]))));
    let node = serve(service);
    let offline = |args: &[&str]| run(wallet::cli::run, args, "").unwrap();
    let genesis = to_hex(&GENESIS_ID);
    let new_wallet = |name: &str| {
        let file = dir.file(name);
        offline(&["new", &file, "--network", "regtest", "--genesis", &genesis]);
        let address = offline(&["address", &file]).trim().to_owned();
        (file, address)
    };
    let ((bank, bank_at), (me, mine_at)) = (new_wallet("bank"), new_wallet("me"));
    let ((alice, alice_at), (_, bob_at)) = (new_wallet("alice"), new_wallet("bob"));
    for _ in 0..2 {
        mine(node, bank_at.parse::<Address>().unwrap().locking_digest);
    }
    for _ in 0..720 {
        mine(node, STRANGER);
    }
    let port = node.port().to_string();
    let pay = |node: SocketAddr, from: &str, to: &str, amount: &str, out: &str, more: &[&str]| {
        let port = node.port().to_string();
        let args = [
            "send", from, to, amount, "--out", out, "--yes", "--port", &port,
        ];
        run(wallet_online::run, &[&args[..], more].concat(), "")
    };
    let submit = |file: &str| run(wallet_online::run, &["submit", file, "--port", &port], "");
    let [first, second] = ["first", "second"].map(|name| dir.file(name));

    // Alice's payment takes the only coin. Its replacement takes a larger one as well. Both are lost.
    pay(node, &bank, &mine_at, "1", &dir.file("coin-1"), &[]).unwrap();
    mine(node, STRANGER);
    pay(refusing, &me, &alice_at, "0.9999", &first, &[]).unwrap_err();
    pay(node, &bank, &mine_at, "1.5", &dir.file("coin-2"), &[]).unwrap();
    mine(node, STRANGER);
    let instead = ["--instead-of", first.as_str()];
    pay(refusing, &me, &alice_at, "0.9999", &second, &instead).unwrap_err();
    // Bob's payment takes the larger coin.
    pay(node, &me, &bob_at, "1.2", &dir.file("to-bob"), &[]).unwrap();
    mine(node, STRANGER);

    let error = submit(&second).unwrap_err();
    assert!(error.starts_with("Not paid: "), "{error}");
    let advice =
        "if this one was sent instead of an older one, that one may still go through. Submit it";
    assert!(error.contains(advice), "{error}");
    // The advice is right: the first payment still goes through, and Alice is paid once.
    let answer = submit(&first).unwrap();
    assert!(answer.starts_with("Waiting for a block: "), "{answer}");
    mine(node, STRANGER);
    let balance = run(
        wallet_online::run,
        &["balance", &alice, "--port", &port],
        "",
    )
    .unwrap();
    assert!(balance.contains("0.99990000 CTN in 1 coin(s)"), "{balance}");
}

/// Counts the blocks that are asked for.
struct Counting(Arc<TestNode>, AtomicU32, AtomicU32);

impl Service for Counting {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        self.2.fetch_add(1, Ordering::Relaxed);
        if method == "getblock" {
            self.1.fetch_add(1, Ordering::Relaxed);
        }
        self.0.call(method, params)
    }
}

/// The saved scan makes commands fast and never changes what they say.
#[test]
fn a_saved_scan_changes_only_the_speed() {
    let name = format!("pqr-saved-{}", std::process::id());
    let dir = Dir(std::env::temp_dir().join(name));
    std::fs::create_dir(&dir.0).unwrap();
    let genesis = to_hex(&GENESIS_ID);
    let offline = |args: &[&str], input: &str| run(wallet::cli::run, args, input).unwrap();
    let (me, copy) = (dir.file("me"), dir.file("copy"));
    let network = ["--network", "regtest", "--genesis", &genesis];
    offline(&[&["new", &me][..], &network].concat(), "");
    let text = offline(&["backup", &me], "");
    let restore = |file: &str| offline(&["restore", file, "--genesis", &genesis], &text);
    restore(&copy);
    let key = |index: &str| -> Hash32 {
        let address = offline(&["address", &me, "--index", index], "");
        address.trim().parse::<Address>().unwrap().locking_digest
    };
    let (scan, scan_copy) = (format!("{me}.scan"), format!("{copy}.scan"));
    let new = format!("{scan}.new");

    // Two nodes that agree about the blocks 1 to 5. The second one has the longer chain.
    let services = ["one", "two"].map(|name| {
        let node = Arc::new(new_node(&dir.0.join(name)));
        Arc::new(Counting(node, AtomicU32::new(0), AtomicU32::new(0)))
    });
    let [one, two] = services.each_ref().map(|service| serve(service.clone()));
    for to in [key("0"), STRANGER, STRANGER, STRANGER, STRANGER] {
        mine(one, to);
    }
    for height in 1..=5 {
        let block: Value = call(one, "getblock", json!({ "height": height })).unwrap();
        let block = json!({ "block": block["block"] });
        let _: Value = call(two, "submitblock", block).unwrap();
    }
    mine(one, key("1"));
    mine(two, STRANGER);
    mine(two, key("0"));

    let at = |node: SocketAddr, command: &str, wallet: &str| {
        let count = || {
            let all = services.iter().map(|s| s.1.load(Ordering::Relaxed));
            all.sum::<u32>()
        };
        let before = count();
        let port = node.port().to_string();
        let said = run(wallet_online::run, &[command, wallet, "--port", &port], "");
        (said.unwrap(), count() - before)
    };
    // What a wallet says that has only just been restored.
    let truth = [one, two].map(|node| {
        let _ = std::fs::remove_file(&scan_copy);
        at(node, "balance", &copy).0
    });
    assert!(truth[0].starts_with("Height   6\n") && truth[0].contains("in 2 coin(s)"));
    assert!(truth[1].starts_with("Height   7\n") && truth[1].contains("in 2 coin(s)"));

    // Blocks 0 to 6 and the question for the next one, and then only the last two of these.
    assert_eq!(at(one, "balance", &me), (truth[0].clone(), 8));
    assert_eq!(at(one, "balance", &me), (truth[0].clone(), 2));
    let sound = std::fs::read(&scan).unwrap();
    // The same saved scan used with and without progress has byte-identical stdout and RPC counts.
    let with_progress = |node: SocketAddr, enabled: bool| {
        let port = node.port().to_string();
        let mut args = vec!["balance".to_owned(), me.clone(), "--port".into(), port];
        if enabled {
            args.push("--progress".into());
        }
        let all = || {
            services
                .iter()
                .map(|s| s.2.load(Ordering::Relaxed))
                .sum::<u32>()
        };
        let before = all();
        let result = std::process::Command::new(env!("CARGO_BIN_EXE_continuon-wallet-online"))
            .args(args)
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        (
            result.stdout,
            all() - before,
            String::from_utf8(result.stderr).unwrap(),
        )
    };
    let quiet = with_progress(one, false);
    let detailed = with_progress(one, true);
    assert_eq!((&quiet.0, quiet.1), (&detailed.0, detailed.1));
    assert!(quiet.2.is_empty());
    assert!(detailed.2.contains("sampled tip 6"));
    assert!(detailed.2.contains("Wallet scan returned at height 6"));
    // The new branch checks the old height, moves backwards, then scans the new suffix.
    let reorg = with_progress(two, true);
    assert_eq!(String::from_utf8(reorg.0).unwrap(), truth[1]);
    assert!(reorg.2.contains("revisiting earlier or repeated heights"));
    assert!(reorg.2.contains("Wallet scan returned at height 7"));
    std::fs::write(&scan, &sound).unwrap();

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = std::fs::metadata(&scan).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o600);
    }
    // Block 6 is another one there. Block 5 is the same, and 6, 7 and 8 come after it.
    assert_eq!(at(two, "balance", &me), (truth[1].clone(), 5));
    // Key 1 is used only in the first node's chain.
    for (node, next) in [(one, "2"), (two, "1")] {
        let next = offline(&["address", &me, "--index", next], "");
        assert_eq!(at(node, "receive", &me).0, next);
    }

    // An outdated file is as good as before.
    std::fs::write(&scan, &sound).unwrap();
    assert_eq!(at(two, "balance", &me), (truth[1].clone(), 5));
    // A damaged one is replaced, and what an interrupted command left is no obstacle.
    let mut damaged = sound.clone();
    damaged[sound.len() / 2] ^= 1;
    std::fs::write(&scan, &damaged).unwrap();
    std::fs::write(&new, &sound[..100]).unwrap();
    assert_eq!(at(one, "balance", &me), (truth[0].clone(), 8));
    assert_eq!(at(one, "balance", &me), (truth[0].clone(), 2));
    assert!(!Path::new(&new).exists());

    // Another wallet can have the name of either file, and nothing may destroy its seed.
    for name in [&scan, &new] {
        std::fs::remove_file(&scan).unwrap();
        restore(name);
        let seed = std::fs::read(name).unwrap();
        assert_eq!(at(one, "balance", &me), (truth[0].clone(), 8));
        assert!(std::fs::read(name).unwrap() == seed);
        assert!(!Path::new(if name == &scan { &new } else { &scan }).exists());
        std::fs::remove_file(name).unwrap();
        std::fs::write(&scan, &sound).unwrap();
    }

    // Another wallet under the old name does not take over the old one's coins.
    std::fs::remove_file(&me).unwrap();
    offline(&[&["new", &me][..], &network].concat(), "");
    let (empty, read) = at(one, "balance", &me);
    assert!(
        empty.contains("Mined    0.00000000 CTN in 0 coin(s)"),
        "{empty}"
    );
    assert_eq!(read, 8);
}

#[test]
fn saved_balance_preview_is_local_and_read_only() {
    use std::process::Command;

    // A separate directory so this can run concurrently with the long restore test.
    let path = std::env::temp_dir().join(format!("ctn-preview-{}", std::process::id()));
    std::fs::create_dir(&path).unwrap();
    let dir = Dir(path);
    let service = Arc::new(new_node(&dir.0.join("node")));
    let node = serve(service);
    let genesis = to_hex(&GENESIS_ID);
    let wallet = dir.file("wallet");
    let other = dir.file("other");
    for path in [&wallet, &other] {
        run(
            wallet::cli::run,
            &["new", path, "--network", "regtest", "--genesis", &genesis],
            "",
        )
        .unwrap();
    }
    let cache = format!("{wallet}.scan");
    let preview = |path: &str| {
        Command::new(env!("CARGO_BIN_EXE_continuon-wallet-online"))
            .args(["balance-preview", path])
            .output()
            .unwrap()
    };
    let fails = |path: &str, reason: &str| {
        let result = preview(path);
        assert!(!result.status.success());
        assert!(result.stdout.is_empty());
        let error = String::from_utf8(result.stderr).unwrap();
        assert!(error.contains(reason), "{error}");
    };

    fails(&wallet, "No saved balance");
    assert!(!Path::new(&cache).exists());
    let address = run(wallet::cli::run, &["address", &wallet], "").unwrap();
    let digest = address.trim().parse::<Address>().unwrap().locking_digest;
    let port = node.port().to_string();
    let balance = || {
        run(
            wallet_online::run,
            &["balance", &wallet, "--port", &port],
            "",
        )
        .unwrap()
    };
    balance();
    let zero = preview(&wallet);
    assert!(zero.status.success());
    let zero = String::from_utf8(zero.stdout).unwrap();
    assert!(zero.contains("Last scanned height: 0"), "{zero}");
    assert!(zero.contains("0.00000000 CTN"), "{zero}");
    assert!(
        zero.contains("a zero here does not prove none exist"),
        "{zero}"
    );
    let reward = mine(node, digest);
    balance();
    let info: Value = call(node, "getchaininfo", json!({})).unwrap();
    let original = std::fs::read(&cache).unwrap();
    let wallet_before = std::fs::read(&wallet).unwrap();
    let result = preview(&wallet);
    assert!(result.status.success(), "{:?}", result.stderr);
    assert!(result.stderr.is_empty());
    let first = String::from_utf8(result.stdout).unwrap();
    for text in [
        "NOT a current balance",
        "Last scanned height: 1",
        info["tip"].as_str().unwrap(),
        &coins_text(reward),
        "Pending payments are omitted",
        "shake receive 0..40, change 0..40",
        "sha2 receive 0..40, change 0..40",
        "a zero here does not prove none exist",
    ] {
        assert!(first.contains(text), "{text}\n{first}");
    }
    assert_eq!(std::fs::read(&cache).unwrap(), original);
    assert_eq!(std::fs::read(&wallet).unwrap(), wallet_before);

    // A new block pays the wallet; preview is still dated and unchanged until an online scan.
    let second_reward = mine(node, digest);
    assert_eq!(preview(&wallet).stdout, first.as_bytes());
    assert_eq!(std::fs::read(&cache).unwrap(), original);
    balance();
    let second_result = preview(&wallet);
    assert!(second_result.status.success());
    let second = String::from_utf8(second_result.stdout).unwrap();
    assert!(second.contains("Last scanned height: 2"), "{second}");
    assert!(
        second.contains(&coins_text(reward + second_reward)),
        "{second}"
    );

    std::fs::write(format!("{other}.scan"), &original).unwrap();
    fails(&other, "belongs to another wallet");
    // A copy of the valid scan with one byte changed is not displayed or rewritten.
    let mut damaged = original;
    damaged[0] ^= 1;
    std::fs::write(&cache, &damaged).unwrap();
    fails(&wallet, "damaged");
    assert_eq!(std::fs::read(&cache).unwrap(), damaged);
}

/// Opt-in local wall-clock samples: not a timing gate in the default test suite.
#[test]
#[ignore = "wallet scan benchmark; run explicitly with --ignored --nocapture"]
fn benchmark_cold_warm_deleted_scan() {
    use std::{fs, time::Instant};
    const BLOCKS: u64 = 64;
    let repeats = std::env::var("CONTINUON_WALLET_BENCH_REPEATS")
        .ok()
        .map_or(50, |value| {
            value.parse::<usize>().expect("positive repeat count")
        });
    assert!(repeats > 0);
    let dir = Dir::new();
    let seed_wallet = dir.file("seed-wallet");
    let genesis = to_hex(&GENESIS_ID);
    let offline = |args: &[&str], input: &str| run(wallet::cli::run, args, input).unwrap();
    offline(
        &[
            "new",
            &seed_wallet,
            "--network",
            "regtest",
            "--genesis",
            &genesis,
        ],
        "",
    );
    let backup = offline(&["backup", &seed_wallet], "");
    let address = offline(&["address", &seed_wallet], "");
    let owned = address.trim().parse::<Address>().unwrap().locking_digest;
    let service = Arc::new(new_node(&dir.0.join("node")));
    let counter = Arc::new(Counting(
        service.clone(),
        AtomicU32::new(0),
        AtomicU32::new(0),
    ));
    let node = serve(counter.clone());
    let mut atoms = 0;
    for h in 1..=BLOCKS {
        let is_ours = h == 1 || h == BLOCKS;
        let amount = mine(node, if is_ours { owned } else { STRANGER });
        if is_ours {
            atoms += amount;
        }
    }
    let truth = format!(
        "Height   {BLOCKS}\nReady    0.00000000 CTN in 0 coin(s)\nMined    {} in 2 coin(s), less than 720 blocks ago\nComing   0.00000000 CTN in 0 coin(s), in payments that wait for a block\n",
        coins_text(atoms)
    );
    let timed = |wallet: &str| {
        let port = node.port().to_string();
        let before = counter.1.load(Ordering::Relaxed);
        let start = Instant::now();
        let answer = run(
            wallet_online::run,
            &["balance", wallet, "--port", &port],
            "",
        )
        .unwrap();
        let elapsed = start.elapsed().as_micros() as u64;
        let reads = counter.1.load(Ordering::Relaxed) - before;
        assert_eq!(answer, truth);
        (elapsed, reads)
    };
    let mut samples = [Vec::new(), Vec::new(), Vec::new()];
    for i in 0..repeats {
        let wallet = dir.file(&format!("restored-{i}"));
        let scan = format!("{wallet}.scan");
        offline(&["restore", &wallet, "--genesis", &genesis], &backup);
        let original = fs::read(&wallet).unwrap();
        assert!(!Path::new(&scan).exists());
        let cold = timed(&wallet);
        assert!(Path::new(&scan).exists());
        let warm = timed(&wallet);
        fs::remove_file(&scan).unwrap();
        let deleted = timed(&wallet);
        assert!(Path::new(&scan).exists());
        assert_eq!(fs::read(&wallet).unwrap(), original);
        assert_eq!(cold.1, deleted.1);
        assert_eq!(warm.1, 2);
        assert!(cold.1 > warm.1);
        for (sample, (time, reads)) in samples.iter_mut().zip([cold, warm, deleted]) {
            sample.push((time, reads));
        }
        println!(
            "wallet_scan_sample {}",
            json!({"sample":i+1,"cold_us":cold.0,"warm_us":warm.0,"deleted_us":deleted.0,"cold_getblock":cold.1,"warm_getblock":warm.1,"deleted_getblock":deleted.1})
        );
        fs::remove_file(&wallet).unwrap();
        fs::remove_file(&scan).unwrap();
    }
    for (case, rows) in ["cold", "warm", "deleted"].into_iter().zip(samples) {
        let mut times: Vec<_> = rows.iter().map(|row| row.0).collect();
        let mut calls: Vec<_> = rows.iter().map(|row| row.1).collect();
        times.sort_unstable();
        calls.sort_unstable();
        let median = |v: &[u64]| (v[(v.len() - 1) / 2] as f64 + v[v.len() / 2] as f64) / 2.0;
        println!(
            "wallet_scan_summary {}",
            json!({"case":case,"repeats":repeats,"min_us":times[0],"median_us":median(&times),"max_us":times[times.len()-1],"p95_us":times[(times.len()*95).div_ceil(100)-1],"min_getblock":calls[0],"max_getblock":calls[calls.len()-1]})
        );
    }

    // Interrupted scan after a few real block reads: no partial result or saved scan.
    struct Interrupted(Arc<TestNode>, AtomicU32);
    impl Service for Interrupted {
        fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
            if method == "getblock" && self.1.fetch_add(1, Ordering::Relaxed) == 3 {
                return Err(RpcError::new(
                    RpcError::INTERNAL,
                    "scan interrupted by test",
                ));
            }
            self.0.call(method, params)
        }
    }
    let wallet = dir.file("interrupted");
    offline(&["restore", &wallet, "--genesis", &genesis], &backup);
    let interrupted = Arc::new(Interrupted(service, AtomicU32::new(0)));
    let interrupted_node = serve(interrupted.clone());
    let port = interrupted_node.port().to_string();
    let error = run(
        wallet_online::run,
        &["balance", &wallet, "--port", &port],
        "",
    )
    .unwrap_err();
    assert!(error.contains("scan interrupted by test"));
    assert_eq!(interrupted.1.load(Ordering::Relaxed), 4);
    assert!(!Path::new(&format!("{wallet}.scan")).exists());
    let retry = timed(&wallet);
    assert!(Path::new(&format!("{wallet}.scan")).exists());
    println!(
        "wallet_scan_interrupted {}",
        json!({"block_requests_before_error":4,"retry_us":retry.0,"retry_getblock":retry.1,"retry_matches":true})
    );
}

/// Isolates chain-scan and saved-history costs; prederives real wallet keys outside timing.
#[test]
#[ignore = "isolated scan benchmark; run explicitly with --ignored --nocapture"]
fn benchmark_prederived_scan() {
    use core_types::codec::SchemeId;
    use std::time::Instant;
    use wallet::file::Wallet;
    use wallet::history::History;
    use wallet::keys::{Branch, KeyPath, Network, Seed};
    use wallet::scan::{resume, GAP};

    let dir = Dir::new();
    let wallet = Wallet {
        network: Network::Regtest,
        genesis_id: GENESIS_ID,
        seed: Seed::from_bytes(&[42; 32]),
    };
    // History derives a GAP-sized cushion beyond the requested GAP. Index this
    // whole fixture range in advance; any unexpected request fails the test.
    let paths: Vec<_> = std::thread::scope(|scope| {
        let mut jobs = Vec::new();
        for scheme in [SchemeId::Sha2_128s, SchemeId::Shake128s] {
            for branch in [Branch::Receive, Branch::Change] {
                let wallet = &wallet;
                jobs.push(scope.spawn(move || {
                    (0..=2 * GAP)
                        .map(|index| {
                            let path = KeyPath {
                                scheme,
                                branch,
                                index,
                            };
                            (path, wallet.key(&path).locking_digest())
                        })
                        .collect::<Vec<_>>()
                }));
            }
        }
        jobs.into_iter()
            .flat_map(|job| job.join().unwrap())
            .collect()
    });
    let digest = |path: &KeyPath| paths.iter().find(|(p, _)| p == path).unwrap().1;
    let owned = digest(&KeyPath {
        scheme: SchemeId::Sha2_128s,
        branch: Branch::Receive,
        index: 0,
    });
    let counter = Arc::new(Counting(
        Arc::new(new_node(&dir.0.join("node"))),
        AtomicU32::new(0),
        AtomicU32::new(0),
    ));
    let node = serve(counter.clone());
    let mut total = 0;
    for h in 1..=64 {
        let ours = h == 1 || h == 64;
        let amount = mine(node, if ours { owned } else { STRANGER });
        if ours {
            total += amount;
        }
    }
    let measure = |saved: Option<&[u8]>| {
        let count = counter.1.load(Ordering::Relaxed);
        let start = Instant::now();
        let saved = saved.map(|bytes| History::from_bytes(&wallet, bytes).unwrap());
        let (found, history) = resume(
            &GENESIS_ID,
            GAP,
            saved,
            digest,
            |height| {
                let answer: Option<Value> =
                    call(node, "getblock", json!({"height":height})).unwrap();
                Ok::<_, std::convert::Infallible>(answer.map(|value| {
                    serde_json::from_value::<Hex<Vec<u8>>>(value["block"].clone())
                        .unwrap()
                        .0
                }))
            },
            &[],
        )
        .unwrap();
        let saved = history.to_bytes(&wallet);
        let us = start.elapsed().as_micros() as u64;
        let calls = counter.1.load(Ordering::Relaxed) - count;
        assert_eq!(found.height, 64);
        assert_eq!(found.coins.len(), 2);
        assert_eq!(
            found
                .coins
                .iter()
                .map(|coin| coin.output.amount.get())
                .sum::<u64>(),
            total
        );
        ((us, calls), found, saved)
    };
    let mut samples = [Vec::new(), Vec::new(), Vec::new()];
    for i in 0..50 {
        let (cold, found, saved) = measure(None);
        let (warm, found_warm, _) = measure(Some(&saved));
        drop(saved);
        let (deleted, found_deleted, _) = measure(None);
        assert_eq!(found, found_warm);
        assert_eq!(found, found_deleted);
        assert_eq!(cold.1, 66);
        assert_eq!(warm.1, 2);
        assert_eq!(deleted.1, 66);
        for (sample, (time, _)) in samples.iter_mut().zip([cold, warm, deleted]) {
            sample.push(time);
        }
        println!(
            "prederived_scan_sample {}",
            json!({"sample":i+1,"cold_us":cold.0,"warm_us":warm.0,"deleted_us":deleted.0,"cold_getblock":cold.1,"warm_getblock":warm.1,"deleted_getblock":deleted.1})
        );
    }
    for (case, mut times) in ["cold", "warm", "deleted"].into_iter().zip(samples) {
        times.sort_unstable();
        println!(
            "prederived_scan_summary {}",
            json!({"case":case,"repeats":50,"min_us":times[0],"median_us":(times[24] as f64+times[25] as f64)/2.0,"p95_us":times[47],"max_us":times[49]})
        );
    }
}
