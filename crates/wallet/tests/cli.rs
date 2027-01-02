//! The commands, from a new wallet to a signed transaction and a restore from the recovery text.

mod support;

use core_types::codec::{
    Amount, BaseTx, BoundedVec, OutPoint, SchemeId, SighashPreimage, Spend, SpendDigests,
    Spendable, Transaction, TxIn, TxOut, Wire,
};
use crypto_diff::slh_dsa::{sha2_128s, shake_128s};
use std::path::PathBuf;
use support::{hex, vectors};
use wallet::file::{from_hex, to_hex, Wallet};
use wallet::keys::{Branch, KeyPath, Network, Seed};
use wallet::request::{ChangeClaim, SigningRequest, Source};

/// A directory for one test, removed at the end.
struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Self {
        let dir =
            std::env::temp_dir().join(format!("continuon-wallet-{name}-{}", std::process::id()));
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

fn run(args: &[&str], input: &str) -> Result<String, String> {
    let args: Vec<String> = args.iter().map(|&arg| arg.to_owned()).collect();
    let mut output = Vec::new();
    wallet::cli::run(&args, &mut input.as_bytes(), &mut output)?;
    Ok(String::from_utf8(output).unwrap())
}

const GENESIS: &str = "695dda9e6c8249f896a16ede50d7f8e5a5d261289547ece799537db77a2213b9";

#[test]
fn a_restored_wallet_has_the_same_addresses() {
    let dir = Dir::new("restore");
    let (first, second) = (dir.file("first"), dir.file("second"));
    let made = run(
        &["new", &first, "--network", "regtest", "--genesis", GENESIS],
        "",
    )
    .unwrap();
    assert!(made.contains("\nrctn1"), "{made}");

    let text = run(&["backup", &first], "").unwrap();
    run(&["restore", &second, "--genesis", GENESIS], &text).unwrap();
    for options in [
        &["--count", "2"][..],
        &["--change", "--index", "4294967294"],
        &["--scheme", "sha2"],
    ] {
        let addresses = |file: &str| run(&[&["address", file][..], options].concat(), "").unwrap();
        assert_eq!(addresses(&first), addresses(&second));
    }
    assert_eq!(
        std::fs::read(&first).unwrap(),
        std::fs::read(&second).unwrap()
    );
}

#[test]
fn addresses_match_the_reference() {
    let dir = Dir::new("address");
    let file = dir.file("wallet");
    let text = vectors("seed")[0][2];
    run(&["restore", &file, "--genesis", GENESIS], text).unwrap();
    let key = |i: usize| format!("{}\n", vectors("key")[i][5]);
    let address = |options: &[&str]| run(&[&["address", &file], options].concat(), "").unwrap();
    assert_eq!(address(&[]), key(0));
    assert_eq!(address(&["--index", "1"]), key(1));
    assert_eq!(address(&["--count", "2"]), key(0) + &key(1));
    assert_eq!(address(&["--change"]), key(2));
    assert_eq!(address(&["--scheme", "sha2"]), key(3));
    assert_eq!(address(&["--count", "0"]), "");
}

#[cfg(unix)]
#[test]
fn only_the_owner_can_read_a_wallet_file() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Dir::new("mode");
    let file = dir.file("wallet");
    run(
        &["new", &file, "--network", "testnet", "--genesis", GENESIS],
        "",
    )
    .unwrap();
    let mode = std::fs::metadata(&file).unwrap().permissions().mode();
    assert_eq!(mode & 0o777, 0o600);
}

#[test]
fn a_file_is_never_replaced() {
    let dir = Dir::new("replace");
    let file = dir.file("wallet");
    let new = ["new", &file, "--network", "testnet", "--genesis", GENESIS];
    run(&new, "").unwrap();
    let before = std::fs::read(&file).unwrap();
    assert!(run(&new, "").is_err());
    assert_eq!(std::fs::read(&file).unwrap(), before);
}

#[test]
fn signing_shows_the_request_and_asks() {
    let dir = Dir::new("sign");
    let (file, request, out) = (dir.file("wallet"), dir.file("request"), dir.file("signed"));
    let [genesis] = vectors("genesis")[0][..] else {
        panic!("one genesis")
    };
    assert_eq!(genesis, GENESIS);
    run(
        &["restore", &file, "--genesis", GENESIS],
        vectors("seed")[0][2],
    )
    .unwrap();
    std::fs::write(&request, vectors("request")[0][0]).unwrap();

    let shown = run(&["show", &file, &request], "").unwrap();
    let expected = format!(
        "\
Network  testnet, genesis {GENESIS}
Pays     30.00000000 CTN to {}
Change   22.49000000 CTN back to this wallet, shake change key 0
Burns    0.00000001 CTN for ever, with the data \"6869\"
Fee      0.01000000 CTN
Spends   52.50000001 CTN from 2 input(s)
Valid    from height 1000
Valid    once every input has its required age, at most 720 blocks
Leaves   30.01000001 CTN in total, with 1 payment(s)
",
        wallet::text::Address {
            network: wallet::keys::Network::Testnet,
            locking_digest: [0x33; 32]
        }
    );
    assert_eq!(shown, expected);

    let sign = ["sign", &file, &request, "--out", &out];
    for answer in ["", "no\n", "y\n"] {
        assert_eq!(run(&sign, answer), Err("nothing was signed".into()));
        assert!(!std::path::Path::new(&out).exists());
    }
    let printed = run(&sign, "yes\n").unwrap();
    assert!(printed.starts_with(&expected), "{printed}");
    let signed = from_hex(std::fs::read_to_string(&out).unwrap().trim()).unwrap();
    let tx = Transaction::decode(&signed).unwrap();
    let original = SigningRequest::decode(&from_hex(vectors("request")[0][0]).unwrap()).unwrap();
    check_whole_bill(&tx, &original);
}

/// The signature on *each* input must cover the entire displayed bill, including the
/// other input. Use the second verifier, not the signer's own self-check, on the saved file.
/// The mutations below are message comparisons, not alternative valid chain histories.
fn check_whole_bill(tx: &Transaction, original: &SigningRequest) {
    assert_eq!(tx.base(), &BaseTx::Spend(original.spend.clone()));
    let witnesses = tx.witness().as_slice();
    assert_eq!(witnesses.len(), 2);
    assert_eq!(witnesses[0].scheme, SchemeId::Shake128s);
    assert_eq!(witnesses[1].scheme, SchemeId::Sha2_128s);

    let spent: Vec<_> = original
        .sources
        .as_slice()
        .iter()
        .map(|s| s.spent)
        .collect();
    let digests = |spend: &Spend, sources: &[Spendable]| {
        SpendDigests::compute(&wallet::tagged_sha3, spend, sources).unwrap()
    };
    let body = &original.spend;
    for (index, witness) in witnesses.iter().enumerate() {
        let bill = SighashPreimage {
            genesis_id: hex(GENESIS),
            min_spend_height: 1000,
            digests: digests(body, &spent),
            total_input_atoms: 5_250_000_001,
            fee_atoms: 1_000_000,
            input_index: index as u32,
            scheme: witness.scheme,
        };
        let verify = match witness.scheme {
            SchemeId::Sha2_128s => sha2_128s::verify_fips,
            SchemeId::Shake128s => shake_128s::verify_fips,
        };
        let accepts = |candidate: SighashPreimage| {
            verify(
                &witness.pubkey,
                &candidate.message(&wallet::tagged_sha3),
                &[],
                witness.signature.as_slice(),
            )
        };
        assert!(accepts(bill));
        let reject = |name: &str, changed| {
            assert!(
                !accepts(changed),
                "{:?} accepted a changed {name}",
                witness.scheme
            );
        };
        let mut changed = bill;
        changed.genesis_id[0] ^= 1;
        reject("network", changed);
        let mut changed = bill;
        changed.fee_atoms += 1;
        reject("fee", changed);
        let mut changed = bill;
        changed.total_input_atoms += 1;
        reject("total", changed);
        let mut changed = bill;
        changed.min_spend_height += 1;
        reject("height", changed);

        let reject_body = |name, spend, sources: &[Spendable]| {
            let mut changed = bill;
            changed.digests = digests(&spend, sources);
            reject(name, changed);
        };
        let other = 1 - index;
        let mut inputs = body.inputs.as_slice().to_vec();
        inputs[other].prevout.vout += 1;
        let mut updated = body.clone();
        updated.inputs = BoundedVec::new(inputs).unwrap();
        reject_body("other input", updated, &spent);

        let mut inputs = body.inputs.as_slice().to_vec();
        inputs[other].min_input_age_blocks += 1;
        let mut updated = body.clone();
        updated.inputs = BoundedVec::new(inputs).unwrap();
        reject_body("other input age", updated, &spent);

        let mut sources = spent.clone();
        sources[other].locking_digest[0] ^= 1;
        reject_body("other input lock", body.clone(), &sources);
        // Preserve the fee and both totals while changing the individual amounts.
        let mut sources = spent.clone();
        sources[0].amount = Amount::new(spent[0].amount.get() - 1).unwrap();
        sources[1].amount = Amount::new(spent[1].amount.get() + 1).unwrap();
        reject_body("input split", body.clone(), &sources);
        let mut outputs = body.outputs.as_slice().to_vec();
        let [TxOut::Spendable(pay), TxOut::Spendable(change), _] = outputs.as_mut_slice() else {
            panic!("payment, change, burn");
        };
        pay.amount = Amount::new(pay.amount.get() + 1).unwrap();
        change.amount = Amount::new(change.amount.get() - 1).unwrap();
        let mut updated = body.clone();
        updated.outputs = BoundedVec::new(outputs).unwrap();
        reject_body("output split", updated, &spent);

        for (i, name) in ["payee", "change", "burn data"].into_iter().enumerate() {
            let mut outputs = body.outputs.as_slice().to_vec();
            match &mut outputs[i] {
                TxOut::Spendable(coin) => coin.locking_digest[0] ^= 1,
                TxOut::BurnData(burn) => burn.payload = BoundedVec::new(b"ho".to_vec()).unwrap(),
            }
            let mut updated = body.clone();
            updated.outputs = BoundedVec::new(outputs).unwrap();
            reject_body(name, updated, &spent);
        }
    }
}

/// A payment of 3,000 atoms on the other network, with change to a high SHA2 key and to a SHAKE key,
/// and no fee. The first input needs a higher age than the last one.
#[test]
fn a_regtest_request_is_shown_and_signed() {
    let wallet = Wallet {
        network: Network::Regtest,
        genesis_id: [5; 32],
        seed: Seed::from_bytes(&[6; 32]),
    };
    let path = |scheme, branch, index| KeyPath {
        scheme,
        branch,
        index,
    };
    let from = path(SchemeId::Shake128s, Branch::Receive, 0);
    let change = [
        path(SchemeId::Sha2_128s, Branch::Change, 300),
        path(SchemeId::Shake128s, Branch::Change, 1),
    ];
    let output = |atoms, locking_digest| Spendable {
        amount: Amount::new(atoms).unwrap(),
        locking_digest,
    };
    let own = |atoms, path| output(atoms, wallet.key(&path).locking_digest());
    let input = |vout, min_input_age_blocks| TxIn {
        prevout: OutPoint {
            txid: [1; 32],
            vout,
        },
        min_input_age_blocks,
    };
    let source = Source {
        spent: own(6_000, from),
        path: from,
    };
    let outputs = [
        own(4_000, change[0]),
        output(2_000, [0x33; 32]),
        own(5_000, change[1]),
        output(1_000, [0x33; 32]),
    ];
    let claims = [(0, change[0]), (2, change[1])];
    let request = SigningRequest {
        genesis_id: wallet.genesis_id,
        spend: Spend {
            min_spend_height: 1,
            inputs: BoundedVec::new(vec![input(0, 9), input(1, 0)]).unwrap(),
            outputs: BoundedVec::new(outputs.map(TxOut::Spendable).to_vec()).unwrap(),
        },
        sources: BoundedVec::new(vec![source; 2]).unwrap(),
        change: BoundedVec::new(
            claims
                .map(|(vout, path)| ChangeClaim { vout, path })
                .to_vec(),
        )
        .unwrap(),
    };

    let dir = Dir::new("regtest");
    let (file, requested, out) = (dir.file("wallet"), dir.file("request"), dir.file("signed"));
    std::fs::write(&file, wallet.to_text().unwrap().as_bytes()).unwrap();
    std::fs::write(&requested, to_hex(&request.encode())).unwrap();
    // The payee is the text of [0x33; 32] for regtest, from the Python reference.
    let expected = format!(
        "\
Network  regtest, genesis {}
Change   0.00004000 CTN back to this wallet, sha2 change key 300
Pays     0.00002000 CTN to {PAYEE}
Change   0.00005000 CTN back to this wallet, shake change key 1
Pays     0.00001000 CTN to {PAYEE}
Fee      0.00000000 CTN
Spends   0.00012000 CTN from 2 input(s)
Valid    from height 1
Valid    once every input has its required age, at most 9 blocks
Leaves   0.00003000 CTN in total, with 2 payment(s)
",
        "05".repeat(32)
    );
    // With --yes it does not ask.
    let printed = run(&["sign", &file, &requested, "--out", &out, "--yes"], "").unwrap();
    assert_eq!(printed, format!("{expected}Signed.\n"));
    // Signatures have no randomness, so the file must hold exactly these bytes.
    let signed = request.review(&wallet).unwrap().sign().unwrap();
    let written = std::fs::read_to_string(&out).unwrap();
    assert_eq!(written, format!("{}\n", to_hex(&signed.encode())));
}

const PAYEE: &str = "rctn1qqenxvenxvenxvenxvenxvenxvenxvenxvenxvenxvenxvenxvenxg6kf5k";

#[test]
fn a_wallet_of_another_chain_refuses_the_request() {
    let dir = Dir::new("chain");
    let (file, request) = (dir.file("wallet"), dir.file("request"));
    let other = "00".repeat(32);
    run(
        &["restore", &file, "--genesis", &other],
        vectors("seed")[0][2],
    )
    .unwrap();
    std::fs::write(&request, vectors("request")[0][0]).unwrap();
    let out = dir.file("signed");
    let error = run(&["sign", &file, &request, "--out", &out, "--yes"], "").unwrap_err();
    assert!(error.contains("another chain"), "{error}");
    assert!(!std::path::Path::new(&out).exists());
}

#[test]
fn wrong_arguments_and_files_are_refused() {
    let dir = Dir::new("wrong");
    let (file, big, largest) = (dir.file("wallet"), dir.file("big"), dir.file("largest"));
    run(
        &["restore", &file, "--genesis", GENESIS],
        vectors("seed")[0][2],
    )
    .unwrap();
    std::fs::write(&big, "0".repeat((1 << 20) + 1)).unwrap();
    std::fs::write(&largest, "0".repeat(1 << 20)).unwrap();
    let absent = dir.file("absent");
    for (args, input, error) in [
        (&[][..], "", "continuon-wallet"),
        (&["spend"], "", "no command spend"),
        (
            &["new", &absent, "--genesis", GENESIS],
            "",
            "--network is missing",
        ),
        (
            &["new", &absent, "--network", "mainnet", "--genesis", GENESIS],
            "",
            "testnet or regtest",
        ),
        (
            &["new", &absent, "--network", "testnet", "--genesis", "00"],
            "",
            "64 hexadecimal",
        ),
        (
            &["new", &absent, "--network", "testnet", "--genesis"],
            "",
            "needs a value",
        ),
        (
            &["restore", &absent, "--genesis", GENESIS],
            "tctnseed1qqq",
            "typing error",
        ),
        (&["address", &absent], "", "absent"),
        (
            &["address", &file, "--index", "4294967296"],
            "",
            "--index needs a number",
        ),
        (
            &["address", &file, "--index", "4294967295", "--count", "2"],
            "",
            "no such keys",
        ),
        (
            &["address", &file, "--scheme", "ecdsa"],
            "",
            "shake or sha2",
        ),
        (&["address", &file, "--chagne"], "", "no option --chagne"),
        (
            &["address", &file, "--change", "--change"],
            "",
            "no option --change",
        ),
        (&["address", &file, "more"], "", "exactly: the wallet file"),
        (&["address"], "", "exactly: the wallet file"),
        (&["show", &file, &file], "", "not hexadecimal"),
        (&["show", &file, &big], "", "too large"),
        (&["show", &file, &largest], "", "not a request"),
        (&["show", &big, &file], "", "too large"),
    ] {
        let found = run(args, input).unwrap_err();
        assert!(found.contains(error), "{args:?}: {found}");
    }
    assert!(!std::path::Path::new(&absent).exists());
}

#[test]
fn a_changed_wallet_file_is_refused() {
    let seed = vectors("seed")[0][2];
    let good = format!("continuon-wallet 1\nseed {seed}\ngenesis {GENESIS}\n");
    let wallet = Wallet::from_text(&good).ok().unwrap();
    assert_eq!(wallet.genesis_id, hex(GENESIS));
    assert_eq!(*wallet.to_text().unwrap(), good);
    for bad in [
        String::new(),
        good.replace("wallet 1", "wallet 2"),
        good.replace("seed ", ""),
        good.replace("seed1qqqq", "seed1qqqp"),
        good.replace("genesis ", "genesis 0"),
        good.replace("695d", "695"),
        good.replace("695d", "695x"),
        format!("{good}more\n"),
        good.lines().take(2).collect::<Vec<_>>().join("\n"),
    ] {
        assert!(Wallet::from_text(&bad).is_err(), "{bad}");
    }
}
