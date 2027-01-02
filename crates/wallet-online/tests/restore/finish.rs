use super::*;
use core_types::codec::BaseTx;
use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::atomic::AtomicBool;

// Refuse the observation following the prompt, without relying on timing.
struct Unavailable(Arc<TestNode>, Arc<AtomicBool>);

impl Service for Unavailable {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        if method == "getblock" && self.1.load(Ordering::SeqCst) {
            return Err(RpcError::new(-32000, "block unavailable after approval"));
        }
        self.0.call(method, params)
    }
}

struct Prompt(Vec<u8>, Arc<AtomicBool>);
impl Write for Prompt {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.extend_from_slice(bytes);
        if self
            .0
            .ends_with(b"Type FINISH 0.90000000 CTN to continue: ")
        {
            self.1.store(true, Ordering::SeqCst);
        }
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

struct LoseReply(Arc<TestNode>);
impl Service for LoseReply {
    fn call(&self, method: &str, params: Params<'_>) -> Result<Box<RawValue>, RpcError> {
        let accepted = self.0.call(method, params)?;
        if method == "sendtransaction" {
            return Err(RpcError::new(-32000, "reply lost after acceptance"));
        }
        Ok(accepted)
    }
}

fn online(node: SocketAddr, args: &[&str], answer: &str) -> Result<String, String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_continuon-wallet-online"))
        .args(args)
        .arg("--port")
        .arg(node.port().to_string())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(answer.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    if out.status.success() {
        Ok(String::from_utf8(out.stdout).unwrap())
    } else {
        Err(String::from_utf8(out.stderr).unwrap())
    }
}

#[test]
fn test_and_finish_lost_reply() {
    let dir = Dir(std::env::temp_dir().join(format!("ctn-finish-{}", std::process::id())));
    std::fs::create_dir(&dir.0).unwrap();
    let server = Arc::new(new_node(&dir.0.join("chain")));
    let node = serve(server.clone());
    let triggered = Arc::new(AtomicBool::new(false));
    let unavailable = serve(Arc::new(Unavailable(server.clone(), triggered.clone())));
    let lost = serve(Arc::new(LoseReply(server)));
    let sender = dir.file("sender");
    let receiver = dir.file("receiver");
    let wallet = |path: &str| {
        run(
            wallet::cli::run,
            &[
                "new",
                path,
                "--network",
                "regtest",
                "--genesis",
                &to_hex(&GENESIS_ID),
            ],
            "",
        )
        .unwrap();
        run(wallet::cli::run, &["address", path], "")
            .unwrap()
            .trim()
            .to_owned()
    };
    let from = wallet(&sender);
    let to = wallet(&receiver);
    mine(node, from.parse::<Address>().unwrap().locking_digest);
    for _ in 2..=720 {
        mine(node, STRANGER);
    }
    let session = dir.file("plan");
    let start = ["test-start", &sender, &to, "1", "0.1", "0.0002", &session];
    let first = online(node, &start, "yes\n").unwrap();
    assert!(first.contains("0.10000000 CTN"));
    assert!(first.contains("0.90000000 CTN"));
    assert!(online(node, &start, "yes\n").is_err());
    let challenge = dir.file("plan/challenge");
    let receipt = dir.file("plan/receipt");
    let ask = ["test-challenge", &sender, &session];
    assert!(online(node, &ask, "").is_err());
    mine(node, STRANGER);
    online(node, &ask, "").unwrap();
    let finish = ["test-finish", &sender, &session];
    let approval = "FINISH 0.90000000 CTN\n";
    assert!(online(node, &finish, approval).is_err());
    assert!(online(
        node,
        &["test-prove", &sender, &challenge, &receipt],
        "PROVE\n"
    )
    .is_err());
    let prove = ["test-prove", &receiver, &challenge, &receipt];
    assert!(online(node, &prove, "").is_err());
    online(node, &prove, "PROVE\n").unwrap();
    let original = std::fs::read(&challenge).unwrap();
    let mut alternate: Value = serde_json::from_slice(&original).unwrap();
    alternate["nonce"][0] = json!(alternate["nonce"][0].as_u64().unwrap() ^ 1);
    std::fs::write(&challenge, alternate.to_string()).unwrap();
    assert!(online(node, &finish, approval)
        .unwrap_err()
        .contains("mismatch"));
    std::fs::write(&challenge, original).unwrap();
    for rejected in ["", "yes\n", "FINISH 1.00000000 CTN\n"] {
        assert!(online(node, &finish, rejected)
            .unwrap_err()
            .contains("Stopped before signing"));
    }
    let mut output = Prompt(Vec::new(), triggered.clone());
    let mut args = finish.map(String::from).to_vec();
    args.extend(["--port".to_owned(), unavailable.port().to_string()]);
    let failure = wallet_online::run(&args, &mut approval.as_bytes(), &mut output).unwrap_err();
    assert!(triggered.load(Ordering::SeqCst));
    assert!(
        failure.contains("block unavailable after approval"),
        "{failure}"
    );

    // A session stranded between reservation and writing has no safe retry.
    let stranded = dir.file("stranded");
    std::fs::create_dir(&stranded).unwrap();
    std::fs::write(dir.file("stranded/reserved"), b"").unwrap();
    assert!(online(node, &["test-finish", &sender, &stranded], approval)
        .unwrap_err()
        .contains("already reserved"));
    assert!(!dir.0.join("stranded/finish.tx").exists());
    assert!(!dir.0.join("plan/reserved").exists());
    assert!(online(lost, &finish, approval)
        .unwrap_err()
        .contains("Uncertain payment"));
    let file = dir.file("plan/finish.tx");
    let signed = std::fs::read_to_string(&file).unwrap();
    let decode =
        |text: &str| Transaction::decode(&wallet::file::from_hex(text.trim()).unwrap()).unwrap();
    let child = decode(&signed);
    let parent = decode(&std::fs::read_to_string(dir.file("plan/test.tx")).unwrap());
    let BaseTx::Spend(spend) = child.base() else {
        panic!()
    };
    let [input] = spend.inputs.as_slice() else {
        panic!()
    };
    assert_eq!(input.prevout.txid, txid(&tagged_sha3, parent.base()));
    assert_eq!(input.min_input_age_blocks, 1);
    assert!(online(node, &finish, approval)
        .unwrap_err()
        .contains("already reserved"));
    // Without another submission the accepted finish must already be mineable.
    mine(node, STRANGER);
    let retry = online(node, &["submit", &file], "").unwrap();
    assert!(retry.contains("Paid in block"));
    assert_eq!(std::fs::read_to_string(file).unwrap(), signed);
    let balance = online(node, &["balance", &receiver], "").unwrap();
    assert!(balance.contains("1.00000000 CTN in 2 coin(s)"), "{balance}");
}
