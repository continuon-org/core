//! `continuon-mine` starts this program, waits for it, and stops it again.

use mine::allow::{allow, Wish};
use mine::computer::Computer;
use mine::network::Choice;
use mine::permit::{self, Permit};
use mine::run::{run, unix_now, Setup};
use serde_json::{json, Value};
use std::net::{Ipv4Addr, TcpListener};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

const NODE: &str = env!("CARGO_BIN_EXE_continuon-node");
const EASY: &str = include_str!("fixtures/testnet_easy.json");

/// A miner that hashes nothing. It notes how it was started and what it was told.
const MINER: &str = r#"
echo "$@" > told; pwd >> told
echo '{"event":"ready","device":"test"}'
while read -r line; do
  echo "$line" >> told
  case "$line" in
    resume) echo '{"event":"status","state":"mining","hashes":5}' ;;
    pause) echo '{"event":"status","state":"paused","hashes":5}' ;;
    stop) break ;;
  esac
done
echo '{"event":"stopping"}'; echo '{"event":"stopped"}'"#;

struct Place(PathBuf);

impl Drop for Place {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Place {
    fn new(name: &str) -> Self {
        let name = format!("continuon-node-{name}-{}", std::process::id());
        let place = Place(std::env::temp_dir().join(name));
        std::fs::create_dir_all(place.0.join("root/etc")).unwrap();
        std::fs::write(place.0.join("root/etc/machine-id"), "0".repeat(32)).unwrap();
        place
    }

    fn dir(&self) -> PathBuf {
        self.0.join("mine")
    }

    fn computer(&self) -> Computer {
        Computer {
            variables: Default::default(),
            root: self.0.join("root"),
            terminal: true,
        }
    }

    fn allow(&self, network: Choice) -> Result<Permit, mine::Failure> {
        let wish = Wish {
            card_watts: 100,
            max_watts: 100,
            hours_per_day: 1,
            network,
            node: NODE.into(),
            ..Wish::default()
        };
        let (dir, computer) = (self.dir(), self.computer());
        let mut input = "yes\n".as_bytes();
        let now = unix_now();
        allow(&dir, &computer, &wish, now, &mut input, &mut Vec::new())?;
        permit::check(&dir, &computer)
    }

    fn setup(&self, miner: &str) -> Setup {
        let path = self.0.join("miner.sh");
        std::fs::write(&path, miner).unwrap();
        let free = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        Setup {
            dir: self.dir(),
            computer: self.computer(),
            node: NODE.into(),
            node_port: free.local_addr().unwrap().port(),
            miner: vec!["/bin/sh".into(), path.to_str().unwrap().into()],
            pool: None,
            device: None,
            count: None,
        }
    }

    /// Runs it until its status has this state and reason, and then stops it.
    fn run_until(&self, state: &str, reason: Option<&str>) {
        let (setup, stop) = (self.setup(MINER), AtomicBool::new(false));
        std::thread::scope(|threads| {
            let run = threads.spawn(|| run(&setup, std::io::sink(), &stop));
            let until = Instant::now() + Duration::from_secs(60);
            loop {
                let status = std::fs::read_to_string(self.dir().join("status.json"));
                let status: Value =
                    serde_json::from_str(&status.unwrap_or_default()).unwrap_or_default();
                if status["state"] == state && status["reason"] == json!(reason) {
                    break;
                }
                if run.is_finished() || Instant::now() > until {
                    stop.store(true, Ordering::Relaxed);
                    panic!("{status}, {:?}", run.join().unwrap());
                }
                std::thread::sleep(Duration::from_millis(50));
            }
            stop.store(true, Ordering::Relaxed);
            run.join().unwrap().unwrap();
        });
        let log = std::fs::read_to_string(self.dir().join("node.log")).unwrap();
        assert!(log.ends_with("Stopped.\n"), "{log}");
    }
}

#[test]
fn the_one_command_runs_a_node() {
    let place = Place::new("mine-local");
    place.allow(Choice::Local).unwrap();
    // It ends by itself, as after its last block.
    let setup = place.setup(
        r#"
echo '{"event":"ready","device":"test"}'
read -r line
[ "$line" = resume ] || exit 2
echo '{"event":"stopping"}'; echo '{"event":"stopped"}'"#,
    );
    // Twice, so that the second one opens the directory that the first one has left.
    for _ in 0..2 {
        run(&setup, std::io::sink(), &AtomicBool::new(false)).unwrap();
        let log = std::fs::read_to_string(place.dir().join("node.log")).unwrap();
        assert!(log.ends_with("Stopped.\n"), "{log}");
    }
}

/// The network of the file, opened at this time.
fn file(path: &Path, opens: u64) {
    let mut file: Value = serde_json::from_str(EASY).unwrap();
    file["genesis_time"] = json!(opens);
    std::fs::write(path, file.to_string()).unwrap();
    // The program says which ID belongs to it.
    let output = Command::new(NODE)
        .arg("network")
        .arg(path)
        .output()
        .unwrap();
    let error = String::from_utf8(output.stderr).unwrap();
    let id = error.split("genesis ID ").nth(1).unwrap();
    file["genesis_id"] = json!(id.get(..64).unwrap());
    std::fs::write(path, file.to_string()).unwrap();
}

/// A rehearsal: the node runs the owner's network, and mining goes on until it is stopped.
#[test]
fn a_test_network_from_a_file() {
    let place = Place::new("mine-file");
    let path = place.0.join("rehearsal.json");
    std::fs::write(&path, EASY).unwrap();
    let permit = place.allow(Choice::File(path.clone())).unwrap();
    // The copy counts from here on.
    std::fs::remove_file(&path).unwrap();
    let id = "0e2cfc0ba69682577d7f612f37865431390204cb8253e537feb2eccd90887945";
    assert_eq!(permit.network.genesis_id, id);
    assert_eq!(permit.network.name, "testnet-rehearsal-1");
    assert!(permit.address.starts_with("tctn1"));

    place.run_until("mining", None);
    let its = place.dir().join(format!("network-{id}"));
    assert!(its.join("node").is_dir());
    let told = std::fs::read_to_string(its.join("told")).unwrap();
    let told: Vec<_> = told.lines().collect();
    // Without a number of blocks, and in the directory of this network.
    assert!(!told[0].contains("--count"), "{told:?}");
    assert_eq!(told[1..], [its.to_str().unwrap(), "resume", "stop"]);

    // Somebody has put another network's file there.
    file(&its.join("network.json"), 1_796_083_201);
    let setup = place.setup(MINER);
    let code = || {
        let ended = run(&setup, std::io::sink(), &AtomicBool::new(false));
        ended.unwrap_err().code
    };
    // The node does not open the data of the first network.
    assert_eq!(code(), "node_failed");
    // Without them it runs, and then the permission decides.
    std::fs::remove_dir_all(its.join("node")).unwrap();
    assert_eq!(code(), "wrong_network");
    let now = std::fs::read_to_string(its.join("told")).unwrap();
    assert_eq!(now.lines().collect::<Vec<_>>(), told);
}

/// Before that, every block would be too early, and the owner's hours would be used up for nothing.
#[test]
fn it_waits_for_the_opening() {
    let place = Place::new("mine-early");
    let path = place.0.join("rehearsal.json");
    file(&path, unix_now() + 86_400);
    let permit = place.allow(Choice::File(path)).unwrap();
    place.run_until("paused", Some("network_not_open_yet"));
    let told = std::fs::read_to_string(permit.network.place(&place.dir()).join("told")).unwrap();
    assert!(!told.contains("resume"), "{told}");
    let used = mine::usage::Usage::open(&place.dir()).unwrap();
    assert_eq!(used.seconds(unix_now()), 0);
}

#[test]
fn programs_can_read_a_network() {
    let ask = |args: &[&str]| {
        Command::new(NODE)
            .arg("network")
            .args(args)
            .output()
            .unwrap()
    };
    let easy = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/testnet_easy.json"
    );
    let output = ask(&[easy, "--json"]);
    assert!(output.status.success());
    let network: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(network["name"], "testnet-rehearsal-1");
    assert_eq!(network["rules"], 1);
    assert_eq!(network["opens"], 1_796_083_200);
    assert_eq!(
        (&network["hashrate"], &network["safety"]),
        (&json!(1), &json!(1))
    );
    assert_eq!(network["first_nodes"], json!([]));
    assert_eq!(
        network["not_ready_for_the_public"]
            .as_array()
            .unwrap()
            .len(),
        7
    );

    let full = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/testnet_full.json"
    );
    let network: Value = serde_json::from_slice(&ask(&[full, "--json"]).stdout).unwrap();
    let first = json!({ "address": "192.0.2.1:19333", "operator": "ann" });
    assert_eq!(network["first_nodes"][0], first);
    assert_eq!(network["first_nodes_as_of"], "2027-01-13");

    // With a round built in it is that one, and otherwise an error and nothing to read.
    let output = ask(&["--json"]);
    if output.status.success() {
        let network: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(network["not_ready_for_the_public"], json!([]));
    } else {
        assert!(output.stdout.is_empty());
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(error.contains("not open yet"), "{error}");
    }
}
