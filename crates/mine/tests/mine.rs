//! The whole command on a node of the local test network. The computers are made up, so that the
//! tests mean the same on every machine, CI included. Only practice runs of a few blocks hash.

use devnet::genesis::{GENESIS_ID, REGTEST};
use mine::allow::{allow, Wish};
use mine::computer::{Computer, Host};
use mine::network::{Choice, Kind};
use mine::permit::{self, Permit};
use mine::run::{run, unix_now, Setup};
use mine::usage::{Usage, STEP};
use mine::{files, status, Failure};
use node::archive::DEFAULT_SEGMENT_BYTES;
use node::fs::DirFs;
use node::redb_index::RedbIndex;
use node::spending::Spending;
use node_rpc::client::call;
use node_rpc::server::Server;
use node_rpc::service::Node;
use serde_json::{json, Value};
use std::io::Write;
use std::net::{Ipv4Addr, SocketAddr};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// More than any step here takes. Only a failure waits this long.
const PATIENCE: Duration = Duration::from_secs(60);

/// A directory for one test, with a made-up computer in it.
struct Place(PathBuf);

impl Drop for Place {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Place {
    fn new() -> Self {
        static COUNT: AtomicU32 = AtomicU32::new(0);
        let number = COUNT.fetch_add(1, Ordering::Relaxed);
        let name = format!("continuon-mine-{}-{number}", std::process::id());
        let place = Place(std::env::temp_dir().join(name));
        place.put("root/etc/machine-id", "0123456789abcdef0123456789abcdef\n");
        place
    }

    fn put(&self, file: &str, text: &str) {
        let path = self.0.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    fn dir(&self) -> PathBuf {
        self.0.join("mine")
    }

    /// With a person at a terminal, and no variables.
    fn computer(&self) -> Computer {
        Computer {
            variables: Default::default(),
            root: self.0.join("root"),
            terminal: true,
        }
    }

    fn allow(
        &self,
        computer: &Computer,
        wish: &Wish,
        typed: &str,
    ) -> (Result<(), Failure>, String) {
        let mut output = Vec::new();
        let now = unix_now();
        let mut input = typed.as_bytes();
        let done = allow(&self.dir(), computer, wish, now, &mut input, &mut output);
        (done, String::from_utf8(output).unwrap())
    }

    fn allowed(&self) -> Permit {
        self.allow(&self.computer(), &wish(), "yes\n").0.unwrap();
        permit::check(&self.dir(), &self.computer()).unwrap()
    }

    /// A miner that notes that it was started, and then what it was told.
    fn script(&self, body: &str) -> Vec<String> {
        let (path, told) = (self.0.join("miner.sh"), self.0.join("told"));
        let text = format!("told={}\necho \"$@\" > $told\n{body}\n", told.display());
        std::fs::write(&path, text).unwrap();
        vec!["/bin/sh".into(), path.to_str().unwrap().into()]
    }

    fn told(&self) -> Option<String> {
        std::fs::read_to_string(self.0.join("told")).ok()
    }

    fn setup(&self, node_port: u16, miner: Vec<String>) -> Setup {
        Setup {
            dir: self.dir(),
            computer: self.computer(),
            node: self.0.join("no-such-node"),
            node_port,
            miner,
            device: None,
            count: Some(3),
        }
    }
}

fn wish() -> Wish {
    Wish {
        card_watts: 400,
        max_watts: 150,
        hours_per_day: 8,
        price: Some(0.25),
        ..Wish::default()
    }
}

/// A miner that obeys, as the real one does.
const OBEDIENT: &str = r#"
echo '{"event":"ready","device":"test"}'
while read -r line; do
  echo "$line" >> $told
  case "$line" in
    resume) echo '{"event":"status","state":"mining","hashes":5}' ;;
    pause) echo '{"event":"status","state":"paused","hashes":5}' ;;
    stop) echo '{"event":"stopping"}'; echo '{"event":"stopped","hashes":5}'; exit 0 ;;
  esac
done
echo end >> $told"#;

fn practice() -> Vec<String> {
    let this = env!("CARGO_BIN_EXE_continuon-mine");
    vec![this.into(), "practice-miner".into()]
}

/// A node inside the test, on a port that the system chooses.
fn node(place: &Place) -> SocketAddr {
    node_on(place, 0)
}

fn node_on(place: &Place, port: u16) -> SocketAddr {
    static COUNT: AtomicU32 = AtomicU32::new(0);
    let number = COUNT.fetch_add(1, Ordering::Relaxed);
    let dir = place.0.join(format!("chain-{number}"));
    let fs = DirFs::open(&dir).unwrap();
    let index = RedbIndex::open(dir.join("index.redb"), 1 << 20).unwrap();
    let store = REGTEST.open(fs, DEFAULT_SEGMENT_BYTES, index, Spending::REAL);
    let node = Node::new("regtest", GENESIS_ID, store.unwrap(), unix_now);
    let server = Server::bind((Ipv4Addr::LOCALHOST, port).into()).unwrap();
    let address = server.address().unwrap();
    std::thread::spawn(move || server.serve(Arc::new(node)));
    address
}

fn height(node: SocketAddr) -> u64 {
    let info: Value = call(node, "getchaininfo", json!({})).unwrap();
    info["height"].as_u64().unwrap()
}

/// Collects what `start` prints.
#[derive(Clone, Default)]
struct Printed(Arc<Mutex<Vec<u8>>>);

impl Write for Printed {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

impl Printed {
    fn events(&self) -> Vec<Value> {
        let text = String::from_utf8(self.0.lock().unwrap().clone()).unwrap();
        let events = text.lines().map(|line| serde_json::from_str(line).unwrap());
        events.collect()
    }
}

fn wait(what: &str, mut done: impl FnMut() -> bool) {
    let until = Instant::now() + PATIENCE;
    while !done() {
        assert!(Instant::now() < until, "{what} did not happen");
        std::thread::sleep(Duration::from_millis(20));
    }
}

fn state(place: &Place) -> (String, String) {
    let text = files::read(&place.dir().join(files::STATUS)).unwrap();
    let status: Value = serde_json::from_str(&text.unwrap_or_default()).unwrap_or_default();
    let text = |name: &str| status[name].as_str().unwrap_or_default().to_owned();
    (text("state"), text("reason"))
}

#[test]
fn the_owner_allows_and_one_command_mines() {
    let place = Place::new();
    let node = node(&place);
    let (done, page) = place.allow(&place.computer(), &wish(), "yes\n");
    done.unwrap();
    // 150 of 400 W is 37.5%, rounded down. 150 W for 8 hours is 1.2 kWh, which costs 0.30.
    for part in [
        "37%",
        "NO VALUE",
        "1.20 kWh",
        "0.30 a day",
        "8 hours",
        "rctn1",
    ] {
        assert!(page.contains(part), "{part} is not in: {page}");
    }

    let printed = Printed::default();
    let setup = place.setup(node.port(), practice());
    run(&setup, printed.clone(), &AtomicBool::new(false)).unwrap();
    assert_eq!(height(node), 3);
    let events = printed.events();
    let named = |name: &str| events.iter().filter(|e| e["event"] == name).count();
    assert_eq!((named("started"), named("block")), (1, 3));
    assert_eq!(state(&place), ("stopped".into(), "count_reached".into()));

    // The coins belong to the wallet that the owner has.
    let permit = permit::check(&place.dir(), &place.computer()).unwrap();
    let wallet = place.dir().join(files::WALLET);
    let wallet = wallet::cli::read_wallet(wallet.to_str().unwrap()).unwrap();
    let digest = permit.address.parse::<wallet::text::Address>().unwrap();
    let block: Value = call(node, "getblock", json!({ "height": 3 })).unwrap();
    let digest = wallet::file::to_hex(&digest.locking_digest);
    assert!(block["block"].as_str().unwrap().contains(&digest));
    assert_eq!(wallet.genesis_id, GENESIS_ID);
    // Nobody else on the computer can read its seed.
    let mode = |path: PathBuf| std::fs::metadata(path).unwrap().permissions().mode() & 0o777;
    assert_eq!(mode(place.dir()), 0o700);
    assert_eq!(mode(place.dir().join(files::WALLET)), 0o600);
}

/// The rule that matters most: without the owner's permission, no miner is even started.
#[test]
fn nothing_is_hashed_without_the_owners_permission() {
    let place = Place::new();
    let node = node(&place);
    let refused = |computer: Computer, code: &str| {
        let setup = Setup {
            computer,
            ..place.setup(node.port(), place.script(OBEDIENT))
        };
        let printed = Printed::default();
        let failure = run(&setup, printed.clone(), &AtomicBool::new(true)).unwrap_err();
        assert_eq!(failure.code, code, "{failure}");
        assert_eq!(place.told(), None, "{code}: the miner was started");
        assert!(printed.events().is_empty());
    };
    let with = |name: &str| {
        let mut computer = place.computer();
        computer.variables.insert(name.into(), "1".into());
        computer
    };

    refused(place.computer(), "permission_missing");
    let good = place.allowed();
    let file = |permit: &Permit| place.put("mine/permission.json", &json!(permit).to_string());

    for name in ["CI", "GITHUB_ACTIONS", "CODESPACES", "CLAUDE_CODE_REMOTE"] {
        refused(with(name), "mining_forbidden_here");
    }
    // On a cloud that the owner has not confirmed.
    place.put("root/sys/class/dmi/id/sys_vendor", "Amazon EC2\n");
    refused(place.computer(), "permission_unusable");
    place.put("root/sys/class/dmi/id/sys_vendor", "Some Maker\n");
    // Another computer.
    place.put("root/etc/machine-id", "f123456789abcdef0123456789abcdef\n");
    refused(place.computer(), "permission_unusable");
    place.put("root/etc/machine-id", "0123456789abcdef0123456789abcdef\n");

    let changed: [fn(&mut Permit); 14] = [
        |p| p.version += 1,
        |p| p.version -= 1,
        // Its address belongs to the local test network.
        |p| p.network.kind = Kind::Public,
        |p| p.network.name = "testnet-1".into(),
        |p| p.network.genesis_id = "ab".repeat(32),
        |p| p.network.genesis_id = "../..".into(),
        |p| p.address.push('q'),
        |p| p.max_watts = p.card_watts + 1,
        |p| p.max_watts = 3,
        |p| p.card_watts = 0,
        |p| p.hours_per_day = 0,
        |p| p.pool = Some(0),
        |p| p.hours_per_day = 25,
        |p| p.price = Some(-1.0),
    ];
    for change in changed {
        let mut permit = good.clone();
        change(&mut permit);
        file(&permit);
        refused(place.computer(), "permission_unusable");
    }
    place.put("mine/permission.json", "{}");
    refused(place.computer(), "permission_unusable");
    file(&good);
    // Without the record of the hours, nobody knows what is left.
    let usage = place.dir().join(files::USAGE);
    std::fs::remove_file(&usage).unwrap();
    refused(place.computer(), "permission_unusable");
    place.put("mine/usage.json", "{}");

    // The same setup does start the miner when all is well, so the checks above mean something.
    let setup = place.setup(node.port(), place.script(OBEDIENT));
    let stop = AtomicBool::new(false);
    std::thread::scope(|threads| {
        let run = threads.spawn(|| run(&setup, Printed::default(), &stop));
        wait("the miner's start", || {
            place.told().is_some_and(|told| told.contains("resume"))
        });
        stop.store(true, Ordering::Relaxed);
        run.join().unwrap().unwrap();
    });
    let told = place.told().unwrap();
    let expected = format!(
        "mine --to {} --permission {} --solo --node {} --load 37 --count 3 --json --control\nresume\nstop\n",
        good.address,
        place.dir().display(),
        node.port()
    );
    assert_eq!(told, expected);
}

#[test]
fn only_a_person_can_allow() {
    let place = Place::new();
    let refused = |computer: &Computer, wish: &Wish, typed: &str, code: &str| {
        let (done, _) = place.allow(computer, wish, typed);
        assert_eq!(done.unwrap_err().code, code);
        assert!(!place.dir().join(files::PERMIT).exists());
        assert!(!place.dir().join(files::WALLET).exists());
    };
    let mut agent = place.computer();
    agent.variables.insert("CLAUDECODE".into(), "1".into());
    refused(&agent, &wish(), "yes\n", "owner_needed");
    let mut pipe = place.computer();
    pipe.terminal = false;
    refused(&pipe, &wish(), "yes\n", "owner_needed");
    let mut ci = place.computer();
    ci.variables.insert("CI".into(), "true".into());
    refused(&ci, &wish(), "yes\n", "mining_forbidden_here");
    for typed in ["", "\n", "no\n", "y\n", "yess\n"] {
        refused(&place.computer(), &wish(), typed, "owner_needed");
    }
    let address = Some("rctn1wrong".into());
    refused(
        &place.computer(),
        &Wish { address, ..wish() },
        "yes\n",
        "usage",
    );
    let hours_per_day = 25;
    let long = Wish {
        hours_per_day,
        ..wish()
    };
    refused(&place.computer(), &long, "yes\n", "usage");

    // On a cloud there are two questions, and the answer is for that cloud only.
    place.put(
        "root/sys/class/dmi/id/product_name",
        "Google Compute Engine\n",
    );
    refused(&place.computer(), &wish(), "yes\nyes\n", "owner_needed");
    refused(&place.computer(), &wish(), "allowed\n", "owner_needed");
    let (done, page) = place.allow(&place.computer(), &wish(), "allowed\nyes\n");
    done.unwrap();
    assert!(page.contains("rented from Google Cloud"));
    permit::check(&place.dir(), &place.computer()).unwrap();
    place.put("root/sys/class/dmi/id/product_name", "OpenStack Nova\n");
    let failure = permit::check(&place.dir(), &place.computer()).unwrap_err();
    assert_eq!(failure.code, "permission_unusable");
}

#[test]
fn the_owner_can_choose_an_address_and_keeps_the_wallet() {
    let place = Place::new();
    let first = place.allowed().address;
    // Again: same wallet, and hours that were used stay used.
    let used = |place: &Place| Usage::open(&place.dir()).unwrap().seconds(unix_now());
    Usage::open(&place.dir()).unwrap().take(unix_now()).unwrap();
    assert_eq!(place.allowed().address, first);
    assert_eq!(used(&place), STEP);

    let other = Place::new();
    let address = Some(first.clone());
    let wish = Wish { address, ..wish() };
    other.allow(&other.computer(), &wish, "yes\n").0.unwrap();
    let permit = permit::check(&other.dir(), &other.computer()).unwrap();
    assert_eq!(permit.address, first);
    assert!(!other.dir().join(files::WALLET).exists());
}

/// What the owner agrees to on another network. The tests of `continuon-node` run it.
#[test]
fn each_network_needs_its_own_yes() {
    let place = Place::new();
    let local = place.allowed();
    let id = "ab".repeat(32);
    let asked = place.0.join("asked");
    let node = place.0.join("node.sh");
    let says = |text: &str, code: u8| {
        let asked = asked.display();
        let text = format!(
            "#!/bin/sh\necho \"$@\" > {asked}\necho '{text}'\necho 'Not open.' >&2\nexit {code}\n"
        );
        // A new file each time: one that is still open for writing cannot be started.
        let _ = std::fs::remove_file(&node);
        std::fs::write(&node, text).unwrap();
        std::fs::set_permissions(&node, std::fs::Permissions::from_mode(0o700)).unwrap();
    };
    let wish = |network: Choice| Wish {
        network,
        node: node.clone(),
        ..wish()
    };
    let good = json!({ "name": "testnet-1", "genesis_id": id, "opens": 5_000, "hashrate": 1 });

    // While no public network is open, the old permission stays.
    says("", 1);
    let (done, page) = place.allow(&place.computer(), &wish(Choice::Public), "yes\n");
    let failure = done.unwrap_err();
    assert_eq!(failure.code, "network");
    assert!(
        failure.message.contains("Not open. For the local"),
        "{failure}"
    );
    assert_eq!(page, "");
    // Names that would leave the directory or confuse the owner.
    for (field, value) in [("genesis_id", "../../x"), ("name", "testnet-1\u{1b}[2J")] {
        let mut bad = good.clone();
        bad[field] = json!(value);
        says(&bad.to_string(), 0);
        let (done, _) = place.allow(&place.computer(), &wish(Choice::Public), "yes\n");
        assert_eq!(done.unwrap_err().code, "network", "{field}");
    }
    assert_eq!(
        permit::check(&place.dir(), &place.computer()).unwrap(),
        local
    );

    says(&good.to_string(), 0);
    let (done, page) = place.allow(&place.computer(), &wish(Choice::Public), "yes\n");
    done.unwrap();
    assert!(
        page.contains("the public test network testnet-1."),
        "{page}"
    );
    assert!(page.contains(&id), "{page}");
    assert_eq!(std::fs::read_to_string(&asked).unwrap(), "network --json\n");
    let permit = permit::check(&place.dir(), &place.computer()).unwrap();
    assert!(permit.address.starts_with("tctn1"), "{}", permit.address);
    // The wallet of the local network is untouched.
    let its = place.dir().join(format!("network-{id}"));
    assert!(its.join(files::WALLET).exists());
    assert_eq!(place.allowed().address, local.address);
    // Nodes take a block 900 seconds ahead, and it must be later than the first one.
    for (now, open) in [(0, false), (4_100, false), (4_101, true), (u64::MAX, true)] {
        assert_eq!(permit.network.takes_blocks(now), open, "{now}");
    }
    assert!(local.network.takes_blocks(0));

    // A node of the local network is not the one that the owner has allowed.
    let local = self::node(&place);
    place
        .allow(&place.computer(), &wish(Choice::Public), "yes\n")
        .0
        .unwrap();
    let setup = Setup {
        node: node.clone(),
        ..place.setup(local.port(), place.script(OBEDIENT))
    };
    let failure = run(&setup, Printed::default(), &AtomicBool::new(false)).unwrap_err();
    assert_eq!(failure.code, "wrong_network");
    assert_eq!(place.told(), None);
    let status = || status::status(&place.dir(), &place.computer(), &node).unwrap();
    assert_eq!(status()["next"], "continuon-mine start");

    // With the programs of the next round, only the owner can go on.
    let mut next = good.clone();
    (next["name"], next["genesis_id"]) = (json!("testnet-2"), json!("cd".repeat(32)));
    says(&next.to_string(), 0);
    let failure = run(&setup, Printed::default(), &AtomicBool::new(false)).unwrap_err();
    assert!(failure.needs_owner(), "{failure}");
    assert!(failure.message.contains("testnet-1") && failure.message.contains("testnet-2"));
    assert_eq!(place.told(), None);
    let status = status();
    assert_eq!(status["allowed"], false);
    assert_eq!(status["next"], failure.message);
}

/// A block takes milliseconds there, so a run without an end would only fill the disk.
#[test]
fn the_local_network_gets_few_blocks() {
    let place = Place::new();
    place.allowed();
    let node = node(&place);
    for count in [Some(0), Some(1_001)] {
        let setup = Setup {
            count,
            ..place.setup(node.port(), place.script(OBEDIENT))
        };
        let failure = run(&setup, Printed::default(), &AtomicBool::new(false)).unwrap_err();
        assert_eq!(failure.code, "usage");
    }
    assert_eq!(place.told(), None);
    let setup = Setup {
        count: None,
        ..place.setup(node.port(), practice())
    };
    run(&setup, Printed::default(), &AtomicBool::new(false)).unwrap();
    assert_eq!(height(node), 10);
}

/// Starts an obedient miner, does something, and gives how the run ended.
fn during(
    place: &Place,
    miner: &str,
    act: impl FnOnce(&AtomicBool),
) -> (Result<(), Failure>, Duration) {
    let node = node(place);
    let setup = place.setup(node.port(), place.script(miner));
    let stop = AtomicBool::new(false);
    std::thread::scope(|threads| {
        let run = threads.spawn(|| run(&setup, Printed::default(), &stop));
        act(&stop);
        let start = Instant::now();
        let done = run.join().unwrap();
        (done, start.elapsed())
    })
}

fn told_last(place: &Place, line: &str) -> bool {
    let told = place.told().unwrap_or_default();
    told.lines().last() == Some(line)
}

#[test]
fn pause_resume_and_stop() {
    let place = Place::new();
    place.allowed();
    let (dir, computer) = (place.dir(), place.computer());
    assert_eq!(status::ask(&dir, "stop").unwrap()["running"], false);
    assert_eq!(status::ask(&dir, "pause").unwrap_err().code, "not_running");
    // An older request is not for this run.
    place.put("mine/request", "stop");
    let (done, _) = during(&place, OBEDIENT, |_| {
        wait("mining", || state(&place).0 == "mining");
        let now = status::status(&dir, &computer, &place.0.join("no-such-node")).unwrap();
        assert_eq!(
            (&now["running"], &now["allowed"]),
            (&json!(true), &json!(true))
        );
        let second = place.setup(1, vec!["/no/miner".into()]);
        let second = run(&second, Printed::default(), &AtomicBool::new(false));
        assert_eq!(second.unwrap_err().code, "already_running");

        status::ask(&dir, "pause").unwrap();
        assert!(told_last(&place, "pause"));
        assert_eq!(state(&place), ("paused".into(), "asked_to_pause".into()));
        status::ask(&dir, "resume").unwrap();
        assert!(told_last(&place, "resume"));
        assert_eq!(status::ask(&dir, "stop").unwrap()["running"], false);
    });
    done.unwrap();
    assert!(told_last(&place, "stop"));
    assert_eq!(state(&place), ("stopped".into(), "asked_to_stop".into()));
}

#[test]
fn the_permission_can_go_while_it_mines() {
    let place = Place::new();
    place.allowed();
    let (done, _) = during(&place, OBEDIENT, |_| {
        wait("mining", || state(&place).0 == "mining");
        assert_eq!(status::revoke(&place.dir()).unwrap()["running"], false);
    });
    // It notices the request to stop or the missing file, whichever it reads first.
    assert!(done.is_ok() || done.unwrap_err().code == "permission_missing");

    let place = Place::new();
    let mut permit = place.allowed();
    let (done, took) = during(&place, OBEDIENT, |_| {
        wait("mining", || state(&place).0 == "mining");
        permit.max_watts -= 1;
        place.put("mine/permission.json", &json!(permit).to_string());
    });
    assert_eq!(done.unwrap_err().code, "permission_changed");
    assert!(took < Duration::from_secs(10), "{took:?}");
}

#[test]
fn the_hours_run_out() {
    let place = Place::new();
    place.allowed();
    // All but one step of the 8 hours, in the hour before this one.
    let hour = unix_now() / 3_600;
    let used = json!({ (hour - 1).to_string(): 8 * 3_600 - STEP });
    place.put("mine/usage.json", &used.to_string());
    let (done, _) = during(&place, OBEDIENT, |stop| {
        wait("mining", || state(&place).0 == "mining");
        let start = Instant::now();
        wait("the pause", || told_last(&place, "pause"));
        // The step that was left, and not more.
        assert!(start.elapsed() < Duration::from_secs(STEP + 1));
        wait("the reason", || state(&place).1 == "hours_used_up");
        stop.store(true, Ordering::Relaxed);
    });
    done.unwrap();
    let used = Usage::open(&place.dir()).unwrap().seconds(unix_now());
    assert_eq!(used, 8 * 3_600);

    // And it does not begin again.
    let (done, _) = during(&place, OBEDIENT, |stop| {
        wait("the reason", || state(&place).1 == "hours_used_up");
        stop.store(true, Ordering::Relaxed);
    });
    done.unwrap();
    assert!(!place.told().unwrap().contains("resume"));
}

#[test]
fn the_window_of_a_day() {
    let place = Place::new();
    place.allowed();
    let now = 1_000 * 3_600;
    let hours = json!({ "975": 1, "976": 20, "1000": 300, "1001": 4_000 });
    place.put("mine/usage.json", &hours.to_string());
    let usage = Usage::open(&place.dir()).unwrap();
    // The hour 976 has begun 24 hours ago. The one in the future counts too.
    assert_eq!(usage.seconds(now), 4_320);
    // Two hours are 7,200 seconds.
    place.put("mine/usage.json", r#"{"1000":7190}"#);
    let mut usage = Usage::open(&place.dir()).unwrap();
    assert!(usage.fits(now, 2));
    usage.take(now).unwrap();
    assert!(!usage.fits(now, 2));
    assert!(usage.fits(now, 24));
    assert!(!Usage::open(&place.dir()).unwrap().fits(now, 2));
}

#[test]
fn a_miner_that_does_not_obey_is_ended() {
    for (miner, message) in [
        ("exit 3", "ended by itself"),
        ("echo nonsense; sleep 60", "no event"),
        (
            r#"echo '{"event":"error","code":"broken_card","message":"no card"}'; sleep 60"#,
            "no card (broken_card)",
        ),
        // It goes on as if nothing had been said.
        (
            r#"while sleep 1; do echo '{"event":"status","state":"mining"}'; done"#,
            "did not pause",
        ),
    ] {
        let place = Place::new();
        place.allowed();
        let (done, _) = during(&place, &format!("echo $$ > $told.pid\n{miner}"), |_| {
            if message == "did not pause" {
                wait("mining", || state(&place).0 == "mining");
                files::write(&place.dir().join(files::REQUEST), "pause").unwrap();
            }
        });
        let failure = done.unwrap_err();
        assert_eq!(failure.code, "miner_failed");
        assert!(failure.message.contains(message), "{failure}");
        assert!(!is_alive(&place), "the miner still runs");
    }
}

/// The process that the script `miner` has written down.
fn is_alive(place: &Place) -> bool {
    let pid = std::fs::read_to_string(place.0.join("told.pid")).unwrap();
    Path::new("/proc").join(pid.trim()).exists()
}

/// A node can take a while to stop. The miner must not go on in that time.
#[test]
fn the_miner_ends_before_the_node() {
    let place = Place::new();
    let mut permit = place.allowed();
    let program = place.0.join("slow-node");
    let started = place.0.join("node-started");
    let script = format!(
        "#!/bin/sh\ntrap 'sleep 5; exit 0' TERM\ntouch {}\nwhile :; do sleep 0.1; done\n",
        started.display()
    );
    std::fs::write(&program, script).unwrap();
    std::fs::set_permissions(&program, PermissionsExt::from_mode(0o700)).unwrap();
    let free = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let port = free.local_addr().unwrap().port();
    drop(free);
    let miner = place.script(&format!("echo $$ > $told.pid\n{OBEDIENT}"));
    let setup = Setup {
        node: program,
        ..place.setup(port, miner)
    };
    std::thread::scope(|threads| {
        let run = threads.spawn(|| run(&setup, Printed::default(), &AtomicBool::new(false)));
        wait("the node's start", || started.exists());
        // The test answers in place of the script.
        node_on(&place, port);
        wait("mining", || state(&place).0 == "mining");
        permit.max_watts -= 1;
        place.put("mine/permission.json", &json!(permit).to_string());
        wait("the miner's end", || !is_alive(&place));
        assert!(
            !run.is_finished(),
            "the miner went on until the node had stopped"
        );
        assert_eq!(run.join().unwrap().unwrap_err().code, "permission_changed");
    });
}

/// It answers as it should once, and then says that it mines.
#[test]
fn a_miner_that_breaks_its_word_is_ended() {
    std::thread::scope(|threads| {
        for answer in [
            r#"{"event":"status","state":"paused"}"#,
            r#"{"event":"stopping"}"#,
        ] {
            for request in ["pause", "stop"] {
                threads.spawn(move || {
                    let place = Place::new();
                    place.allowed();
                    let miner = format!(
                        r#"echo $$ > $told.pid
read -r line
echo '{{"event":"status","state":"mining"}}'
read -r line
echo '{answer}'
while sleep 0.5; do echo '{{"event":"status","state":"mining"}}'; done"#
                    );
                    let (done, took) = during(&place, &miner, |_| {
                        wait("mining", || state(&place).0 == "mining");
                        files::write(&place.dir().join(files::REQUEST), request).unwrap();
                    });
                    assert_eq!(done.unwrap_err().code, "miner_failed");
                    assert!(
                        took < Duration::from_secs(25),
                        "{answer} {request}: {took:?}"
                    );
                    assert!(!is_alive(&place));
                });
            }
        }
    });
}

/// It says that it rests, but only in between.
#[test]
fn a_miner_that_mines_now_and_then_in_a_pause_is_ended() {
    std::thread::scope(|threads| {
        for rest in ["paused", "waiting"] {
            threads.spawn(move || {
                let place = Place::new();
                place.allowed();
                let miner = format!(
                    r#"echo $$ > $told.pid
while sleep 0.5; do
  echo '{{"event":"status","state":"mining"}}'
  sleep 0.5
  echo '{{"event":"status","state":"{rest}"}}'
done"#
                );
                let (done, took) = during(&place, &miner, |_| {
                    wait("mining", || state(&place).0 == "mining");
                    files::write(&place.dir().join(files::REQUEST), "pause").unwrap();
                });
                let failure = done.unwrap_err();
                assert!(failure.message.contains("mined in a pause"), "{failure}");
                assert!(took < Duration::from_secs(20), "{rest}: {took:?}");
                assert!(!is_alive(&place));
            });
        }
    });
}

/// A share that the pool refuses and a block that came too late bring nothing. And the miner always
/// works in the same directory, where it remembers the log of a pool.
#[test]
fn only_what_counts_is_counted() {
    let place = Place::new();
    place.allowed();
    let miner = r#"pwd > $told.pwd
read -r line
echo '{"event":"share","accepted":true,"reason":null}'
echo '{"event":"share","accepted":false,"reason":"old"}'
echo '{"event":"share","accepted":true,"reason":null}'
echo '{"event":"block","height":1,"status":"active"}'
echo '{"event":"block","height":1,"status":"side_branch"}'
echo '{"event":"stopping"}'
echo '{"event":"stopped","hashes":5}'"#;
    let (done, _) = during(&place, miner, |_| {});
    done.unwrap();
    let text = files::read(&place.dir().join(files::STATUS)).unwrap();
    let status: Value = serde_json::from_str(&text.unwrap()).unwrap();
    assert_eq!(
        (&status["shares"], &status["blocks"]),
        (&json!(2), &json!(1))
    );
    assert_eq!(status["hashes"], 5);
    let worked_in = std::fs::read_to_string(place.0.join("told.pwd")).unwrap();
    let dir = std::fs::canonicalize(place.dir()).unwrap();
    assert_eq!(Path::new(worked_in.trim()), dir);
}

/// A pool decides who gets the coins, so the owner has to know of it.
#[test]
fn the_owner_chooses_the_pool() {
    let place = Place::new();
    let (_, page) = place.allow(&place.computer(), &wish(), "yes\n");
    assert!(page.contains("It mines alone."), "{page}");
    assert!(!page.contains("on port"), "{page}");

    let pool = Some(19_333);
    let (done, page) = place.allow(&place.computer(), &Wish { pool, ..wish() }, "yes\n");
    done.unwrap();
    for part in [
        "the pool on port 19333",
        "you can get nothing for your work",
    ] {
        assert!(page.contains(part), "{part} is not in: {page}");
    }
    let node = node(&place);
    let setup = place.setup(node.port(), place.script(OBEDIENT));
    let (printed, stop) = (Printed::default(), AtomicBool::new(false));
    std::thread::scope(|threads| {
        let run = threads.spawn(|| run(&setup, printed.clone(), &stop));
        wait("mining", || state(&place).0 == "mining");
        stop.store(true, Ordering::Relaxed);
        run.join().unwrap().unwrap();
    });
    let told = place.told().unwrap();
    assert!(told.contains(" --pool 19333 "), "{told}");
    assert!(!told.contains("--solo"), "{told}");
    // Each place where somebody looks for the address names the pool.
    let status = status::status(&place.dir(), &place.computer(), &setup.node).unwrap();
    for shown in [&printed.events()[0], &status, &status["last_status"]] {
        assert_eq!(shown["pool_port"], 19_333, "{shown}");
    }

    let pool = Some(0);
    let (done, _) = place.allow(&place.computer(), &Wish { pool, ..wish() }, "yes\n");
    assert_eq!(done.unwrap_err().code, "usage");
}

/// The next start would give it the same again.
#[test]
fn a_pool_with_a_fault_needs_a_new_yes() {
    let place = Place::new();
    let node = node(&place);
    let allow = |pool| {
        let (done, _) = place.allow(&place.computer(), &Wish { pool, ..wish() }, "yes\n");
        done.unwrap();
    };
    let start = |code: &str| {
        let _ = std::fs::remove_file(place.0.join("told"));
        let miner = json!({ "event": "error", "code": code, "message": "it pays another" });
        let setup = place.setup(node.port(), place.script(&format!("echo '{miner}'")));
        let failure = run(&setup, Printed::default(), &AtomicBool::new(false)).unwrap_err();
        assert!(failure.message.contains("it pays another"), "{failure}");
        (failure.code, place.told().is_some())
    };
    allow(Some(19_333));
    // A pool that is away for long, for example, has not kept anything.
    assert_eq!(start("pool"), ("miner_failed", true));
    assert_eq!(start("pool_log"), ("pool_log", true));
    // No miner is started.
    assert_eq!(start("pool_log"), ("owner_needed", false));
    let status = status::status(&place.dir(), &place.computer(), &place.0).unwrap();
    assert_eq!(status["problem"], "owner_needed");
    assert!(status["next"].as_str().unwrap().contains("it pays another"));
    // The owner can go on in the same pool, or without one.
    for pool in [Some(19_333), None] {
        allow(pool);
        assert_eq!(start("pool_log"), ("pool_log", true));
    }
}

/// After `stopping` a miner may still check a pool's log for longer than it has to pause.
#[test]
fn an_honest_miner_is_left_alone() {
    const MINING: &str = r#"echo '{"event":"status","state":"mining"}'"#;
    const STOPPING: &str = r#"echo '{"event":"stopping"}'"#;
    // The name, what it does after the first command, and what is asked once it stops.
    let cases = [
        (
            "one more status after the count",
            format!("{STOPPING}\n{MINING}"),
            None,
        ),
        ("a pause while it stops", STOPPING.to_owned(), Some("pause")),
        ("a stop while it stops", STOPPING.to_owned(), Some("stop")),
        (
            "one more status after a stop",
            format!("{MINING}\nread -r line\n{STOPPING}\n{MINING}"),
            Some("stop"),
        ),
    ];
    std::thread::scope(|threads| {
        for (name, body, request) in cases {
            threads.spawn(move || {
                let place = Place::new();
                place.allowed();
                let miner = format!("read -r line\n{body}\nsleep 12");
                let (done, took) = during(&place, &miner, |_| {
                    let now = if body.starts_with(MINING) {
                        "mining"
                    } else {
                        "stopping"
                    };
                    wait(name, || state(&place).0 == now);
                    if let Some(request) = request {
                        files::write(&place.dir().join(files::REQUEST), request).unwrap();
                    }
                });
                assert_eq!(done, Ok(()), "{name}");
                assert!(took > Duration::from_secs(10), "{name}: {took:?}");
            });
        }
        // Without hours it waits for a job, and hashes nothing.
        threads.spawn(|| {
            let place = Place::new();
            place.allowed();
            let used = json!({ (unix_now() / 3_600).to_string(): 8 * 3_600 });
            place.put("mine/usage.json", &used.to_string());
            let waits = r#"while sleep 1; do echo '{"event":"status","state":"waiting"}'; done"#;
            let (done, _) = during(&place, waits, |_| {
                std::thread::sleep(Duration::from_secs(14));
                assert_eq!(state(&place), ("paused".into(), "hours_used_up".into()));
                files::write(&place.dir().join(files::REQUEST), "stop").unwrap();
            });
            // It does not listen, so the end is not in order. That is not the point here.
            assert!(done.unwrap_err().message.contains("did not stop"));
        });
    });
}

/// Nobody has asked it to stop.
#[test]
fn a_miner_that_says_it_stops_and_mines_on_is_ended() {
    let place = Place::new();
    place.allowed();
    let miner = r#"echo $$ > $told.pid
read -r line
echo '{"event":"stopping"}'
while sleep 0.5; do echo '{"event":"status","state":"mining"}'; done"#;
    let (done, took) = during(&place, miner, |_| {});
    assert_eq!(done.unwrap_err().code, "miner_failed");
    assert!(took < Duration::from_secs(20), "{took:?}");
    assert!(!is_alive(&place));
}

/// Without its output nobody knows what the miner does.
#[test]
fn a_miner_that_closes_its_output_is_ended() {
    let place = Place::new();
    place.allowed();
    let miner = "echo $$ > $told.pid\nexec >&-\nsleep 30";
    let (done, took) = during(&place, miner, |_| {});
    assert_eq!(done.unwrap_err().code, "miner_failed");
    assert!(took < Duration::from_secs(10), "{took:?}");
    assert!(!is_alive(&place));
}

#[test]
fn what_the_miner_says_about_the_network_is_kept() {
    let place = Place::new();
    place.allowed();
    let node = self::node(&place);
    let miner = r#"echo '{"event":"error","code":"wrong_network","message":"another network"}'"#;
    let setup = place.setup(node.port(), place.script(miner));
    let failure = run(&setup, Printed::default(), &AtomicBool::new(false)).unwrap_err();
    assert_eq!(failure.code, "wrong_network");
}

#[test]
fn what_is_missing_is_named() {
    let place = Place::new();
    place.allowed();
    // Port 9 has no node, and there is no program to start one.
    let setup = place.setup(9, place.script(OBEDIENT));
    let failure = run(&setup, Printed::default(), &AtomicBool::new(false)).unwrap_err();
    assert_eq!(failure.code, "node_missing");
    let node = node(&place);
    let setup = place.setup(node.port(), vec!["/no/miner".into()]);
    let failure = run(&setup, Printed::default(), &AtomicBool::new(false)).unwrap_err();
    assert_eq!(failure.code, "miner_missing");
    assert_eq!(place.told(), None);
}

#[test]
fn signs_of_the_computer() {
    let place = Place::new();
    let computer = place.computer();
    assert_eq!((computer.host(), computer.agent()), (Host::Own, None));
    // Values that cloud-init's ds-identify and the providers document.
    for (file, text, cloud) in [
        ("sys_vendor", "Amazon EC2", "AWS"),
        ("bios_version", "4.11.amazon", "AWS"),
        ("product_name", "Google Compute Engine", "Google Cloud"),
        (
            "chassis_asset_tag",
            "7783-7084-3265-9085-8269-3286-77",
            "Azure",
        ),
        ("chassis_asset_tag", "OracleCloud.com", "Oracle Cloud"),
        ("product_name", "Alibaba Cloud ECS", "Alibaba Cloud"),
        ("sys_vendor", "DigitalOcean", "DigitalOcean"),
        ("sys_vendor", "Hetzner", "Hetzner"),
    ] {
        let file = format!("root/sys/class/dmi/id/{file}");
        place.put(&file, &format!("{text}\n"));
        assert_eq!(computer.host(), Host::Cloud(cloud.into()), "{text}");
        place.put(&file, "To be filled by O.E.M.\n");
    }
    assert_eq!(computer.host(), Host::Own);
    place.put("root/run/cloud-init/cloud-id", "nocloud\n");
    assert_eq!(computer.host(), Host::Own);
    place.put("root/run/cloud-init/cloud-id", "exoscale\n");
    assert_eq!(computer.host(), Host::Cloud("exoscale".into()));

    let with = |name: &str, value: &str| {
        let mut computer = place.computer();
        computer.variables.insert(name.into(), value.into());
        computer
    };
    assert_eq!(with("CI", "true").host(), Host::NoMining("CI"));
    assert_eq!(with("CI", "false").agent(), None);
    assert_ne!(with("CI", "false").host(), Host::NoMining("CI"));
    for name in [
        "CLAUDECODE",
        "GEMINI_CLI",
        "CODEX_THREAD_ID",
        "CURSOR_AGENT",
    ] {
        assert_eq!(with(name, "1").agent(), Some(name));
    }
}

/// The program itself, with no variables of this machine: it answers in JSON, tells who has to act
/// next, and cannot be allowed through a pipe.
#[test]
fn the_program_tells_an_agent_what_to_do() {
    let place = Place::new();
    let dir = place.dir();
    let ask = |args: &[&str]| {
        let program = env!("CARGO_BIN_EXE_continuon-mine");
        let mut command = std::process::Command::new(program);
        command.env_clear().args(args).arg("--dir").arg(&dir);
        let output = command.output().unwrap();
        let answer: Value = serde_json::from_slice(&output.stdout).unwrap();
        (output.status.code().unwrap(), answer)
    };
    let (code, answer) = ask(&["status"]);
    assert_eq!((code, &answer["allowed"]), (0, &json!(false)));
    assert_eq!(answer["network"], Value::Null);
    assert!(answer["next"]
        .as_str()
        .unwrap()
        .contains("continuon-mine allow"));
    let (code, answer) = ask(&["start"]);
    assert_eq!((code, &answer["code"]), (3, &json!("permission_missing")));
    assert_eq!(answer["needs_owner"], true);
    let (code, answer) = ask(&["allow", "--card-watts", "300"]);
    assert_eq!((code, &answer["code"]), (3, &json!("owner_needed")));
    // It would change who gets the coins.
    let (code, answer) = ask(&["start", "--pool", "5"]);
    assert_eq!((code, &answer["code"]), (3, &json!("owner_needed")));
    for wrong in [
        &["start", "--blocks", "0"][..],
        &["start", "--x"],
        &["dance"],
    ] {
        let (code, answer) = ask(wrong);
        assert_eq!((code, &answer["code"]), (1, &json!("usage")), "{wrong:?}");
    }
    assert!(!dir.exists());
}
