//! `continuon-mine` starts this program, waits for it, and stops it again.

use mine::allow::{allow, Wish};
use mine::computer::Computer;
use mine::run::{run, unix_now, Setup};
use std::net::{Ipv4Addr, TcpListener};
use std::sync::atomic::AtomicBool;

#[test]
fn the_one_command_runs_a_node() {
    let dir = std::env::temp_dir().join(format!("continuon-node-mine-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("root/etc")).unwrap();
    std::fs::write(dir.join("root/etc/machine-id"), "0".repeat(32)).unwrap();
    // A miner that hashes nothing.
    let miner = dir.join("miner.sh");
    let script = r#"
echo '{"event":"ready","device":"test"}'
read -r line
[ "$line" = resume ] || exit 2
echo '{"event":"stopping"}'; echo '{"event":"stopped"}'"#;
    std::fs::write(&miner, script).unwrap();
    let computer = Computer {
        variables: Default::default(),
        root: dir.join("root"),
        terminal: true,
    };
    let wish = Wish {
        card_watts: 100,
        max_watts: 100,
        hours_per_day: 1,
        ..Wish::default()
    };
    let (place, now) = (dir.join("mine"), unix_now());
    let mut input = "yes\n".as_bytes();
    allow(&place, &computer, &wish, now, &mut input, &mut Vec::new()).unwrap();

    let free = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let node_port = free.local_addr().unwrap().port();
    drop(free);
    let setup = Setup {
        dir: place.clone(),
        computer,
        node: env!("CARGO_BIN_EXE_continuon-node").into(),
        node_port,
        miner: vec!["/bin/sh".into(), miner.to_str().unwrap().into()],
        pool: None,
        device: None,
        count: 1,
    };
    // Twice, so that the second one opens the directory that the first one has left.
    for _ in 0..2 {
        run(&setup, std::io::sink(), &AtomicBool::new(false)).unwrap();
        let log = std::fs::read_to_string(place.join("node.log")).unwrap();
        assert!(log.ends_with("Stopped.\n"), "{log}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
