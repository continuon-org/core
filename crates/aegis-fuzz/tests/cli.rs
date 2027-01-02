//! End-to-end CLI contract test for `aegis-fuzz`: verifies `seeds <dir>` writes
//! `<dir>/<target>/seed-NNN` plus `<dir>/dictionary`, and `check <target> <file>...`
//! validates every generated seed corpus file.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

const TARGETS: [&str; 4] = ["qr", "psbt", "tx", "address"];

fn unique_temp_dir() -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!("aegis-fuzz-test-{}-{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn cli_seeds_and_check_subcommands_round_trip() {
    let bin = env!("CARGO_BIN_EXE_aegis-fuzz");
    let dir = unique_temp_dir();

    let status = Command::new(bin)
        .arg("seeds")
        .arg(&dir)
        .status()
        .expect("run aegis-fuzz seeds");
    assert!(status.success(), "`aegis-fuzz seeds` failed: {status}");

    let dict = fs::read_to_string(dir.join("dictionary")).expect("read dictionary");
    assert!(
        dict.contains("\"\\x70\\x73\\x62\\x74\\xff\""),
        "dictionary missing psbt\\xff token"
    );
    assert!(
        dict.contains(
            "\"\\x75\\x72\\x3a\\x63\\x72\\x79\\x70\\x74\\x6f\\x2d\\x70\\x73\\x62\\x74\\x2f\""
        ),
        "dictionary missing ur:crypto-psbt/ token"
    );
    assert!(
        dict.contains("\"\\x42\\x24\""),
        "dictionary missing B$ token"
    );

    for target in TARGETS {
        let target_dir = dir.join(target);
        let mut files: Vec<PathBuf> = fs::read_dir(&target_dir)
            .expect("read target seed dir")
            .map(|e| e.expect("dir entry").path())
            .filter(|p| p.is_file())
            .collect();
        files.sort();
        assert!(
            !files.is_empty(),
            "no seed files generated for target {target}"
        );
        assert!(
            files.iter().all(|p| p
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("seed-"))),
            "unexpected filename in {target_dir:?}: {files:?}"
        );

        let check_out = Command::new(bin)
            .arg("check")
            .arg(target)
            .args(&files)
            .output()
            .expect("run aegis-fuzz check");
        assert!(
            check_out.status.success(),
            "`aegis-fuzz check {target}` failed: {}",
            String::from_utf8_lossy(&check_out.stderr)
        );
    }

    // Invalid invocations exit non-zero cleanly.
    let bad = Command::new(bin)
        .args(["check", "not-a-target", "missing"])
        .output()
        .expect("run invalid target");
    assert!(!bad.status.success());

    let _ = fs::remove_dir_all(&dir);
}
