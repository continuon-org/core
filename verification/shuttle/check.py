#!/usr/bin/env python3
"""Check the current engine and replay three deliberate mistakes in a disposable crate."""

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ENGINE = ROOT / "crates/gpu-miner/src/engine.rs"

# No production build depends on these tools. Check the temporary project with the
# repository's licence policy before compiling either binary.
MANIFEST = """\
[package]
name = "worker-handoff"
version = "0.1.0"
edition = "2021"
license = "MIT OR Apache-2.0"
publish = false

[dependencies]
shuttle = "=0.9.11"
syn = { version = "=2.0.119", features = ["full"] }
proc-macro2 = { version = "=1.0.113", features = ["span-locations"] }

[workspace]
"""


def replace_once(source: str, old: str, new: str) -> str:
    if source.count(old) != 1:
        raise SystemExit(f"expected one control site for {old!r} in the selected engine items")
    return source.replace(old, new)


def controls(source: str):
    # Make each change independently and only to the temporary excerpts.
    guard = "if state.work.as_ref().is_some_and(|w| w.parent == work.parent) {"
    yield "erase_B", "dfs", "wrong replacement after A, source_first=true", replace_once(source, guard, "{")

    stop = "        if state.done {\n            return;\n        }\n"
    drain = "        if let Some((work, nonce)) = state.blocks.pop_front() {"
    moved = replace_once(replace_once(source, stop, ""), drain, stop + drain)
    yield "stop_first", "random", "lost or duplicate delivery, queued=1", moved

    early = replace_once(source, "if !left.is_zero() {", "if left > Duration::from_millis(1) {")
    yield "poll_early", "random", "early poll", early


def check(work: Path) -> None:
    (work / "Cargo.toml").write_text(MANIFEST, encoding="utf-8")
    shutil.copyfile(HERE / "Cargo.lock", work / "Cargo.lock")
    (work / "src/bin").mkdir(parents=True)
    shutil.copyfile(HERE / "extract.rs", work / "src/bin/extract.rs")
    shutil.copyfile(HERE / "handoff.rs", work / "src/main.rs")
    items = work / "src/engine_items.rs"

    def cargo(*args, **kwargs):
        return subprocess.run(["cargo", *args], cwd=work, text=True,
                              env=dict(os.environ, RUST_BACKTRACE="0"), **kwargs)

    cargo("deny", "--locked", "--config", ROOT / "deny.toml", "check", "licenses", check=True)
    engine = ENGINE.read_bytes()
    print("engine.rs SHA-256", hashlib.sha256(engine).hexdigest(), flush=True)
    run = ("run", "--quiet", "--locked", "--bin")
    source = cargo(*run, "extract", input=engine.decode(), stdout=subprocess.PIPE, check=True).stdout
    items.write_text(source, encoding="utf-8")
    command = (*run, "worker-handoff", "--")
    for mode in ("dfs", "random"):
        for parent in ("different", "same"):
            cargo(*command, mode, parent, check=True)

    saved = (HERE / "schedules.txt").read_text(encoding="utf-8").splitlines()
    schedules = dict(line.split() for line in saved)
    if len(schedules) != len(saved):
        raise SystemExit("duplicate schedule")
    for name, mode, reason, mutant in controls(source):
        items.write_text(mutant, encoding="utf-8")
        if name not in schedules:
            raise SystemExit(f"missing schedule {name}")
        schedule = schedules.pop(name)
        for label, args in (("replay", [schedule]), ("search", [])):
            proc = cargo(*command, mode, "different", *args, capture_output=True)
            match = re.search(r'failing schedule:\s*"([\s0-9a-f]+)"', proc.stderr)
            if proc.returncode != 101 or reason not in proc.stderr or not match:
                raise SystemExit(f"unexpected {name} {label} outcome {proc.returncode}\n{proc.stderr}")
            actual = "".join(match[1].split())
            if actual != schedule:
                raise SystemExit(f"{name} {label} produced a different schedule {actual}")
        print(f"{name} replay and search caught {reason!r} on {schedule}", flush=True)
    if schedules:
        raise SystemExit(f"unhandled schedules {list(schedules)}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="worker-handoff-") as directory:
        check(Path(directory))
