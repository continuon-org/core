#!/usr/bin/env python3
"""Run the test of every record in breaks/ by its name, and fail unless each one really ran (breaks/README.md).

Part of Gate G3 and G1-locked, like the records and their tests. `cargo test --workspace` alone passes when a test
is not built at all. Run it on a clean checkout: python3 -I scripts/run_breaks.py
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import sys

RESULT_RE = re.compile(r"^test result: (.*?); finished in", re.MULTILINE)


def run(root: Path, *command: str) -> subprocess.CompletedProcess:
    return subprocess.run(command, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors="replace")


def problems(root: Path) -> list[str]:
    records = sorted((root / "breaks").glob("*.json"))
    if not records:
        return ["breaks/ has no record."]
    metadata = run(root, "cargo", "metadata", "--locked", "--format-version", "1")
    if metadata.returncode:
        return [f"cargo metadata failed:\n{metadata.stderr}"]
    # Rust's test harness is a library with this name.
    found = [f"{node['id']}: no library may be called 'test'."
             for node in json.loads(metadata.stdout)["resolve"]["nodes"]
             if any(dep["name"] == "test" for dep in node["deps"])]
    for path in records:
        record = json.loads(path.read_text(encoding="utf-8"))
        if "retired" in record:
            continue
        crate, name = re.fullmatch(r"crates/([a-z0-9-]+)/tests/(break_[0-9]{3})\.rs", record["test"]).groups()
        count = len(re.findall(r"(?m)^#\[test\]$", (root / record["test"]).read_text(encoding="utf-8")))
        wanted = f"ok. {count} passed; 0 failed; 0 ignored; 0 measured; 0 filtered out"
        for profile in ((), ("--release",)):
            test = run(root, "cargo", "test", "--locked", "--manifest-path", f"crates/{crate}/Cargo.toml",
                       "--test", name, *profile)
            label = f"{path.name} ({'release' if profile else 'debug'})"
            if count and test.returncode == 0 and RESULT_RE.findall(test.stdout) == [wanted]:
                print(f"{label}: {wanted}")
            else:
                found.append(f"{label}: expected '{wanted}', at least 1 test and exit code 0, "
                             f"got {test.returncode}:\n{test.stdout}{test.stderr}")
    changed = run(root, "git", "status", "--porcelain", "--untracked-files=no")
    if changed.returncode or changed.stdout:
        found.append(f"The build or a test changed files of the repository:\n{changed.stdout}{changed.stderr}")
    return found


def main() -> int:
    found = problems(Path(__file__).resolve().parents[1])
    for problem in found:
        print(f"::error::{problem}")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
