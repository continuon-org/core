#!/usr/bin/env python3
"""Fail on a publicly known flaw in a library of the node, the wallets, the mining pool or the miners.

    library_flaws.py OSV.json DATABASES_DIR

OSV.json is what OSV-Scanner wrote for Cargo.lock (.github/workflows/library-flaws.yml). A flaw
counts when its library is built into one of PROGRAMS on any system, or runs while one is built.
The Aegis release gate judges the libraries of the app.

A flaw that does not affect us is excused in scripts/accepted-library-flaws.json, for example
"RUSTSEC-2026-0001 some-crate@1.2.3", with a reason and an `until` date on which it counts again.
A scanner that stopped part-way finds nothing and looks clean, so this also checks that it had its
database and reported on every library. Standard library only.
"""
from __future__ import annotations

import datetime
import json
import re
import subprocess
import sys
import zipfile
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ACCEPTED = ROOT / "scripts" / "accepted-library-flaws.json"
PROGRAMS = ("node-cli", "wallet", "wallet-online", "mining-pool", "mine", "gpu-miner")
# The database lists more than a thousand flaws. Fewer than this is a broken download.
FEWEST_FLAWS = 500


class Bad(Exception):
    pass


def libraries(tree: str) -> set[str]:
    """name@version of every published crate in `cargo tree --prefix none --format {p}`."""
    found = set()
    for line in tree.splitlines():
        if not line.strip() or re.search(r" \(/.*\)$", line):  # a crate of this repository
            continue
        m = re.fullmatch(r"(\S+) v(\S+)(?: \(proc-macro\))?(?: \(\*\))?", line)
        if not m:
            raise Bad(f"cargo tree wrote a line that this script does not know: {line}")
        found.add(f"{m[1]}@{m[2]}")
    if not found:
        raise Bad("cargo tree named no library")
    return found


def used() -> set[str]:
    command = ["cargo", "tree", "--locked", "--all-features", "--target", "all", "-e", "normal,build",
               "--prefix", "none", "--format", "{p}"]
    for program in PROGRAMS:
        command += ["-p", program]
    return libraries(subprocess.run(command, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout)


def database(folder: Path) -> None:
    """Without its database OSV-Scanner goes on and finds nothing."""
    path = folder / "osv-scalibr" / "crates.io" / "all.zip"
    if not zipfile.is_zipfile(path):
        raise Bad("OSV-Scanner had no crates.io database")
    with zipfile.ZipFile(path) as z:
        if (count := sum(name.endswith(".json") for name in z.namelist())) < FEWEST_FLAWS:
            raise Bad(f"OSV-Scanner's crates.io database has only {count} entries")
        # OSV-Scanner skips an entry that it cannot read, and says nothing.
        try:
            damaged = z.testzip()
        except (zipfile.BadZipFile, zlib.error, EOFError) as e:
            damaged = e
        if damaged is not None:
            raise Bad(f"OSV-Scanner's crates.io database is damaged: {damaged}")


def flaws(scan: dict, ours: set[str]) -> dict[str, str]:
    """Known flaws in our libraries: "ID crate@version" -> description."""
    found, seen = {}, set()
    for source in scan["results"]:
        for p in source["packages"]:
            name, version = p["package"]["name"], p["package"]["version"]
            key = f"{name}@{version}"
            seen.add(key)
            if key in ours:
                for v in p.get("vulnerabilities", []):
                    found[f"{v['id']} {key}"] = v.get("summary") or "no summary"
    if lost := ours - seen:
        raise Bad(f"OSV-Scanner did not report on: {', '.join(sorted(lost))}")
    return found


def judge(found: dict[str, str], accepted: dict, today: datetime.date) -> tuple[list[str], list[str]]:
    """(lines that fail, lines to print only)"""
    fail, info = [], []
    for key, entry in accepted.items():
        if set(entry) != {"reason", "until"} or not entry["reason"].strip():
            raise Bad(f"{ACCEPTED.name}, {key}: needs a reason and an until date, and nothing else")
        until = datetime.date.fromisoformat(entry["until"])
        if key not in found:
            info.append(f"No longer found, so its entry can go: {key}")
        elif today >= until:
            fail.append(f"{key} ({found[key]}). It was excused until {until}: {entry['reason']}")
        else:
            info.append(f"Excused until {until}: {key} ({found[key]}). {entry['reason']}")
    fail += [f"{key} ({what})" for key, what in found.items() if key not in accepted]
    return sorted(fail), sorted(info)


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        database(Path(argv[1]))
        ours = used()
        found = flaws(json.loads(Path(argv[0]).read_text()), ours)
        fail, info = judge(found, json.loads(ACCEPTED.read_text()), datetime.datetime.now(datetime.timezone.utc).date())
    except Bad as e:
        print(f"::error::{e}")
        return 1
    print("\n".join(info + [f"::error::Known flaw: {line}" for line in fail]))
    print(f"{len(ours)} libraries of {', '.join(PROGRAMS)}: {len(fail)} known flaws that count.")
    return 1 if fail else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
