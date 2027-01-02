#!/usr/bin/env python3
"""Collect the licences of all code in the programs that scripts/release_build.sh builds.

    release_licences.py FOLDER PACKAGE...

Writes LICENSES.txt and RUST-COPYRIGHT.html into FOLDER. It stops if a library has no licence file
or does not come from CARGO_HOME, which release_build.sh makes anew, or if the C library is not the version whose licence is here, because then nobody may pass on a
program that contains it. Libraries that only run while building,
such as derive macros, are listed too. The text has no date and no path of this machine.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# The programs are static, so they contain the C library musl from the Rust toolchain. Cargo does not know
# of it. The file is COPYRIGHT of musl's release.
MUSL = "1.2.5"
MUSL_FILE = ROOT / f"scripts/musl-{MUSL}-COPYRIGHT"
NAMES = ("LICEN", "COPY", "NOTICE", "UNLICENSE")


def shipped(metadata: dict, packages: list[str]) -> list[dict]:
    """The packages, and every library that their programs use."""
    by_id = {p["id"]: p for p in metadata["packages"]}
    uses = {n["id"]: n["deps"] for n in metadata["resolve"]["nodes"]}
    todo = [i for i in metadata["workspace_members"] if by_id[i]["name"] in packages]
    if len(todo) != len(packages):
        raise SystemExit("error: a package is not in this workspace")
    found = set()
    while todo:
        if (i := todo.pop()) not in found:
            found.add(i)
            # Kind None is a normal dependency. The others are for tests and build scripts.
            todo += [d["pkg"] for d in uses[i] if any(k["kind"] is None for k in d["dep_kinds"])]
    return sorted((by_id[i] for i in found), key=lambda p: (p["name"], p["version"]))


def check_musl(library: bytes) -> None:
    """Stops unless libc.a holds the version text of MUSL, and no other."""
    # Not after a space: there the compiler names itself, as "GCC: (GNU) 9.4.0".
    found = set(re.findall(rb"(?<![\w. ])(\d+\.\d+\.\d+)\0", library))
    if found != {MUSL.encode()}:
        raise SystemExit(f"error: this toolchain has musl {sorted(found)}, not {MUSL}: add the licence of that version")


def licences(parts: list[dict], root: Path, downloads: Path) -> str:
    own = [root / "LICENSE-APACHE", root / "LICENSE-MIT"]
    out = [("Continuon", "MIT OR Apache-2.0", own), (f"musl {MUSL}", "MIT", [MUSL_FILE])]
    for part in parts:
        folder = Path(part["manifest_path"]).parent
        own_crate = part["source"] is None
        # Cargo's settings can name another source, or a folder for one library, which then has no source.
        if not folder.resolve().is_relative_to((root if own_crate else downloads).resolve()):
            raise SystemExit(f"error: {part['name']} {part['version']} is not a fresh download: {folder}")
        if own_crate:
            continue
        files = sorted(f for f in folder.iterdir()
                       if (f.is_file() or f.is_symlink()) and f.name.upper().startswith(NAMES))
        if any(f.is_symlink() for f in files):  # it could show a file of this machine
            raise SystemExit(f"error: a licence file of {part['name']} {part['version']} is a link")
        if not files:
            raise SystemExit(f"error: {part['name']} {part['version']} comes without a licence file")
        out.append((f"{part['name']} {part['version']}", part["license"], files))
    text = "The programs in this folder contain the code below, and Rust's own library (RUST-COPYRIGHT.html).\n"
    for name, licence, files in out:
        text += f"\n{'=' * 80}\n{name}: {licence}\n"
        for file in files:
            text += f"\n--- {file.name}\n\n{file.read_text(encoding='utf-8').strip()}\n"
    return text


def main(folder: str, *packages: str) -> None:
    pins = (ROOT / "scripts/release-toolchain.env").read_text(encoding="utf-8").splitlines()
    pin = dict(line.split("=") for line in pins if line and not line.startswith("#"))
    toolchain = f"+{pin['RUST_VERSION']}-{pin['RUST_HOST']}"

    def run(*command: str) -> str:
        return subprocess.run(command, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout

    metadata = json.loads(run("cargo", toolchain, "metadata", "--locked", "--format-version", "1",
                              "--filter-platform", pin["RUST_TARGET"]))
    sysroot = Path(run("rustc", toolchain, "--print", "sysroot").strip())
    check_musl((sysroot / f"lib/rustlib/{pin['RUST_TARGET']}/lib/self-contained/libc.a").read_bytes())
    text = licences(shipped(metadata, list(packages)), ROOT, Path(os.environ["CARGO_HOME"], "registry/src"))
    Path(folder, "LICENSES.txt").write_text(text, encoding="utf-8")
    copyright_page = sysroot / "share/doc/rust/COPYRIGHT-library.html"
    Path(folder, "RUST-COPYRIGHT.html").write_bytes(copyright_page.read_bytes())


if __name__ == "__main__":
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
