#!/usr/bin/env python3
"""List every part of the Aegis release APK, and every tool that builds it.

    aegis_sbom.py APK SHIPPED.txt OUT.json

Writes a bill of materials in the CycloneDX 1.6 format. Each entry has its
version, and its SHA-256 from the file that pins it: Cargo.lock,
verification-metadata.xml, release-toolchain.env or gradle.sh. `scope` says
where it goes: "required" can put code into the APK, "excluded" only helps to
build it. SHIPPED.txt is what `build.sh release` wrote. The file has no date, so
another build of the same commit gives the same bytes. Needs cargo.
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tomllib
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ANDROID = ROOT / "aegis" / "android"
TARGETS = ("aarch64-linux-android", "x86_64-linux-android")


def tree(edges: str) -> set[tuple[str, str, bool]]:
    """(name, version, whether it is this repository's own) of each crate."""
    out = set()
    for target in TARGETS:
        text = subprocess.run(["cargo", "tree", "--locked", "-p", "aegis-jni", "-e", edges, "--target", target, "--prefix", "none", "--format", "{p}"],
                              cwd=ROOT, check=True, capture_output=True, text=True).stdout
        for line in filter(None, text.splitlines()):
            m = re.fullmatch(r"(\S+) v(\S+)((?: \([^)]*\))*)", line)
            if not m:
                raise SystemExit(f"cargo tree printed a line this does not know: {line}")
            out.add((m[1], m[2], "(/" in m[3]))
    return out


def component(kind: str, name: str, version: str, scope: str, purl: str = "", sha256: str = "", group: str = "", note: str = "") -> dict:
    out = {"type": kind, "bom-ref": purl or f"{name}@{version}"} | ({"group": group} if group else {}) | {"name": name, "version": version, "scope": scope}
    if sha256:
        out["hashes"] = [{"alg": "SHA-256", "content": sha256}]
    if purl:
        out["purl"] = purl
    if note:
        out["description"] = note
    return out


def crates(lock: str, inside: set, every: set) -> list[dict]:
    sums = {(p["name"], p["version"]): p.get("checksum", "") for p in tomllib.loads(lock)["package"]}
    out = []
    for name, version, own in sorted(every):
        scope = "required" if (name, version, own) in inside else "excluded"
        if not own and not sums[name, version]:
            raise SystemExit(f"Cargo.lock has no hash for {name} {version}")
        out.append(component("library", name, version, scope, "" if own else f"pkg:cargo/{name}@{version}", sums[name, version],
                             note="source code in this repository" if own else ""))
    if lost := inside - every:
        raise SystemExit(f"in the app but not in the build: {sorted(lost)}")
    return out


def maven(metadata: str, shipped: set[str]) -> list[dict]:
    out, seen = [], set()
    for c in ET.fromstring(metadata).findall(".//{*}component"):
        group, name, version = (c.get(k, "") for k in ("group", "name", "version"))
        seen.add(key := f"{group}:{name}:{version}")
        files = {a.get("name", ""): a.find("{*}sha256").get("value") for a in c.findall("{*}artifact")}
        # The code, or for an entry without code the description that Gradle read.
        # Some code has more in its name, such as aapt2-<version>-linux.jar.
        code = [f for f in sorted(files, key=len) if f.endswith((".jar", ".aar"))]
        file = next((f for f in (*code, f"{name}-{version}.pom", f"{name}-{version}.module") if f in files), "")
        main = files.get(file, "")
        # The address means the plain jar unless it says otherwise.
        plain, end = file.rpartition(".")[::2]
        about = [("classifier", plain.removeprefix(f"{name}-{version}").lstrip("-")), ("type", end if end != "jar" else "")]
        suffix = "&".join(f"{k}={v}" for k, v in about if v)
        entry = component("library", name, version, "required" if key in shipped else "excluded", f"pkg:maven/{group}/{name}@{version}" + (suffix and f"?{suffix}"), main, group)
        if key in shipped and not main:
            raise SystemExit(f"verification-metadata.xml has no hash for {key}")
        out.append(entry)
    if lost := shipped - seen:
        raise SystemExit(f"in the app but not in verification-metadata.xml: {sorted(lost)}")
    return sorted(out, key=lambda e: e["bom-ref"])


def tools() -> list[dict]:
    pins = dict(re.findall(r"^(\w+)=(\S+)$", (ANDROID / "release-toolchain.env").read_text(), re.M))
    gradle = dict(re.findall(r"^(version|sha256)=(\S+)$", (ANDROID / "gradle.sh").read_text(), re.M))
    tree_hash = "The hash is of all its files, from aegis/android/tree-hash.sh"
    any_one = "Not pinned by hash: any copy of this version is accepted"
    return [component("application", "rust", pins["RUST_VERSION"], "required", sha256=pins["RUST_TREE_SHA256"],
                      note=f"{tree_hash}. Its standard library is compiled into the app"),
            component("application", "android-ndk", pins["NDK_VERSION"], "required", sha256=pins["NDK_TREE_SHA256"],
                      note=f"{tree_hash}. Its start files and its unwinder are linked into the app"),
            component("application", "gradle", gradle["version"], "excluded", sha256=gradle["sha256"]),
            component("application", "jdk", pins["JDK_MAJOR"], "excluded", note=any_one),
            component("application", "android-platform", "35", "excluded", note=any_one)]


def bom(sha256: str, components: list[dict]) -> dict:
    return {"$schema": "http://cyclonedx.org/schema/bom-1.6.schema.json", "bomFormat": "CycloneDX", "specVersion": "1.6", "version": 1,
            "metadata": {"component": {"type": "application", "bom-ref": "aegis", "name": "org.continuon.aegis",
                                       "description": "The unsigned release APK. A signed copy has another hash; scripts/verify_aegis_apk.py links the two.",
                                       "hashes": [{"alg": "SHA-256", "content": sha256}]}},
            "components": components}


def in_app(sbom: dict) -> tuple[set[str], set[str]]:
    """The published crates and the Maven libraries that it lists, in the names the release gate uses. The crates include
    those that run while the library is compiled."""
    cargo, libraries = set(), set()
    for c in sbom["components"]:
        if c.get("purl", "").startswith("pkg:cargo/"):
            cargo.add(f"{c['name']}@{c['version']}")
        elif c.get("purl", "").startswith("pkg:maven/") and c["scope"] == "required":
            libraries.add(f"{c['group']}:{c['name']}:{c['version']}")
    return cargo, libraries


def main(argv: list[str]) -> int:
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    apk, shipped, out = map(Path, argv)
    # A macro runs in the compiler; its own code is not in the library.
    parts = crates((ROOT / "Cargo.lock").read_text(), tree("normal,no-proc-macro"), tree("normal,build"))
    parts += maven((ANDROID / "gradle/verification-metadata.xml").read_text(), set(shipped.read_text().split()))
    data = bom(hashlib.sha256(apk.read_bytes()).hexdigest(), parts + tools())
    out.write_text(json.dumps(data, indent=1) + "\n")
    inside = sum(c["scope"] == "required" for c in data["components"])
    print(f"{inside} parts in the app, {len(data['components']) - inside} build tools")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
