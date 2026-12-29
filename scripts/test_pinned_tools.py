#!/usr/bin/env python3
"""The workflows name outside code by commit and compilers by version (docs/library-updates.md)."""
from __future__ import annotations

import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORKFLOWS = sorted(p for p in (ROOT / ".github").rglob("*") if p.suffix in (".yml", ".yaml"))
# A tag or a branch can move to other code without a change here.
USES = re.compile(r"""^\s*(?:-\s+)?["']?uses["']?\s*:\s*(.*?)\s*$""", re.M)
PINNED = re.compile(r"\./\S+|[\w.-]+/[\w./-]+@[0-9a-f]{40} # \S+")
RUST = re.compile(r"""^\s*(?:toolchain|RUSTUP_TOOLCHAIN)\s*:\s*["']?([^"'\s#]*)""", re.M)


def version(settings: str) -> str:
    return re.search(r"^RUST_VERSION=(\S+)$", (ROOT / settings).read_text(), re.M)[1]


class PinnedTools(unittest.TestCase):
    def test_actions(self) -> None:
        found = [(p.name, u) for p in WORKFLOWS for u in USES.findall(p.read_text())]
        self.assertGreater(len(found), 50)
        self.assertEqual([x for x in found if not PINNED.fullmatch(x[1])], [])

    def test_rust(self) -> None:
        found = {(p.name, v) for p in WORKFLOWS for v in RUST.findall(p.read_text())}
        self.assertEqual({x for x in found if not re.fullmatch(r"\d+\.\d+\.\d+", x[1])}, set())

    def test_tests_use_the_compiler_of_the_released_programs(self) -> None:
        rust = version("scripts/release-toolchain.env")
        for name in ("ci-gates.yml", "arm64-tests.yml"):
            text = (ROOT / ".github/workflows" / name).read_text()
            named = re.findall(r"(?:^ *toolchain: |cargo \+|toolchain install )([\d.]+|stable|nightly)\b", text, re.M)
            self.assertEqual(set(named), {rust}, name)
        jobs = (ROOT / ".github/workflows/ci-gates.yml").read_text()
        g3 = jobs.split("\n  g3-permanent-tests:\n", 1)[1].split("\n  g3d-public-api:\n", 1)[0]
        # RUSTUP_TOOLCHAIN wins over the installed default, so both must name it.
        self.assertEqual(RUST.findall(g3), [version("scripts/release-toolchain.env")] * 4)
        for name in ("aegis-android.yml", "aegis-android-restart.yml"):
            text = (ROOT / ".github/workflows" / name).read_text()
            self.assertEqual(RUST.findall(text), [version("aegis/android/release-toolchain.env")], name)


if __name__ == "__main__":
    unittest.main()
