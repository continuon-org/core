#!/usr/bin/env python3
"""Tests for tools/genesis-beacon/testnet.py."""

from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

import launch  # noqa: E402
import testnet  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "crates/node-cli/tests/fixtures"

# The arguments of the two files that the tests of crates/node-cli read.
# The first is so easy that a test can mine. The seeds of the second are documentation addresses, so a node
# that runs it by mistake calls nobody. The Rust tests put public ones in their place, in memory only.
EASY = ["--name", "testnet-rehearsal-1", "--opens", "2026-12-01T00:00:00Z", "--hashrate", "1", "--safety", "1"]
# Synthetic envelope for the encoder only. Not a release rulebook.
SAMPLE = FIXTURES / "testnet_sample.sha256"
FULL = [
    "--spec-manifest", str(SAMPLE),
    "--name", "testnet-1", "--opens", "2027-01-20T16:00:00Z", "--hashrate", "3400000000",
    "--seed", "192.0.2.1:19333=ann=64500", "--seed", "192.0.2.2:19333=bob=64501",
    "--seed", "198.51.100.1:19333=cleo=64502", "--seed", "203.0.113.1:19333=dan=64503",
    "--seed", "[2001:db8::1]:19333=eve=64504", "--seeds-as-of", "2027-01-13",
]


def run(args: list[str]) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        code = testnet.main(args)
    return code, out.getvalue(), err.getvalue()


def changed(args: list[str], name: str, value: str) -> list[str]:
    at = args.index(name) + 1
    return args[:at] + [value] + args[at + 1 :]


class TestTestnet(unittest.TestCase):
    def test_the_files_that_the_node_tests_read_are_current(self) -> None:
        for file, args in (("testnet_easy.json", EASY), ("testnet_full.json", FULL)):
            code, out, err = run(args)
            self.assertEqual((code, err), (0, ""))
            self.assertEqual(out, (FIXTURES / file).read_text(encoding="utf-8"), file)

    def test_manifest_binds_only_the_exact_bytes(self) -> None:
        raw = SAMPLE.read_bytes()
        digest = hashlib.sha256(raw).digest()
        network = json.loads(run(FULL)[1])
        self.assertEqual(network["spec_manifest_sha256"], digest.hex())
        longest = "testnet-" + "a" * 24
        tag = testnet.first_text(longest, digest)
        self.assertEqual(tag, testnet.first_text(longest) + digest)
        self.assertEqual(len(tag), 100)
        with self.assertRaises(launch.LaunchError):
            testnet.first_text(longest, digest[:-1])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "SPEC-MANIFEST.sha256"
            args = changed(FULL, "--spec-manifest", str(path))
            self.assertEqual(run(args)[:2], (1, ""))
            path.write_bytes(b"1" + raw[1:])
            changed_network = json.loads(run(args)[1])
            self.assertNotEqual(changed_network["genesis_id"], network["genesis_id"])
            self.assertNotEqual(changed_network["spec_manifest_sha256"], digest.hex())
            for bad in (b"", raw[:-1], raw + raw, raw.replace(b"\n", b"\r\n"),
                        raw.split(b"\n", 1)[1], b"g" + raw[1:], b"".join(reversed(raw.splitlines(True)))):
                path.write_bytes(bad)
                self.assertEqual(run(args)[:2], (1, ""))
        self.assertEqual(run(FULL[2:])[:2], (1, ""))
        self.assertNotIn("spec_manifest_sha256", json.loads(run(EASY)[1]))
        bound = json.loads(run(EASY + FULL[:2])[1])
        self.assertNotEqual(json.loads(run(EASY)[1])["genesis_id"], bound["genesis_id"])

    def test_verify_requires_an_independent_id(self) -> None:
        sample = FIXTURES / "testnet_full.json"
        pinned = json.loads(sample.read_bytes())["genesis_id"]
        args = ["verify", str(sample), str(SAMPLE), pinned]
        self.assertEqual(run(args)[0], 0)
        self.assertEqual(run(args[:-1])[0], 1)
        self.assertEqual(run(args[:-1] + ["0" * 64])[0], 1)
        with tempfile.TemporaryDirectory() as directory:
            manifest = Path(directory) / "manifest"
            manifest.write_bytes(b"1" + SAMPLE.read_bytes()[1:])
            self.assertEqual(run(["verify", str(sample), str(manifest), pinned])[0], 1)
            network = Path(directory) / "network.json"
            network.write_text(run(changed(FULL, "--spec-manifest", str(manifest)))[1])
            # Even a consistent replacement file and manifest fail under the original ID.
            self.assertEqual(run(["verify", str(network), str(manifest), pinned])[0], 1)
            other = json.loads(network.read_text())
            other["genesis_id"] = pinned
            network.write_text(json.dumps(other))
            self.assertEqual(run(["verify", str(network), str(manifest), pinned])[0], 1)

    def test_compress_agrees_with_the_lean_vectors(self) -> None:
        rows = json.loads((ROOT / "vectors/asert_vectors.json").read_text(encoding="utf-8"))["compress"]
        self.assertGreater(len(rows), 10)
        for row in rows:
            self.assertEqual(testnet.compress(int(row["target"], 16)), row["n_bits"], row)

    def test_the_first_difficulty(self) -> None:
        # By hand: 2^30 hashes a second, 2^3 times too hard, 120 s: 2^256 / (2^33 * 120) = 2^220 / 15.
        # 2^220 / 15 = 0x1111... (55 digits), so 28 bytes that start with 01 11 11.
        self.assertEqual(testnet.first_n_bits(2**30, 8), 0x1C01_1111)
        # The easiest one that the formula can give: 2^256 / 120 = 2^253 / 15 = 0x0222... (32 bytes).
        self.assertEqual(testnet.first_n_bits(1, 1), 0x2002_2222)
        # Ten times the hashrate and ten times the safety are the same.
        self.assertEqual(testnet.first_n_bits(34, 100), testnet.first_n_bits(340, 10))

    def test_the_first_text_cannot_be_that_of_a_launch(self) -> None:
        text = testnet.first_text("testnet-" + "a" * 24)
        self.assertLessEqual(len(text), 100)
        for prefix in (launch.MINER_TAG_PREFIX, b"CTN1"):
            self.assertFalse(text.startswith(prefix))

    def test_every_input_changes_the_id(self) -> None:
        ids = set()
        for args in (
            EASY,
            changed(EASY, "--name", "testnet-rehearsal-2"),
            changed(EASY, "--opens", "2026-12-01T00:00:01Z"),
            changed(EASY, "--hashrate", "1000"),
        ):
            ids.add(json.loads(run(args)[1])["genesis_id"])
        self.assertEqual(len(ids), 4)

    def test_refusals(self) -> None:
        for args, reason in (
            (changed(EASY, "--name", "mainnet-1"), "no name"),
            (changed(EASY, "--name", "testnet-"), "no name"),
            (changed(EASY, "--name", "testnet-A"), "no name"),
            (changed(EASY, "--name", "testnet-" + "a" * 25), "no name"),
            (changed(EASY, "--name", "testnet-1\n"), "no name"),
            (changed(EASY, "--opens", "2026-12-01"), "no time"),
            (changed(EASY, "--opens", "1960-01-01T00:00:00Z"), "not from 0"),
            (changed(EASY, "--hashrate", "0"), "at least 1"),
            (changed(EASY, "--hashrate", "3.4e9"), "integer"),
            (changed(EASY, "--safety", "0"), "from 1 to"),
            (changed(EASY, "--safety", "1000001"), "--safety"),
            (EASY + ["--seed", "8.8.1.1:1=ann=5"], "belong together"),
            (EASY + ["--seeds-as-of", "2027-01-13"], "belong together"),
            (changed(FULL, "--seeds-as-of", "2027-1-13"), "no date"),
            (FULL + ["--seed", "192.0.2.1:19333=fay=9"], "twice"),
            (EASY[2:], "required"),
        ):
            with self.subTest(args=args):
                code, out, err = run(args)
                self.assertEqual((code, out), (1, ""))
                self.assertIn(reason, err)
        for text in (
            "8.8.1.1:1", "8.8.1.1:1=ann", "8.8.1.1:1==5", "8.8.1.1:0=ann=5", "8.8.1.1:65536=ann=5",
            "8.8.1.1:1=ann=0", "8.8.1.1:1=ann=AS5", "8.8.1.1=ann=5", "example.org:1=ann=5",
            "2600:1::1:1=ann=5", "8.8.1.1:1=ann=5=6", "8.8.1.1:1=ann=4294967296",
            "8.8.1.1:1=Ann=5", "8.8.1.1:1= =5", "8.8.1.1:1=ann\n=5", "8.8.1.1:1=a\x1b[2J=5",
            "8.8.1.1:1=" + "a" * 33 + "=5",
        ):
            with self.subTest(seed=text), self.assertRaises(launch.LaunchError):
                testnet.seed(text)


if __name__ == "__main__":
    unittest.main()
