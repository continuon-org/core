#!/usr/bin/env python3
"""Tests of scripts/library_flaws.py with made-up scans."""
from __future__ import annotations

import datetime
import json
import tempfile
import unittest
import zipfile
from pathlib import Path

import library_flaws as lf

DAY = datetime.date(2027, 1, 10)


def scan(*packages: tuple[str, str, list[str]]) -> dict:
    return {"results": [{"packages": [
        {"package": {"name": n, "version": v, "ecosystem": "crates.io"},
         **({"vulnerabilities": [{"id": i, "summary": "bad"} for i in ids]} if ids else {})}
        for n, v, ids in packages]}]}


class LibraryFlaws(unittest.TestCase):
    def test_tree(self) -> None:
        tree = "wallet v0.1.0 (/x/crates/wallet)\nserde v1.0.2\nserde v1.0.2 (*)\n\nderive v2.0.0 (proc-macro)\nderive v2.0.0 (proc-macro) (*)\n"
        self.assertEqual(lf.libraries(tree), {"serde@1.0.2", "derive@2.0.0"})
        for bad in ("", "wallet v0.1.0 (/x)", "serde v1.0.2 (https://example.org/fork#abc)"):
            with self.assertRaises(lf.Bad):
                lf.libraries(bad)

    def test_only_our_libraries_at_our_version_count(self) -> None:
        s = scan(("a", "1.0.0", ["RUSTSEC-1"]), ("a", "2.0.0", ["RUSTSEC-2"]), ("b", "1.0.0", ["RUSTSEC-3"]))
        self.assertEqual(set(lf.flaws(s, {"a@1.0.0"})), {"RUSTSEC-1 a"})

    def test_a_library_the_scanner_missed(self) -> None:
        with self.assertRaisesRegex(lf.Bad, "b@1.0.0"):
            lf.flaws(scan(("a", "1.0.0", [])), {"a@1.0.0", "b@1.0.0"})

    def test_judge(self) -> None:
        found = {"RUSTSEC-1 a": "a@1.0.0: bad"}
        entry = lambda until: {"RUSTSEC-1 a": {"reason": "not reachable", "until": until}}
        self.assertEqual(len(lf.judge(found, {}, DAY)[0]), 1)
        self.assertEqual(lf.judge(found, entry("2027-01-11"), DAY)[0], [])
        self.assertEqual(len(lf.judge(found, entry("2027-01-10"), DAY)[0]), 1)  # counts again on the day itself
        self.assertEqual(lf.judge({}, entry("2027-01-11"), DAY)[0], [])
        for bad in ({"reason": "x"}, {"until": "2027-02-01"}, {"reason": " ", "until": "2027-02-01"}):
            with self.assertRaises(lf.Bad):
                lf.judge(found, {"RUSTSEC-1 a": bad}, DAY)

    def test_database(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, "osv-scalibr", "crates.io", "all.zip")
            with self.assertRaises(lf.Bad):
                lf.database(Path(tmp))
            path.parent.mkdir(parents=True)
            path.write_text("<html>")
            with self.assertRaises(lf.Bad):
                lf.database(Path(tmp))
            with zipfile.ZipFile(path, "w") as z:
                z.writestr("RUSTSEC-1.json", "{}")
            lf.database(Path(tmp))

    def test_committed_exceptions_are_well_formed(self) -> None:
        lf.judge({}, json.loads(lf.ACCEPTED.read_text()), DAY)


if __name__ == "__main__":
    unittest.main()
