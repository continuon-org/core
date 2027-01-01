"""Check the supported CLI in a fresh process outside its source directory."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import run


COMPANIONS = all(run.HERE.joinpath(name).is_file()
                 for name in ("delegation.py", "continuity.py", "continuity_reader.py"))


class CliTests(unittest.TestCase):
    def invoke(self, *args):
        with TemporaryDirectory() as cwd:
            return subprocess.run([sys.executable, str(run.HERE / "run.py"), *args],
                                  capture_output=True, text=True, cwd=cwd, timeout=60)

    @unittest.skipUnless(COMPANIONS, "Requires both companion experiments")
    def test_all_real_workers_and_receipt(self):
        with TemporaryDirectory() as directory:
            path = Path(directory, "report.json")
            cli = self.invoke("all", "--json", "--receipt", str(path))
            self.assertEqual(cli.returncode, 0, cli.stdout + cli.stderr)
            report = json.loads(cli.stdout)
            self.assertEqual(report, json.loads(path.read_text()))
            self.assertTrue(report["synthetic"] and report["ok"])
            self.assertNotIn("node", report)
            trials = report["results"]
            self.assertEqual(trials["delegation"]["data"]["revision"], 7)
            self.assertEqual(trials["continuity"]["data"]["profiles"], 64)
            market = trials["evidence"]["data"]
            self.assertEqual(market["separate"]["decision"], 9)
            self.assertEqual(market["shared"]["status"], "challenger")
            again = self.invoke("delegation", "--receipt", str(path))
            self.assertNotEqual(again.returncode, 0)
            self.assertEqual(report, json.loads(path.read_text()))

    @unittest.skipUnless(COMPANIONS, "Requires both companion experiments")
    def test_offline_never_claims_evidence(self):
        cli = self.invoke("offline", "--json")
        self.assertEqual(cli.returncode, 0, cli.stderr)
        self.assertEqual(set(json.loads(cli.stdout)["results"]), {"delegation", "continuity"})
        self.assertNotEqual(self.invoke("offline", "--node-port", "80").returncode, 0)

    def test_evidence_only_and_missing_companions(self):
        with TemporaryDirectory() as directory:
            path = Path(directory, "report.json")
            cli = self.invoke("evidence", "--json", "--receipt", str(path))
            self.assertEqual(cli.returncode, 0, cli.stderr)
            report = json.loads(cli.stdout)
            self.assertEqual(report, json.loads(path.read_text()))
            self.assertEqual(set(report["results"]), {"evidence"})
            self.assertTrue(report["synthetic"] and report["ok"])
            self.assertEqual(report["results"]["evidence"]["data"]["separate"]["decision"], 9)
            if not COMPANIONS:
                missing = self.invoke("all", "--json")
                self.assertEqual(missing.returncode, 1)
                incomplete = json.loads(missing.stdout)
                self.assertFalse(incomplete["ok"])
                self.assertTrue(incomplete["results"]["evidence"]["ok"])
                self.assertTrue(any(not incomplete["results"][key]["ok"]
                                    for key in ("delegation", "continuity")))

    def test_failed_gate_is_failure_not_a_challenger(self):
        with patch("private_gate.evaluate", side_effect=RuntimeError("worker unavailable")):
            report = run.collect("evidence", 1)
        self.assertFalse(report["ok"])
        self.assertNotIn("data", report["results"]["evidence"])
        self.assertIn("Skipped", report["node_error"])
