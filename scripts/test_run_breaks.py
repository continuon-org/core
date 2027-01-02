#!/usr/bin/env python3
"""Tests run_breaks.py with a stand-in for cargo, so that they need no Rust."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_breaks  # noqa: E402

GOOD = "test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s\n"
CARGO = """#!{python}
import json, os, sys
with open(os.environ["CALLS"], "a") as calls:
    print(*sys.argv[1:], file=calls)
if sys.argv[1] == "metadata":
    print(json.dumps({{"resolve": {{"nodes": [{{"id": "a", "deps": [{{"name": os.environ["DEP"]}}]}}]}}}}))
    sys.exit(int(os.environ["METADATA"]))
if os.environ["EDIT"]:
    open(os.environ["EDIT"], "a").write("// changed")
release = "--release" in sys.argv
print(os.environ["RELEASE" if release else "DEBUG"], end="")
sys.exit(int(os.environ["CODE"]))
"""


class RunBreaks(unittest.TestCase):
    TEST = "crates/a/tests/break_001.rs"

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "repo"
        (self.root / "breaks").mkdir(parents=True)
        (self.root / self.TEST).parent.mkdir(parents=True)
        self.write("#[test]\nfn a() {}\n\n#[test]\nfn b() {}\n")
        self.record()
        (Path(tmp.name) / "bin").mkdir()
        cargo = Path(tmp.name) / "bin/cargo"
        cargo.write_text(CARGO.format(python=sys.executable), encoding="utf-8")
        cargo.chmod(0o755)
        self.calls = Path(tmp.name) / "calls"
        self.env = {"PATH": f"{cargo.parent}{os.pathsep}{os.environ['PATH']}", "CALLS": str(self.calls), "DEP": "b",
                    "METADATA": "0", "EDIT": "", "DEBUG": GOOD, "RELEASE": GOOD, "CODE": "0"}
        self.git("init", "-q")
        self.commit()

    def git(self, *args: str) -> None:
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args], cwd=self.root, check=True)

    def commit(self) -> None:
        self.git("add", "-A")
        self.git("commit", "-qm", "x", "--allow-empty")

    def write(self, text: str) -> None:
        (self.root / self.TEST).write_text(text, encoding="utf-8")

    def record(self, **more: str) -> None:
        (self.root / "breaks/001.json").write_text(json.dumps({"test": self.TEST, **more}), encoding="utf-8")

    def problems(self, **env: str) -> list[str]:
        with mock.patch.dict(os.environ, {**self.env, **env}), mock.patch("builtins.print"):
            return run_breaks.problems(self.root)

    def test_runs_each_test_by_name_in_both_profiles(self) -> None:
        self.assertEqual(self.problems(), [])
        call = "test --locked --manifest-path crates/a/Cargo.toml --test break_001"
        self.assertEqual(self.calls.read_text().splitlines()[1:], [call, call + " --release"])

    def test_refuses_a_test_that_did_not_run_as_written(self) -> None:
        for text in ("", GOOD.replace("2 passed", "1 passed"), GOOD.replace("0 ignored", "1 ignored"),
                     GOOD.replace("0 filtered", "1 filtered"), GOOD.replace("ok.", "FAILED."), GOOD + GOOD):
            for profile in ("DEBUG", "RELEASE"):
                with self.subTest(text=text, profile=profile):
                    found = self.problems(**{profile: text})
                    self.assertEqual(len(found), 1)
                    self.assertIn(f"001.json ({profile.lower()})", found[0])
        self.assertEqual(len(self.problems(CODE="101")), 2)

    def test_refuses_a_file_without_tests(self) -> None:
        self.write("fn a() {}\n")
        self.commit()
        self.assertEqual(len(self.problems(DEBUG=GOOD.replace("2", "0", 1), RELEASE=GOOD.replace("2", "0", 1))), 2)

    def test_refuses_changed_files_and_a_library_named_test(self) -> None:
        self.assertIn("changed files", self.problems(EDIT=self.TEST)[0])
        self.git("checkout", "-q", ".")
        self.assertIn("'test'", self.problems(DEP="test")[0])
        self.assertIn("metadata", self.problems(METADATA="1")[0])

    def test_skips_a_retired_record_but_not_an_empty_folder(self) -> None:
        self.record(retired="Gone.")
        self.commit()
        self.assertEqual(self.problems(), [])
        self.assertEqual(len(self.calls.read_text().splitlines()), 1)
        (self.root / "breaks/001.json").unlink()
        self.assertEqual(self.problems(), ["breaks/ has no record."])

    def test_the_program_fails_when_it_finds_a_problem(self) -> None:
        script = self.root / "scripts/run_breaks.py"
        script.parent.mkdir()
        script.write_bytes(Path(run_breaks.__file__).read_bytes())
        for code, wanted in (("0", 0), ("101", 1)):
            result = subprocess.run([sys.executable, "-I", str(script)], env={**os.environ, **self.env, "CODE": code},
                                    capture_output=True, text=True, check=False)
            self.assertEqual(result.returncode, wanted, result.stderr)
            self.assertEqual(result.stdout.count("::error::"), 2 * wanted)

    def test_gate_g3_runs_it(self) -> None:
        workflow = (Path(__file__).resolve().parents[1] / ".github/workflows/ci-gates.yml").read_text(encoding="utf-8")
        g3 = workflow.split("\n  g3-rust-tests:", 1)[1].split("\n  g3d-public-api:", 1)[0]
        self.assertLess(g3.index("\n        run: python3 -I scripts/run_breaks.py #"), g3.index("cargo test --workspace"))


if __name__ == "__main__":
    unittest.main()
