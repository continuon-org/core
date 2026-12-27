#!/usr/bin/env python3
"""The required checks of ci-gates.yml must take their settings from the workflow, not from other files."""

from __future__ import annotations

from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import textwrap
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = (REPO_ROOT / ".github/workflows/ci-gates.yml").read_text(encoding="utf-8")
STEP = "      - name: Refuse files that would change how the checks run\n"


def job(name: str) -> str:
    return re.split(r"(?m)^  (?=\S)", WORKFLOW.split(f"\n  {name}:\n", 1)[1], maxsplit=1)[0]


@unittest.skipUnless(shutil.which("git") and shutil.which("bash"), "needs git and bash")
class SettingsFileTests(unittest.TestCase):
    def passes(self, *paths: str) -> bool:
        body = job("docs-and-manifests").split(STEP, 1)[1].split("        run: |\n", 1)[1]
        script = textwrap.dedent(body.split("\n      - name:", 1)[0])
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp, "pr")
            for path in ("README.md", *paths):
                (repo / path).parent.mkdir(parents=True, exist_ok=True)
                (repo / path).write_text("x", encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            subprocess.run(["git", "add", "-Af"], cwd=repo, check=True)
            done = subprocess.run(["bash", "-c", script], cwd=tmp, capture_output=True, text=True,
                                  env={"PATH": "/usr/local/bin:/usr/bin:/bin", "RUNNER_TEMP": tmp})
        self.assertEqual(bool(done.returncode), "::error::Not allowed here" in done.stdout, done.stderr)
        return done.returncode == 0

    def test_settings_files_are_refused(self) -> None:
        for path in ("rust-toolchain", "rust-toolchain.toml", "crates/node/rust-toolchain.toml", ".cargo/config.toml",
                     ".cargo/config", "crates/.cargo/config.toml", ".Cargo/config.toml", ".cargo", "unittest.py",
                     "unittest/__init__.py", "unittest.pyc", "unittest.abi3.so", "tools/a/unittest.py",
                     "a\nb/.cargo/config", "deny.exceptions.toml", ".deny.exceptions.toml", ".config/deny.exceptions.toml"):
            with self.subTest(path):
                self.assertFalse(self.passes(path))

    def test_other_files_are_accepted(self) -> None:
        self.assertTrue(self.passes("scripts/release-toolchain.env", "lean/a/lean-toolchain", "crates/a/Cargo.toml",
                                    "scripts/test_unittest_helpers.py", "docs/rust-toolchain-notes.md"))

    def test_the_refusal_comes_before_any_code_of_the_pull_request(self) -> None:
        steps = job("docs-and-manifests")
        for step in (STEP, "python3 -I base/scripts/repo_lint.py --files pr",
                     "python3 -I base/scripts/check_dependency_zones.py --root pr\n"):
            self.assertLess(steps.index(step), steps.index("working-directory: pr"))


class WorkflowTests(unittest.TestCase):
    def test_the_rust_tests_name_their_toolchain(self) -> None:
        self.assertRegex(job("g3-rust-tests"), r"(?m)^    env:\n      RUSTUP_TOOLCHAIN: \S")

    def test_no_required_job_skips_its_work(self) -> None:
        for name in ("docs-and-manifests", "g0-license-audit", "g3-rust-tests", "g1-spec-lock"):
            with self.subTest(name):
                self.assertNotRegex(job(name), r"(?m)^ +(- )?(if|continue-on-error):")

    def test_python_ignores_the_folder_it_starts_in(self) -> None:
        code = re.sub(r"(?m)^ *#.*", "", WORKFLOW)
        commands = re.findall(r"\bpython[\d.]*[ \t]+(\S+)", code)
        self.assertGreater(len(commands), 5)
        self.assertEqual(set(commands), {"-I"})


if __name__ == "__main__":
    unittest.main()
