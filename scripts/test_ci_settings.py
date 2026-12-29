#!/usr/bin/env python3
"""The required checks of ci-gates.yml must take their settings from the workflow, not from other files."""

from __future__ import annotations

import json
import os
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
                     "a\nb/.cargo/config", "deny.exceptions.toml", ".deny.exceptions.toml", ".config/deny.exceptions.toml",
                     "target/a/Cargo.toml", "target"):
            with self.subTest(path):
                self.assertFalse(self.passes(path))

    def test_other_files_are_accepted(self) -> None:
        self.assertTrue(self.passes("scripts/release-toolchain.env", "lean/a/lean-toolchain", "crates/a/Cargo.toml",
                                    "scripts/test_unittest_helpers.py", "docs/rust-toolchain-notes.md", "docs/target/a.md", "targets.md"))

    def test_the_refusal_comes_before_any_code_of_the_pull_request(self) -> None:
        steps = job("docs-and-manifests")
        for step in (STEP, "python3 -I base/scripts/repo_lint.py --files pr",
                     "python3 -I base/scripts/check_dependency_zones.py --root pr\n"):
            self.assertLess(steps.index(step), steps.index("working-directory: pr"))


@unittest.skipUnless(all(map(shutil.which, ("git", "bash", "cargo", "jq"))), "needs git, bash, cargo and jq")
class CratesOutsideTheWorkspaceTests(unittest.TestCase):
    def passes(self, *paths: str) -> bool:
        body = job("g0-license-audit").split("would not see\n        run: |\n", 1)[1]
        script = textwrap.dedent(body.split("\n      - name:", 1)[0])
        crate = '[package]\nname = "a"\nversion = "0.1.0"\nedition = "2021"\n[lib]\npath = "lib.rs"\n'
        files = {"Cargo.toml": '[workspace]\nmembers = ["a"]\nresolver = "2"\n', "a/Cargo.toml": crate, "a/lib.rs": "",
                 "Cargo.lock": 'version = 4\n\n[[package]]\nname = "a"\nversion = "0.1.0"\n', **dict.fromkeys(paths, crate)}
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp).resolve() / "repo"
            for path, text in files.items():
                (repo / path).parent.mkdir(parents=True, exist_ok=True)
                (repo / path).write_text(text, encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            subprocess.run(["git", "add", "-A"], cwd=repo, check=True)
            done = subprocess.run(["bash", "-c", script], cwd=repo, capture_output=True, text=True,
                                  env={**os.environ, "RUNNER_TEMP": tmp})
        self.assertEqual(bool(done.returncode), "::error::Every Cargo.toml" in done.stdout, done.stderr)
        return done.returncode == 0

    def test_a_crate_outside_the_workspace_is_refused(self) -> None:
        self.assertTrue(self.passes())
        for path in ("b/Cargo.toml", "a/b/Cargo.toml", "tools/x/cargo.toml", "\u00e9/Cargo.toml"):
            with self.subTest(path):
                self.assertFalse(self.passes(path))


@unittest.skipUnless(all(map(shutil.which, ("bash", "cargo", "jq"))), "needs bash, cargo and jq")
class RustTestTests(unittest.TestCase):
    """Runs a step on a workspace of two crates: a, with a library and the test tests/t.rs, and b."""

    PACKAGE = '[package]\nname = "{}"\nversion = "0.1.0"\nedition = "2021"\n'

    def run_step(self, job_name: str, step: str, files: dict[str, str], **settings: str) -> subprocess.CompletedProcess[str]:
        body = job(job_name).split(f"      - name: {step}\n", 1)[1].split("        run: |\n", 1)[1]
        script = textwrap.dedent(body.split("\n      - name:", 1)[0])
        files = {"Cargo.toml": '[workspace]\nmembers = ["a", "b"]\nresolver = "2"\n',
                 "a/Cargo.toml": self.PACKAGE.format("a"), "a/src/lib.rs": "pub fn f(n: u8) -> u8 { n + 1 }",
                 "a/tests/t.rs": "#[test]\nfn one() { assert_eq!(a::f(1), 2) }\n#[test]\nfn two() { assert_eq!(a::f(2), 3) }\n",
                 "b/Cargo.toml": self.PACKAGE.format("b"), "b/src/lib.rs": "", **files}
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp).resolve() / "repo"
            for path, text in files.items():
                (repo / path).parent.mkdir(parents=True, exist_ok=True)
                (repo / path).write_text(text, encoding="utf-8")
            env = {**os.environ, "RUNNER_TEMP": tmp, "CARGO_TARGET_DIR": f"{tmp}/target", "CARGO_TERM_COLOR": "never", **settings}
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=repo, env=env, check=True, capture_output=True)
            return subprocess.run(["bash", "-c", script], cwd=repo, env=env, capture_output=True, text=True)

    def test_each_test_program_must_report_a_result(self) -> None:
        def tests(profile: str = "debug", **files: str) -> subprocess.CompletedProcess[str]:
            return self.run_step("g3-workspace", "Run cargo test --workspace (one profile)", files, PROFILE=profile)

        for profile in ("debug", "release"):
            good = tests(profile)
            self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        for code, lib in (("stops early", "pub fn f(n: u8) -> u8 { if n == 2 { std::process::exit(0) } n + 1 }"),
                          ("stops early in release", "pub fn f(n: u8) -> u8 { if n == 2 && !cfg!(debug_assertions) "
                                                     "{ std::process::exit(0) } n + 1 }")):
            with self.subTest(code):
                done = tests("release" if code == "stops early in release" else "debug", **{"a/src/lib.rs": lib})
                self.assertEqual(done.returncode, 1, done.stdout)
                self.assertIn("::error::5 test programs started and 4 reported a result", done.stdout)
        # With one thread the name of a test comes first, without a line end, and Cargo's next line follows it.
        done = self.run_step("g3-workspace", "Run cargo test --workspace (one profile)",
                             {"a/src/lib.rs": "pub fn f(_: u8) -> u8 { std::process::exit(0) }"}, RUST_TEST_THREADS="1", PROFILE="debug")
        self.assertIn("::error::5 test programs started and 4 reported a result", done.stdout)
        # A compiler warning that quotes such a line starts no test.
        quoting = tests(**{"a/src/lib.rs": "pub fn f(n: u8) -> u8 {\n    let x = 1; //     Running tests/t.rs (a)\n    n + 1\n}"})
        self.assertIn("     Running tests/t.rs (a)", quoting.stdout)
        self.assertEqual(quoting.returncode, 0, quoting.stdout)
        # And it reports no result.
        quoting = tests(**{"a/src/lib.rs": "pub fn f(n: u8) -> u8 {\n    let x = 1; // test result: ok. 1 passed; 0 failed\n"
                                           "    if n == 2 { std::process::exit(0) }\n    n + 1\n}"})
        self.assertIn("::error::5 test programs started and 4 reported a result", quoting.stdout)
        for profile in ("debug", "release"):
            failing = tests(profile, **{"a/src/lib.rs": "pub fn f(n: u8) -> u8 { n }"})
            self.assertNotEqual(failing.returncode, 0)

    def test_crates_whose_tests_would_not_run_are_refused(self) -> None:
        def refused(**files: str) -> str:
            done = self.run_step("g0-license-audit", "Refuse a crate whose tests Cargo would not run as written", files)
            self.assertEqual(done.returncode, 1 if done.stdout else 0, done.stderr)
            return done.stdout

        package, a = self.PACKAGE, self.PACKAGE.format("a")
        self.assertEqual(refused(**{"a/Cargo.toml": a + '[dev-dependencies]\nb = { path = "../b" }\n',
                                    "a/tests/test.rs": "", "a/src/bin/test.rs": "fn main() {}"}), "")
        for case, wanted, files in (
            ("renamed", "a dependency called test", {"a/Cargo.toml": a + '[dev-dependencies]\ntest = { path = "../b", package = "b" }\n'}),
            ("one system", "a dependency called test",
             {"a/Cargo.toml": a + "[target.'cfg(windows)'.dev-dependencies]\ntest = { path = \"../b\", package = \"b\" }\n"}),
            ("optional", "a dependency called test",
             {"a/Cargo.toml": a + '[dependencies]\ntest = { path = "../b", package = "b", optional = true }\n'}),
            ("library", "a library called test", {"b/Cargo.toml": package.format("b") + '[lib]\nname = "test"\n'}),
            ("build script", "a build script or procedural macro", {"a/build.rs": "fn main() {}"}),
            ("build script of another name", "a build script or procedural macro",
             {"a/Cargo.toml": a + 'build = "src/x.rs"\n', "a/src/x.rs": "fn main() {}"}),
            ("macro", "a build script or procedural macro", {"b/Cargo.toml": package.format("b") + "[lib]\nproc-macro = true\n"}),
            ("package", "edition 2015", {"a/Cargo.toml": a.replace("2021", "2015")}),
            ("no edition", "edition 2015", {"a/Cargo.toml": a.replace('edition = "2021"\n', "")}),
            ("package with other targets", "edition 2015",
             {"a/Cargo.toml": a.replace("2021", "2015") + '[lib]\nedition = "2021"\n[[test]]\nname = "t"\nedition = "2021"\n'}),
            ("target", "edition 2015", {"a/Cargo.toml": a + '[[test]]\nname = "t"\nedition = "2015"\n'}),
        ):
            with self.subTest(case):
                self.assertIn(wanted, refused(**files))


class WorkflowTests(unittest.TestCase):
    def test_the_rust_tests_name_their_toolchain(self) -> None:
        for name in ("g3-permanent-tests", "g3-workspace"):
            self.assertRegex(job(name), r"(?m)^    env:\n      RUSTUP_TOOLCHAIN: \S")

    def test_no_required_job_skips_its_work(self) -> None:
        for name in ("docs-and-manifests", "g0-license-audit", "g3-permanent-tests", "g3-workspace", "g1-spec-lock"):
            with self.subTest(name):
                self.assertNotRegex(job(name), r"(?m)^ +(- )?(if|continue-on-error):")

    def test_g3_requires_both_profiles_and_permanent_tests(self) -> None:
        workspace = job("g3-workspace")
        self.assertIn("    needs: g3-permanent-tests\n", workspace)
        self.assertIn("      fail-fast: false\n", workspace)
        self.assertIn("        profile: [debug, release]\n", workspace)
        gate = job("g3-rust-tests")
        self.assertIn('    name: "G3: Rust Workspace Tests"\n', gate)
        self.assertIn("    needs: [g3-permanent-tests, g3-workspace]\n", gate)
        self.assertIn("    if: ${{ !cancelled() }}\n", gate)
        self.assertNotIn("continue-on-error", gate)

    @unittest.skipUnless(shutil.which("bash") and shutil.which("jq"), "needs bash and jq")
    def test_g3_aggregate_requires_success(self) -> None:
        script = textwrap.dedent(job("g3-rust-tests").split("        run: |\n", 1)[1])

        def run(results: dict[str, str]) -> int:
            needs = {name: {"result": result} for name, result in results.items()}
            return subprocess.run(["bash", "-c", script], env={**os.environ, "NEEDS": json.dumps(needs)},
                                  capture_output=True, check=False).returncode

        good = {"g3-permanent-tests": "success", "g3-workspace": "success"}
        self.assertEqual(run(good), 0)
        for name in good:
            for bad in ("failure", "cancelled", "skipped", ""):
                with self.subTest(name=name, result=bad):
                    self.assertNotEqual(run({**good, name: bad}), 0)
        self.assertNotEqual(run({}), 0)
        for name in good:
            self.assertNotEqual(run({name: "success"}), 0)

    def test_the_licence_check_reads_optional_and_test_dependencies(self) -> None:
        self.assertIn("          arguments: --all-features\n", job("g0-license-audit"))
        self.assertIn("\n[licenses]\nversion = 2\ninclude-dev = true\n", "\n" + (REPO_ROOT / "deny.toml").read_text())

    def test_python_ignores_the_folder_it_starts_in(self) -> None:
        code = re.sub(r"(?m)^ *#.*", "", WORKFLOW)
        commands = re.findall(r"\bpython[\d.]*[ \t]+(\S+)", code)
        self.assertGreater(len(commands), 5)
        self.assertEqual(set(commands), {"-I"})


if __name__ == "__main__":
    unittest.main()
