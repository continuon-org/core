"""Tests of tools/packages: the packages must work outside this repository."""

import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools/packages"))
import build_packages  # noqa: E402


class Packages(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.out = Path(folder.name)
        build_packages.build(cls.out, "c0ffee")

    def continuon(self, *args, stdin=""):
        code = "import sys; from continuon.cli import main; sys.exit(main())"
        return subprocess.run([sys.executable, "-c", code, *args], cwd=self.out / "python", input=stdin,
                              capture_output=True, text=True, timeout=60)

    def test_every_claim_gets_the_same_answer_as_in_the_repository(self):
        names = json.loads(self.continuon("claims", "--json").stdout)["names"]
        self.assertIn("supply-cap", names)
        for name in names:
            here = subprocess.run([sys.executable, ROOT / "tools/claim-check/claim_check.py", name],
                                  capture_output=True, text=True, timeout=60)
            packaged = self.continuon("claims", name)
            self.assertEqual((packaged.returncode, packaged.stdout), (0, here.stdout), name)
            self.assertIn("c0ffee", packaged.stderr)

    def test_every_theorem_gets_the_same_answer_as_in_the_repository(self):
        sys.path.insert(0, str(ROOT / "tools/claim-check"))
        from claim_check import Checker
        repo = self.out / "python/continuon/repo"
        here, packaged = Checker(), Checker(repo, repo / "tools/claim-check/claims.json")
        self.assertGreater(len(here.theorems), 300)
        for name in here.theorem_names:
            self.assertEqual(packaged.check(name), here.check(name), name)

    def tool_description(self):
        call = {"jsonrpc": "2.0", "id": 1, "method": "tools/list",
                "params": {"_meta": {"io.modelcontextprotocol/protocolVersion": "2026-07-28"}}}
        return json.loads(self.continuon("mcp", stdin=json.dumps(call) + "\n").stdout)["result"]["tools"][0]["description"]

    def test_mcp_server_answers_and_names_its_commit(self):
        meta = {"_meta": {"io.modelcontextprotocol/protocolVersion": "2026-07-28"}}
        calls = [{"method": "tools/list", "params": meta},
                 {"method": "tools/call", "params": {**meta, "name": "check_claim", "arguments": {"claim": "supply-cap"}}}]
        lines = "".join(json.dumps({"jsonrpc": "2.0", "id": i, **c}) + "\n" for i, c in enumerate(calls))
        tools, answer = (json.loads(line)["result"] for line in self.continuon("mcp", stdin=lines).stdout.splitlines())
        self.assertIn("c0ffee", tools["tools"][0]["description"])
        self.assertFalse(answer["isError"])
        self.assertIn("proved for a Lean model", answer["content"][0]["text"])

    def test_wrong_use_is_refused(self):
        self.assertEqual(self.continuon("publish").returncode, 2)
        self.assertEqual(self.continuon("claims", "22 million cap").returncode, 3)
        # An answer from another folder would carry the commit of this package.
        for option in (["--root", str(ROOT)], [f"--root={ROOT}"], ["--roo", str(ROOT)]):
            self.assertEqual(self.continuon("claims", *option).returncode, 2)

    def test_installed_texts_name_the_project(self):
        texts = [self.continuon("claims", "--help").stdout, self.tool_description()]
        for text in texts:
            self.assertIn("ontinuon", text)
            self.assertNotRegex(text, "this (project|repository)")

    def test_both_packages_have_readme_licences_and_names(self):
        for folder, manifest in (("rust", "Cargo.toml"), ("python", "pyproject.toml")):
            readme = (self.out / folder / "README.md").read_text(encoding="utf-8")
            self.assertIn("https://continuon.org", readme, folder)
            for name in ("README.md", "LICENSE-MIT", "LICENSE-APACHE"):
                self.assertTrue((self.out / folder / name).read_text(encoding="utf-8").strip(), name)
            package = tomllib.loads((self.out / folder / manifest).read_text(encoding="utf-8"))
            package = package.get("package") or package["project"]
            self.assertEqual((package["name"], package["license"], package["readme"]),
                             ("continuon", "MIT OR Apache-2.0", "README.md"))
            self.assertIn("post-quantum", package["keywords"])
            self.assertIn("slh-dsa", package["keywords"])
        cargo_pkg = tomllib.loads((self.out / "rust/Cargo.toml").read_text(encoding="utf-8"))["package"]
        self.assertEqual(cargo_pkg["homepage"], "https://continuon.org")
        self.assertLessEqual(len(cargo_pkg["keywords"]), 5)
        self.assertTrue(all(len(k) <= 20 for k in cargo_pkg["keywords"]))
        self.assertEqual(package["urls"]["Homepage"], "https://continuon.org")
        self.assertEqual(package["license-files"], ["LICENSE-*"])
        self.assertEqual(package["scripts"], {"continuon": "continuon.cli:main"})
        # Another build backend needs a licence check first: hatchling brings in pathspec (MPL-2.0).
        project = tomllib.loads((self.out / "python/pyproject.toml").read_text(encoding="utf-8"))
        self.assertEqual(project["build-system"]["requires"], ["flit_core >=3.12,<4"])

    def test_uncommitted_changes_are_refused(self):
        target = self.out / "refused"
        with mock.patch.object(build_packages, "git", return_value=" M README.md"), \
                mock.patch.object(sys, "argv", ["build_packages.py", str(target)]), \
                contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(build_packages.main(), 1)
        self.assertFalse(target.exists())

    def test_rust_package_leaves_out_files_that_git_does_not_list(self):
        real = build_packages.git
        listed = lambda *args: real(*args) if "-z" in args else "crates/core-types/src/lib.rs"  # noqa: E731
        with mock.patch.object(build_packages, "git", side_effect=listed), \
                mock.patch.object(build_packages, "files_read", return_value=[]):
            build_packages.build(self.out / "listed", "c0ffee")
        self.assertEqual([p.name for p in (self.out / "listed/rust/src").iterdir()], ["lib.rs"])

    def test_no_file_from_outside_the_repository_gets_into_a_package(self):
        for number, name in enumerate((".git/config", "../.ssh/id_ed25519", "scripts/../../secret", "/etc/hostname",
                                       ".claude/skills/verify-before-pr")):
            with self.subTest(name), mock.patch.object(build_packages, "files_read", return_value=[name]):
                with self.assertRaises(ValueError):
                    build_packages.build(self.out / f"outside{number}", "c0ffee")

    def test_rust_package_is_the_core_types_source_without_dependencies(self):
        source = ROOT / "crates/core-types/src"
        for path in source.rglob("*.rs"):
            self.assertEqual((self.out / "rust/src" / path.relative_to(source)).read_bytes(), path.read_bytes())
        self.assertIn('commit = "c0ffee"', (self.out / "rust/Cargo.toml").read_text(encoding="utf-8"))
        self.assertNotIn("[dependencies]", (ROOT / "crates/core-types/Cargo.toml").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
