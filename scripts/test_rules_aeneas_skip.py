#!/usr/bin/env python3
"""Runs the first two steps of rules-aeneas.yml in throwaway repos.

The job reports success when it skips, so a wrong skip would let an unproved change through. The step before
it looks at the names of all files.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
import textwrap
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = REPO_ROOT / ".github" / "workflows" / "rules-aeneas.yml"
LAKEFILE = REPO_ROOT / "verification" / "rules-aeneas" / "lakefile.lean"
CARGO = '[workspace]\nmembers = ["crates/core-types"]\npackage.edition = "2021"\n[profile.dev]\ndebug = 1\n'


def step_script(step: str) -> str:
    text = WORKFLOW.read_text(encoding="utf-8")
    block = re.search(rf"\n +id: {step}\n +run: \|\n(.*?)\n\n {{6}}(?=\S)", text, re.S)
    assert block, f"step {step} not found in rules-aeneas.yml"
    return textwrap.dedent(block.group(1)) + "\n"


@unittest.skipUnless(shutil.which("git") and shutil.which("bash"), "needs git and bash")
class Steps(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.repo = self.tmp / "repo"
        self.repo.mkdir()
        self.env = {
            "PATH": os.environ.get("PATH", ""), "HOME": str(self.tmp),
            "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.invalid",
            "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.invalid",
            "GIT_CONFIG_NOSYSTEM": "1", "GITHUB_OUTPUT": str(self.tmp / "output"),
            "RUNNER_TEMP": str(self.tmp),
        }
        self.git("init", "-q", "-b", "main")
        self.commit("Cargo.toml", CARGO)
        self.commit("README.md", "base")

    def git(self, *args: str) -> None:
        subprocess.run(["git", *args], cwd=self.repo, env=self.env, check=True, capture_output=True)

    def commit(self, path: str, text: str) -> None:
        file = self.repo / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text, encoding="utf-8")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", path)

    def proofs_run(self, event: str = "pull_request") -> bool:
        output = self.tmp / "output"
        output.write_text("", encoding="utf-8")
        subprocess.run(["bash", "-c", step_script("inputs")], cwd=self.repo, check=True,
                       env=dict(self.env, GITHUB_EVENT_NAME=event), capture_output=True)
        return {"changed=true\n": True, "changed=false\n": False}[output.read_text(encoding="utf-8")]

    def test_no_name_is_another_file_on_macos_or_windows(self) -> None:
        proved = "crates/core-types/src/emission.rs"
        plain = [proved, "crates/core-types/.cargo/config.toml", "crates/core-types/build.rs", "docs/a+b@2x-1.md"]
        for path in plain:
            self.commit(path, "text")
        for message, paths in {
            "are the same": ["crates/core-types/src/EMISSION.rs", "crates/Core-Types/src/new.rs", "crates/core-types/SRC"],
            # Windows drops a dot or space at the end. On macOS, the letter \u017f is an s.
            "has a character other than": [
                "crates/core-types/src/emission.rs.", "crates/core-types/src/emission.rs ",
                "crates/core-types/src/EMISSI~1.RS", "crates/core-types/src/emission.rs::$DATA",
                "crates\\core-types\\src\\emission.rs", "crates/core-types/src/emi\u017f\u017fion.rs"],
            "works like": ["crates/node/Build.rs", ".CARGO/config.toml", "Rust-Toolchain.toml", "docs/.GitAttributes",
                           "crates/cargo.toml"],
        }.items():
            for path in paths:
                with self.subTest(path=path):
                    self.assertEqual(self.names_step(), "")
                    self.commit(path, "text")
                    self.assertIn(message, self.names_step(status=1))
                    self.git("rm", "-q", "-r", "--", path)
                    self.git("commit", "-q", "-m", "remove")

    def names_step(self, status: int = 0) -> str:
        result = subprocess.run(["bash", "-c", step_script("names")], cwd=self.repo, env=self.env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertEqual(result.returncode, status, result.stdout)
        return result.stdout

    def test_every_input_runs_the_proofs(self) -> None:
        # Every folder that the Lake package takes locked specs from must be an input.
        specs = re.findall(r'from "\.\./\.\./([^"]+)"', LAKEFILE.read_text(encoding="utf-8"))
        self.assertTrue(specs)
        for path in [f"{s}/XSpec.lean" for s in specs] + [
            "crates/core-types/src/emission.rs", "crates/core-types/.cargo/config.toml",
            "crates/.cargo/config.toml", ".cargo/config.toml", "rust-toolchain.toml",
            ".gitattributes", "crates/.gitattributes", "verification/rules-aeneas/check.sh",
            "verification/rules-aeneas/RulesAeneas/Generated.lean",
            ".github/workflows/rules-aeneas.yml", "scripts/test_rules_aeneas_check.py",
            "scripts/release-toolchain.env", "scripts/repro_build.sh", "crates/Cargo.toml",
        ]:
            with self.subTest(path=path):
                self.commit(path, "changed")
                self.assertTrue(self.proofs_run())
                self.assertTrue(self.proofs_run("merge_group"))

    def test_build_settings_run_the_proofs(self) -> None:
        for old, new in [("2021", "2024"), ("debug = 1", "debug = true"), ("[profile", "[patch.x]\n[profile"),
                         ("members", "exclude"), ("[workspace]", "[workspace")]:
            with self.subTest(new=new):
                self.commit("Cargo.toml", CARGO.replace(old, new))
                self.assertTrue(self.proofs_run())
                self.commit("Cargo.toml", CARGO)
        self.git("rm", "-q", "Cargo.toml")
        self.git("commit", "-q", "-m", "rm")
        self.assertTrue(self.proofs_run())

    def test_other_crates_do_not_run_the_proofs(self) -> None:
        # A new crate or a new version of a dependency. Neither can reach core-types.
        self.commit("Cargo.toml", CARGO.replace("core-types", 'core-types", "crates/new'))
        self.assertFalse(self.proofs_run())
        self.commit("Cargo.lock", "changed")
        self.assertFalse(self.proofs_run())
        self.assertFalse(self.proofs_run("merge_group"))

    def test_a_link_to_a_cargo_config_runs_the_proofs(self) -> None:
        # Cargo follows the link, so this is a config for core-types. Git sees no .cargo folder.
        for link, target in [(".cargo", "docs"), ("crates/.cargo", "../docs")]:
            with self.subTest(link=link):
                self.commit("docs/config.toml", f"# {link}")
                self.assertFalse(self.proofs_run())
                (self.repo / link).parent.mkdir(exist_ok=True)
                (self.repo / link).symlink_to(target)
                self.git("add", "-A")
                self.git("commit", "-q", "-m", link)
                self.assertTrue(self.proofs_run())

    def test_a_submodule_with_a_cargo_config_runs_the_proofs(self) -> None:
        # With ignore = all, git diff does not show a submodule unless asked to.
        for path in [".cargo", "crates/.cargo"]:
            with self.subTest(path=path):
                self.commit(".gitmodules", f'[submodule "c"]\n\tpath = {path}\n\turl = x\n\tignore = all\n')
                self.git("update-index", "--add", "--cacheinfo", f"160000,{'1' * 40},{path}")
                self.git("commit", "-q", "-m", path)
                self.assertTrue(self.proofs_run())

    def test_other_changes_skip_unless_started_by_hand(self) -> None:
        self.commit("docs/x.md", "changed")
        self.assertFalse(self.proofs_run())
        self.assertFalse(self.proofs_run("merge_group"))
        self.assertTrue(self.proofs_run("workflow_dispatch"))

    def test_merge_commit_is_compared_with_main(self) -> None:
        # GitHub checks out the pull request merged into main: only its own changes count, but all
        # of its commits do.
        self.git("checkout", "-q", "-b", "pr")
        self.commit("crates/core-types/src/lib.rs", "changed")
        self.commit("docs/x.md", "changed")
        self.git("checkout", "-q", "main")
        self.commit("docs/y.md", "main moves")
        self.git("merge", "-q", "--no-ff", "-m", "merge", "pr")
        self.assertTrue(self.proofs_run())

    def test_changes_on_main_do_not_count(self) -> None:
        self.git("checkout", "-q", "-b", "pr")
        self.commit("docs/x.md", "changed")
        self.git("checkout", "-q", "main")
        self.commit("crates/core-types/src/lib.rs", "main moves")
        self.git("merge", "-q", "--no-ff", "-m", "merge", "pr")
        self.assertFalse(self.proofs_run())

    def test_missing_parent_runs_the_proofs(self) -> None:
        # As in a checkout that is too shallow.
        self.git("checkout", "-q", "--orphan", "new")
        self.git("commit", "-q", "-m", "no parent")
        self.assertTrue(self.proofs_run())


if __name__ == "__main__":
    unittest.main()
