#!/usr/bin/env python3
"""Runs the step of spec-lock.yml, with main's G1 step, against throwaway repositories."""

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

WORKFLOWS = Path(__file__).resolve().parents[1] / ".github/workflows"
TEXT = (WORKFLOWS / "spec-lock.yml").read_text(encoding="utf-8")
GATES = (WORKFLOWS / "ci-gates.yml").read_text(encoding="utf-8")
LABEL = "spec-lock-approved"

# Answers the list of open pull requests from a file, and writes down each status.
GH = """#!/usr/bin/env python3
import os, sys
if "/statuses/" in " ".join(sys.argv):
    assert os.environ["GH_TOKEN"] == "app"
    fields = dict(a.split("=", 1) for a in sys.argv if "=" in a and "?" not in a)
    if fields["state"] == os.environ.get("REFUSED"):
        sys.exit(1)
    print(sys.argv[2].rsplit("/", 1)[1], fields["state"], file=open(os.environ["STATUSES"], "a"))
elif "--jq" in sys.argv:
    assert "APP_TOKEN" not in os.environ and os.environ["GH_TOKEN"] == "job"
    print(os.environ["QUEUED_LABELS"])
else:
    assert os.environ["GH_TOKEN"] == "job"
    print(open(os.environ["PULLS"]).read())
"""


@unittest.skipUnless(os.environ.get("CI") or all(map(shutil.which, ("git", "bash", "jq", "yq"))),
                     "needs git, bash, jq and yq")
class SpecLockTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        (self.tmp / "bin").mkdir()
        gh = self.tmp / "bin/gh"
        gh.write_text(GH, encoding="utf-8")
        gh.chmod(0o755)
        self.env = {"PATH": f"{self.tmp / 'bin'}:{os.environ['PATH']}", "HOME": str(self.tmp), "RUNNER_TEMP": str(self.tmp),
                    "GIT_CONFIG_NOSYSTEM": "1", "GITHUB_REPOSITORY": "o/r", "RUN_URL": "u",
                    "GH_TOKEN": "job", "APP_TOKEN": "app", "STATUSES": str(self.tmp / "statuses"), "PULLS": str(self.tmp / "pulls")}
        self.origin = self.tmp / "origin"
        self.git(self.tmp, "init", "-q", "-b", "main", str(self.origin))
        self.git(self.origin, "config", "user.name", "t")
        self.git(self.origin, "config", "user.email", "t@example.invalid")
        self.base = self.commit({".github/workflows/ci-gates.yml": GATES, "README.md": "a"})
        self.git(self.tmp, "clone", "-q", str(self.origin), "main")
        self.git(self.origin, "checkout", "-q", "-b", "pr")

    def git(self, cwd: Path, *args: str) -> str:
        return subprocess.run(["git", *args], cwd=cwd, env=self.env, check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, files: dict[str, str]) -> str:
        for name, text in files.items():
            path = self.origin / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        self.git(self.origin, "add", "-A")
        self.git(self.origin, "commit", "-q", "-m", "x")
        return self.git(self.origin, "rev-parse", "HEAD")

    def judge(self, head: str, event: str = "pull_request", branch: str = "pr", labels: tuple[str, ...] = (),
              prs: int = 1) -> str:
        """The last status on the commit. The first must always be "pending"."""
        pull = {"head": {"sha": head}, "labels": [{"name": n} for n in labels]}
        Path(self.env["PULLS"]).write_text(json.dumps([pull] * prs + [{"head": {"sha": "0" * 40}, "labels": [{"name": LABEL}]}]))
        step = textwrap.dedent(TEXT.split("        run: |\n", 1)[1])
        Path(self.env["STATUSES"]).write_text("")
        done = subprocess.run(["bash", "-c", step], cwd=self.tmp / "main", capture_output=True, text=True, env={
            **self.env, "EVENT": event, "HEAD_SHA": head, "HEAD_BRANCH": branch, "QUEUED_LABELS": ",".join(labels)})
        posted = [line.split() for line in Path(self.env["STATUSES"]).read_text().splitlines()]
        self.assertEqual({sha for sha, _ in posted}, {head}, done.stderr)
        self.assertEqual(posted[0][1], "failure" if "REFUSED" in self.env else "pending")
        self.assertEqual(done.returncode == 0, posted[-1][1] == "success", done.stdout + done.stderr)
        return posted[-1][1]

    def test_pull_requests(self) -> None:
        self.assertEqual(self.judge(self.commit({"README.md": "b"})), "success")
        locked = self.commit({"CONSTITUTION.md": "b"})
        self.assertEqual(self.judge(locked), "failure")
        self.assertEqual(self.judge(locked, labels=(LABEL,)), "success")
        self.assertEqual(self.judge(locked, labels=(LABEL,), prs=2), "failure")
        self.assertEqual(self.judge(locked, labels=(LABEL,), prs=0), "failure")

    def test_main_decides_what_is_locked(self) -> None:
        for text in (re.sub(r"CONSTITUTION\.md\|.*", "nothing)", GATES), "name: empty\n"):
            with self.subTest(text[:12]):
                self.assertEqual(self.judge(self.commit({".github/workflows/ci-gates.yml": text})), "failure")

    def test_the_merge_queue(self) -> None:
        branch = f"gh-readonly-queue/main/pr-7-{self.base}"
        one = self.commit({"CONSTITUTION.md": "b"})
        self.assertEqual(self.judge(one, "merge_group", branch), "failure")
        self.assertEqual(self.judge(one, "merge_group", branch, labels=(LABEL,)), "success")
        self.assertEqual(self.judge(one, "merge_group", "pr", labels=(LABEL,)), "failure")
        two = self.commit({"README.md": "b"})
        self.assertEqual(self.judge(two, "merge_group", branch, labels=(LABEL,)), "failure")

    def test_a_step_that_cannot_be_read_is_a_failure(self) -> None:
        head = self.commit({"README.md": "b"})
        for text in ("jobs: {}\n", "jobs: {g1-spec-lock: {steps: [{run: echo another step}]}}\n"):
            with self.subTest(text):
                (self.tmp / "main/.github/workflows/ci-gates.yml").write_text(text)
                self.assertEqual(self.judge(head), "failure")

    def test_a_refused_first_status_is_a_failure(self) -> None:
        self.env["REFUSED"] = "pending"
        self.assertEqual(self.judge(self.commit({"README.md": "b"})), "failure")

    def test_an_unknown_commit_is_a_failure(self) -> None:
        self.assertEqual(self.judge("1" * 40), "failure")


class WorkflowTests(unittest.TestCase):
    def test_it_follows_ci_gates_and_runs_only_main(self) -> None:
        name = re.search(r"(?m)^name: (.+)$", GATES).group(1)
        self.assertIn(f'on:\n  workflow_run:\n    workflows: ["{name}"]\n    types: [requested]\n', TEXT)
        for line in ("    if: github.event.workflow_run.event == 'pull_request' || github.event.workflow_run.event == 'merge_group'\n",
                     "  group: spec-lock-${{ github.event.workflow_run.head_sha }}\n", "permissions: {}\n",
                     """-f context="G1: Spec-Lock (main's copy)" """, "pulls?state=open&base=main&",
                     "          APP_TOKEN: ${{ steps.app.outputs.token }}\n"):
            self.assertIn(line, TEXT)
        # The job's own token cannot post the status, and the app's token can do nothing else.
        self.assertRegex(TEXT, r"    permissions:\n      contents: read\n      pull-requests: read\n      id-token: write( #.*)?\n    steps:")
        self.assertRegex(TEXT, r"id: app\n        uses: actions/create-github-app-token@[0-9a-f]{40} # v\S+\n        with:\n"
                               r"          client-id: \S.*\n          permission-statuses: write\n\n")
        self.assertEqual(TEXT.count(" uses:"), 2)
        self.assertIn("ref: ${{ github.event.repository.default_branch }}", TEXT)
        self.assertNotIn("${{", TEXT.split("        run: |\n", 1)[1])


if __name__ == "__main__":
    unittest.main()
