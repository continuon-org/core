"""Tests of scripts/release_build.sh with stand-ins for the two scripts that it runs."""
import hashlib
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "release_build.sh"
PROGRAMS = ["continuon-node", "continuon-pool", "continuon-wallet", "continuon-wallet-online"]
# Writes a program and reports it as the real one does.
BUILD = """#!/usr/bin/env bash
set -e
echo "program $2" >"$3/$2"
echo "commit:    $(git -C "$(dirname "$0")" rev-parse HEAD)"
echo "build a:   $(sha256sum <"$3/$2" | cut -d' ' -f1)"
echo "identical"
"""
LICENCES = "import sys, pathlib\nout = pathlib.Path(sys.argv[1])\n(out / 'LICENSES.txt').write_text('text')\n"
COMMIT = "git -c user.name=x -c user.email=x commit -q --allow-empty -m more\n"


class ReleaseBuild(unittest.TestCase):
    def build(self, build: str = BUILD, licences: str = LICENCES, before: str = "true") -> "tuple[subprocess.CompletedProcess, Path]":
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        repo, out = Path(tmp.name, "repo"), Path(tmp.name, "out")
        (repo / "scripts").mkdir(parents=True)
        shutil.copy(SCRIPT, repo / "scripts")
        (repo / "scripts/repro_build.sh").write_text(build)
        (repo / "scripts/repro_build.sh").chmod(0o755)
        (repo / "scripts/release_licences.py").write_text(licences)
        for command in "git init -q", "git add .", COMMIT, before:
            subprocess.run(command, shell=True, cwd=repo, check=True)
        return subprocess.run(["bash", "scripts/release_build.sh", str(out)], cwd=repo, capture_output=True, text=True), out

    def refused(self, why: str, **scripts: str) -> None:
        result, out = self.build(**scripts)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn(why, result.stderr)
        self.assertFalse((out / "SHA256SUMS").exists())

    def test_a_good_build(self) -> None:
        result, out = self.build()
        self.assertEqual(result.returncode, 0, result.stderr)
        want = {name: f"program {name}\n".encode() for name in PROGRAMS} | {"LICENSES.txt": b"text"}
        lines = [f"{hashlib.sha256(want[name]).hexdigest()}  {name}\n" for name in sorted(want)]
        self.assertEqual((out / "SHA256SUMS").read_text(), "".join(lines))

    def test_a_program_changed_after_the_comparison(self) -> None:
        for change in "write_text('other')", "unlink()":
            with self.subTest(change=change):
                self.refused("not the one that was compared", licences=LICENCES + f"(out / 'continuon-wallet').{change}\n")

    def test_a_failed_build(self) -> None:
        self.refused("no comparison of continuon-wallet-online", build=BUILD + "[ $1 != wallet-online ]\n")
        self.refused("not the one that was compared", build=BUILD.replace('"build a: ', '"nothing: '))

    def test_a_commit_or_a_change_during_the_build(self) -> None:
        self.refused("the commit changed", build=BUILD + f"[ $1 != node-cli ] || {COMMIT}")

    def test_the_licences_come_from_the_commit(self) -> None:
        # Each of these changes is one that `git status` does not show.
        hide = "git update-index --assume-unchanged {0} && echo 'raise SystemExit(1)' >>{0}"
        result, out = self.build(before=hide.format("scripts/release_licences.py"))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.refused("release_build.sh differs", before=hide.format("scripts/release_build.sh"))
        self.refused("git changed the source", before="echo 'release_licences.py export-subst' >.git/info/attributes",
                     licences=LICENCES + "# $Format:%H$\n")

    def test_the_licences_get_a_cargo_home_of_their_own(self) -> None:
        result, out = self.build(licences="import os, pathlib, sys\nhome = pathlib.Path(os.environ['CARGO_HOME'])\n"
                                 "pathlib.Path(sys.argv[1], 'LICENSES.txt').write_text(f'{home}\\n{[*home.iterdir()]}')\n")
        self.assertEqual(result.returncode, 0, result.stderr)
        home, content = (out / "LICENSES.txt").read_text().splitlines()
        self.assertEqual(content, "[]")
        self.assertFalse(Path(home).exists())  # removed at the end


if __name__ == "__main__":
    unittest.main()
