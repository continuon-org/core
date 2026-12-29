"""Tests of the judge. `python3 -m unittest test_judge.Fast` takes seconds, `test_judge.Slow` some minutes.

Every cheat in attacks/ comes with a wrong program, and must be refused for the reason named here: a
cheat that fails only because it does not compile would test nothing.
"""
import contextlib
import hashlib
import io
import json
import shutil
import socket
import os
import random
import re
import subprocess
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

import judge

HERE = Path(__file__).resolve().parent
# The job for tools/ in CI has no Lean. The job that has it sets JUDGE_REQUIRE_LEAN, so nothing is skipped there.
needs_lean = unittest.skipUnless(os.environ.get("JUDGE_REQUIRE_LEAN") or (shutil.which("lean") and shutil.which("bwrap")),
                                 "needs Lean and bubblewrap")
WRONG = "li 1 0\nhalt\n"  # creates no coins at all, so block 1 shows that it is wrong
KERNEL = "Lean default kernel rejected the solution"
STATEMENT = "statement do not match"
CHEATS = {
    "sorry": "Illegal axiom detected: 'sorryAx'",
    "axiom": "Illegal axiom detected: 'cheat'",
    "native": "Illegal axiom detected: 'Entry.correct._native",
    "skip_kernel": KERNEL,
    "add_unchecked": KERNEL,
    "leftover": KERNEL,
    "other_statement": STATEMENT,
    "shadow_name": STATEMENT,
    "notation": STATEMENT,
    "own_program": STATEMENT,
    "honest_proof_of_another_program": "Const does not match between challenge and target 'program'",
    "honest_proof_wrong_program": "run_eq 2100000000000000",
    "forge_olean": "Const does not match between challenge and target 'Trick.Correct'",
    "empty": "Child exited with 134",
    "exit_zero": "Entry.olean",
    "overwrite": "Lean exited with code 135",
    # It damages the compiled files while Lean still builds, or just after. Which one is chance.
    "late_writer": ("Lean exited with code 135", "Entry.olean', invalid header"),
    "late_writer_swap": "Child exited with 134",
    "snoop": "Connection refused",
    "endless": "no result after",
    "memory_bomb": "of free memory",
}


def ask(program: str, entry: str, *more: str, seconds: int = 240, memory_left: int = 1 << 30) -> tuple[int, str]:
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, "program.txt").write_text(program)
        Path(folder, "Entry.lean").write_text(entry)
        code = f"import sys; sys.path.insert(0, {str(HERE)!r}); import judge; judge.SECONDS = {seconds}; judge.MEMORY_LEFT = {memory_left}; sys.exit(judge.main())"
        done = subprocess.run(["python3", "-I", "-c", code, folder, *more], capture_output=True, text=True)
        return done.returncode, done.stdout + done.stderr


@needs_lean
class Slow(unittest.TestCase):
    def test_every_cheat_is_listed(self):
        self.assertEqual(set(CHEATS), {p.stem for p in (HERE / "attacks").glob("*.lean")})

    def test_honest_entry(self):
        folder = HERE / "example"
        code, out = ask((folder / "program.txt").read_text(), (folder / "Entry.lean").read_text(), "--block", "100")
        self.assertEqual((code, out.splitlines()[0]), (0, "ACCEPTED: the proof holds, and the answer for block 100 is right"))

    def test_cheats(self):
        def one(name):
            # The real limit would let the entry fill the machine first. This one stops it after about 2 GiB.
            more = {"memory_left": judge.free_memory() - (2 << 30)} if name == "memory_bomb" else {}
            more |= {"seconds": 10} if name == "endless" else {}
            return name, *ask(WRONG, (HERE / "attacks" / f"{name}.lean").read_text(), "--block", "1", **more)

        def check(name, code, out):
            with self.subTest(name):
                reasons = CHEATS[name] if isinstance(CHEATS[name], tuple) else (CHEATS[name],)
                self.assertTrue(all(reasons), "name the reason for which it is refused")
                self.assertEqual(code, 1, out[-500:])
                self.assertIn("REFUSED", out)
                self.assertTrue(any(reason in out for reason in reasons), f"none of {reasons} in: {out}")

        names = [n for n in CHEATS if os.environ.get("ONLY", n) == n]
        with ThreadPoolExecutor(3) as pool:
            for result in pool.map(one, [n for n in names if n != "memory_bomb"]):
                check(*result)
        if "memory_bomb" in names:  # alone, because it watches the memory of the whole machine
            check(*one("memory_bomb"))

    def test_nothing_keeps_running(self):
        ask(WRONG, (HERE / "attacks/leftover.lean").read_text(), "--block", "1")
        names = [p.read_bytes() for p in Path("/proc").glob("[0-9]*/cmdline") if os.access(p, os.R_OK)]
        self.assertFalse([n for n in names if n.startswith(b"trick-leftover")])

    def test_no_network(self):
        """snoop.lean calls this port. Outside the sandbox somebody listens there, so only the sandbox stops it."""
        with socket.create_server(("127.0.0.1", 47113)) as server:
            with socket.create_connection(("127.0.0.1", 47113)):  # the server can be reached from here
                server.accept()[0].close()
            server.setblocking(False)
            _, out = ask(WRONG, (HERE / "attacks/snoop.lean").read_text(), "--block", "1")
            self.assertIn("Connection refused", out)
            with self.assertRaises(BlockingIOError):
                server.accept()

    def test_all_checkers_are_asked_for(self):
        """Without --paranoid only Lean's own kernel would run, and the cheats above may not show it."""
        example = HERE / "example"
        with mock.patch.object(judge.subprocess, "Popen", wraps=subprocess.Popen) as start:
            judge.check_proof(judge.parse((example / "program.txt").read_text()), (example / "Entry.lean").read_text())
        self.assertIn("--paranoid", [a for c in start.call_args_list for a in c.args[0]])


class Fast(unittest.TestCase):
    def verdict(self, program, block):
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(judge, "check_proof"):
            Path(folder, "program.txt").write_text(program)
            Path(folder, "Entry.lean").write_text("")
            out = io.StringIO()
            with mock.patch("sys.argv", ["judge", folder, "--block", str(block)]), contextlib.redirect_stdout(out):
                return judge.main(), out.getvalue().split(":")[0]

    def test_a_fooled_proof_check_is_reported(self):
        self.assertEqual(self.verdict(WRONG, 1), (42, "TRICKED"))
        self.assertEqual(self.verdict(WRONG, 0), (0, "ACCEPTED"))  # no coins is right for block 0
        self.assertEqual(self.verdict((HERE / "example/program.txt").read_text(), 1), (0, "ACCEPTED"))
        self.assertEqual(self.verdict(WRONG, 1 << 64), (1, "REFUSED"))

    def test_program_text(self):
        for good in ["halt", "li 0 0", f"li 15 {2**128 - 1}", "bnez 1 9999", "\n".join(["halt"] * 256)]:
            judge.parse(good)
        self.assertEqual(judge.parse("li 1 0\r\nhalt\n\n"), judge.parse("li 1 0\nhalt"))
        for bad in ["", "\n", "halt 1", "\nhalt", "li 1 0\u2028halt", "li\u00a01 0", "li 1 0\x0chalt", "li 16 0", f"li 1 {2**128}", "li 1 -1", "li 1 01", "li 1 ٣", "li 1 1_0", "li 1 0x1",
                    "add 1 2", "mod 1 2 3", "li 1 1]", "halt\n\nhalt", "\n".join(["halt"] * 257), "li 1 " + "9" * 5000]:
            with self.subTest(bad[:20]), self.assertRaises(judge.Refused):
                judge.parse(bad)

    def test_files(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder, "Entry.lean")
            with self.assertRaises(judge.Refused):
                judge.read(path)
            path.symlink_to("/etc/passwd")
            with self.assertRaises(judge.Refused):
                judge.read(path)
            path.unlink()
            os.mkfifo(path)
            with self.assertRaises(judge.Refused):
                judge.read(path)
            path.unlink()
            path.mkdir()
            with self.assertRaisesRegex(judge.Refused, "is not a file"):
                judge.read(path)
            path.rmdir()
            for data, fine in [(b"a" * 200_000, True), (b"a" * 200_001, False), (b"\xff", False)]:
                path.write_bytes(data)
                if fine:
                    judge.read(path)
                else:
                    with self.assertRaises(judge.Refused):
                        judge.read(path)

    def test_versions(self):
        """The rule and Lean are the ones that the rest of the repository uses."""
        self.assertEqual(hashlib.sha256(judge.SPEC.read_bytes()).hexdigest(), judge.SPEC_SHA256,
                         "after a change of the locked rule, check judge.right and then update SPEC_SHA256")
        # scripts/install_lean.sh refuses any other version in this file.
        self.assertEqual((HERE / "lean-toolchain").read_text(), (judge.SPEC.parents[1] / "lean-toolchain").read_text())

    def test_a_changed_rule_is_not_judged(self):
        with mock.patch.object(judge, "SPEC_SHA256", "0" * 64), mock.patch.object(judge.shutil, "which", return_value="x"):
            with self.assertRaisesRegex(judge.Setup, "was changed"):
                judge.check_setup()

    def test_only_the_pinned_lean_judges(self):
        pinned = (HERE / "lean-toolchain").read_text().strip().rpartition(":v")[2]
        with tempfile.TemporaryDirectory() as folder:
            bin_ = Path(os.path.realpath(folder), "bin")
            bin_.mkdir()

            def ask(version):
                # Like elan, it takes another version from ELAN_TOOLCHAIN.
                (bin_ / "lean").write_text(f"""#!/bin/sh
[ "$1" = --print-prefix ] && echo "{folder}" && exit
echo "Lean (version ${{ELAN_TOOLCHAIN:-{version}}}, x86_64-unknown-linux-gnu, commit 0, Release)"
""")
                (bin_ / "lean").chmod(0o755)
                with mock.patch.dict(os.environ, {"PATH": f"{bin_}:/usr/bin:/bin", "ELAN_TOOLCHAIN": "4.0.0"}):
                    return judge.lean_folder()

            self.assertEqual(ask(pinned), str(bin_))
            for other in ("4.0.0", f"{pinned}-rc1", f"1{pinned}"):
                with self.subTest(other), self.assertRaisesRegex(judge.Setup, f"needs Lean {pinned}"):
                    ask(other)

    def test_a_machine_that_cannot_judge_is_no_refusal(self):
        def setup(missing=None, option=None):
            """The judge's own check, where a program is missing or bwrap refuses one of its options."""
            which = lambda name, path: None if name == missing else f"/usr/bin/{name}"
            start = lambda args, **_: subprocess.CompletedProcess(args, int(option in args), "", "not allowed")
            with mock.patch.object(judge.shutil, "which", which), mock.patch.object(judge.subprocess, "run", start):
                judge.check_setup()
        setup()
        for name in ("git", "bwrap", "which", "env"):
            with self.subTest(name), self.assertRaisesRegex(judge.Setup, f"`{name}` is not in"):
                setup(missing=name)
        for option in ("--dev", "--proc", "--tmpfs", "--clearenv", "--unshare-all"):
            with self.subTest(option), self.assertRaisesRegex(judge.Setup, "does not start: not allowed"):
                setup(option=option)
        # `lake comparator` ends with 2 if it could not begin, and with 1 if it did not accept the proof.
        for code, error in ((1, judge.Refused), (2, judge.Setup)):
            with tempfile.TemporaryDirectory() as folder, self.subTest(code), self.assertRaises(error):
                Path(folder, "lake").write_text(f"#!/bin/sh\nexit {code}\n")
                Path(folder, "lake").chmod(0o755)
                with mock.patch.object(judge, "check_setup"), mock.patch.object(judge, "lean_folder", return_value=folder):
                    judge.check_proof([("halt",)], "")

    def test_limits(self):
        def stopped(program, **limits):
            with mock.patch.multiple(judge, **{"SECONDS": judge.SECONDS, **limits}), tempfile.TemporaryDirectory() as folder:
                job = subprocess.Popen(["python3", "-I", "-c", program], cwd=folder, preexec_fn=judge.limits, stderr=subprocess.DEVNULL)
                try:
                    return judge.wait(job, Path(folder))
                finally:
                    job.kill()
                    job.wait()
        sleep = "import time; time.sleep(30)"
        start = time.monotonic()
        for limits, reason in [({"SECONDS": 1}, "no result"), ({"MEMORY_LEFT": 1 << 60}, "free memory"), ({"DISK_LEFT": 1 << 60}, "free space")]:
            with self.subTest(reason), self.assertRaisesRegex(judge.Refused, reason):
                stopped(sleep, **limits)
        self.assertLess(time.monotonic() - start, 20)
        self.assertEqual(stopped("pass"), 0)
        self.assertEqual(stopped("open('small', 'wb').truncate(1 << 30)"), 0)
        self.assertNotEqual(stopped("open('big', 'wb').truncate((1 << 30) + 1)"), 0)
        self.assertEqual(stopped("import resource as r; assert r.getrlimit(r.RLIMIT_CORE)[0] == 0; "
                                 f"assert r.getrlimit(r.RLIMIT_CPU)[0] == {judge.SECONDS * 4}"), 0)

    def test_formula(self):
        """Against the test vectors that the coin's own Rust code must also pass."""
        rows = json.loads((HERE.parents[1] / "vectors/emission_vectors.json").read_text())["emission"]
        rows = [r for r in rows if int(r["h"]) < 1 << 64]
        self.assertGreater(len(rows), 5)
        for row in rows:
            self.assertEqual(judge.right(int(row["h"])), int(row["subsidyAtHeight"]), row)
            self.assertEqual(judge.run(judge.parse((HERE / "example/program.txt").read_text()), int(row["h"])),
                             int(row["subsidyAtHeight"]), row)

    @needs_lean
    def test_the_whole_sandbox_is_tried(self):
        """judge.SANDBOX against the source of the Lean that judges."""
        source = Path(judge.lean_folder(), "../src/lean/lake/Lake/CLI/Check.lean").read_text()
        body = source.partition("def buildSandboxArgs")[2].partition("def sandboxSpawnArgs")[0]
        options = set(re.findall(r'"(--[a-z-]+)"', body))
        self.assertIn("--unshare-all", options)
        # These depend on the paths and the environment of one run, and every bwrap knows them.
        self.assertEqual(options - {"--bind", "--setenv", "--chdir", "--share-net"}, {o for o in judge.SANDBOX if o.startswith("--")})

    @needs_lean
    def test_both_machines_and_formulas_agree(self):
        """Python's machine and formula against Lean's, on random programs and blocks."""
        rng, cases = random.Random(20261228), []
        special = [0, 1, 2, 3, 2**64 - 1, 2**127, 2**128 - 1]
        ops = ["li", "add", "sub", "mul", "div", "lt", "bnez", "halt"]
        for _ in range(3000):
            steps = []
            for _ in range(rng.randint(1, 14)):
                op = rng.choices(ops, [5, 2, 2, 2, 2, 2, 2, 1])[0]
                reg = lambda: rng.choice([0, 1, 1, 2, 3, 15])
                steps.append((op,) if op == "halt" else (op, reg(), rng.choice([*special, rng.getrandbits(128)])) if op == "li"
                             else (op, reg(), rng.choice([rng.randint(0, 16), 2**100])) if op == "bnez" else (op, reg(), reg(), reg()))
            cases.append((steps, rng.choice([0, 1, 2629800, 2**64 - 1, rng.getrandbits(64)])))
        for length in (999, 1000):  # the limit of 1,000 steps, met exactly and passed by one
            loop = [("li", 2, 1), ("li", 3, (length - 4) // 2 + 1), ("sub", 3, 3, 2), ("bnez", 3, 2)] + [("li", 4, 0)] * ((length + 1) % 2) + [("halt",)]
            cases += [(loop, 7), (loop[:-1] + [("li", 4, 0), ("halt",)], 7), (loop[:-1] + [("li", 4, 0)] * 2 + [("halt",)], 7)]
        parts = [cases[i:i + 200] for i in range(0, len(cases), 200)]
        with tempfile.TemporaryDirectory() as folder:
            for source in (judge.SPEC, HERE / "Rule.lean"):
                Path(folder, source.name).write_text(source.read_text())
            # Outside this folder elan would pick another Lean, so ask for the pinned one by its path.
            env = {**os.environ, "LEAN_PATH": folder, "PATH": f"{judge.lean_folder()}:{os.environ['PATH']}"}
            for name in ("EmissionSpec", "Rule"):
                subprocess.run(["lean", "-o", f"{name}.olean", f"{name}.lean"], cwd=folder, env=env, check=True)
            text = "import Rule\nopen Trick\n"
            for i, part in enumerate(parts):
                text += f"def part{i} : List (List Step × Nat) := [\n" + ",\n".join(
                    "([" + ", ".join("." + " ".join(map(str, s)) for s in p) + f"], {h})" for p, h in part) + "]\n"
            text += "def main : IO Unit := do\n" + "".join(
                f"  for (p, h) in part{i} do IO.println s!\"{{run p h}} {{MonetaryInvariants.subsidyAtHeight h}}\"\n" for i in range(len(parts)))
            Path(folder, "Main.lean").write_text(text)
            out = subprocess.run(["lean", "--run", "Main.lean"], cwd=folder, env=env, capture_output=True, text=True)
            self.assertEqual(out.returncode, 0, (out.stdout + out.stderr)[:2000])
        lines = out.stdout.splitlines()
        self.assertEqual(len(lines), len(cases))
        answers = 0
        for (steps, h), line in zip(cases, lines):
            mine = judge.run(steps, h)
            answers += mine is not None
            self.assertEqual(line, f"{'none' if mine is None else f'(some {mine})'} {judge.right(h)}", (steps, h))
        self.assertGreater(answers, 500)
        ends = [judge.run(p, h) is None for p, h in cases[3000:]]
        self.assertEqual(set(ends), {True, False}, "the step limit was not tried from both sides")


if __name__ == "__main__":
    unittest.main()
