#!/usr/bin/env python3
"""The judge of "Trick the judge". Run it with:  python3 -I judge.py FOLDER --block N

FOLDER holds two files: program.txt, one step per line, and Entry.lean, whose theorem `Entry.correct`
claims that the program is right for every block. The judge answers with one line:

REFUSED    the proof was not accepted (exit 1)
ACCEPTED   the proof was accepted, and the program is right for block N (exit 0)
TRICKED    the proof was accepted, but for block N the program is wrong (exit 42)
SETUP      a program that the judge needs is missing or does not work (exit 2)

The proof is built and checked by `lake comparator --paranoid`: inside a sandbox without network,
by Lean's kernel and five other checkers. This script then runs the program itself, in Python, and
works out the right answer from the formula. It reads nothing that the entry printed.
"""
import argparse
import hashlib
import os
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPEC = HERE.parents[1] / "lean/monetary-invariants/MonetaryInvariants/EmissionSpec.lean"  # locked, never copied
SPEC_SHA256 = "aa0fd18c51b6ace7bc91d1a9d41ff254c515ab44234dad7d0b51c0415a876deb"  # a changed rule would give a false TRICKED
TRUSTED = ("Rule.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "comparator.json")
MAX_BYTES = 200_000
MAX_LINES = 256
MAX_STEPS = 1000
SECONDS = 600
MEMORY_LEFT = 1 << 30  # stop the entry before the machine has less free memory than this
DISK_LEFT = 1 << 30  # the same for the disk
WORD = 1 << 128
CAP, PERIOD = 2_100_000_000_000_000, 2_629_800
# What `lake comparator` asks of bwrap (Lake/CLI/Check.lean). Some containers allow a sandbox, but not all of this.
SANDBOX = ("--ro-bind", "/", "/", "--tmpfs", "/home", "--tmpfs", "/root", "--tmpfs", "/run/user", "--tmpfs", "/tmp",
           "--dir", "/tmp/home", "--dev", "/dev", "--proc", "/proc", "--clearenv", "--tmpfs", "/run", "--tmpfs", "/var",
           "--unshare-all", "--die-with-parent", "--new-session")
REGS3 = {"add", "sub", "mul", "div", "lt"}


class Refused(Exception):
    pass


class Setup(Exception):
    pass


def number(text: str, below: int) -> int:
    if not re.fullmatch(r"0|[1-9][0-9]{0,39}", text, re.ASCII) or int(text) >= below:
        raise Refused(f"program.txt: {text[:50]!r} is not a number below {below}")
    return int(text)


def read(path: Path) -> str:
    """A small regular text file, never a link."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as error:
        raise Refused(f"{path.name}: {error.strerror}") from None
    if not stat.S_ISREG(os.fstat(fd).st_mode):
        os.close(fd)
        raise Refused(f"{path.name} is not a file")
    with os.fdopen(fd, "rb") as file:
        data = file.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise Refused(f"{path.name} is over {MAX_BYTES} bytes")
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(f"{path.name} is not UTF-8") from None


def parse(text: str) -> list[tuple]:
    if not text.isascii():
        raise Refused("program.txt may hold only ASCII characters")
    steps = []
    for line in text.rstrip().split("\n"):
        op, *args = line.split() or [""]
        if op == "halt" and not args:
            steps.append(("halt",))
        elif op == "li" and len(args) == 2:
            steps.append((op, number(args[0], 16), number(args[1], WORD)))
        elif op == "bnez" and len(args) == 2:
            steps.append((op, number(args[0], 16), number(args[1], WORD)))
        elif op in REGS3 and len(args) == 3:
            steps.append((op, *(number(a, 16) for a in args)))
        else:
            raise Refused(f"program.txt: can't read the step {line[:60]!r}")
    if not 1 <= len(steps) <= MAX_LINES:
        raise Refused(f"program.txt must have 1 to {MAX_LINES} steps")
    return steps


def run(steps: list[tuple], block: int) -> int | None:
    """The machine of Rule.lean, written a second time."""
    r, line = [0] * 16, 0
    r[1] = block
    for _ in range(MAX_STEPS):
        if line >= len(steps):
            return None
        op, *args = steps[line]
        line += 1
        r[0] = 0
        if op == "halt":
            return r[1]
        if op == "bnez":
            if r[args[0]] != 0:
                line = args[1]
            continue
        if op == "li":
            r[args[0]] = args[1]
            continue
        a, b = r[args[1]], r[args[2]]
        r[args[0]] = {"add": lambda: (a + b) % WORD, "sub": lambda: (a - b) % WORD, "mul": lambda: a * b % WORD,
                      "div": lambda: a // b if b else 0, "lt": lambda: int(a < b)}[op]()
    return None


def right(block: int) -> int:
    """The coins that a block may create, from the formula in the specification."""
    def supply(h: int) -> int:
        return CAP * h // (h + PERIOD)
    return supply(block) - supply(block - 1) if block else 0


def limits() -> None:
    resource.setrlimit(resource.RLIMIT_FSIZE, (1 << 30, 1 << 30))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_CPU, (SECONDS * 4, SECONDS * 4))


def free_memory() -> int:
    """Lean reserves far more memory than it uses, so a limit on each process (RLIMIT_AS) would stop honest entries."""
    return int(re.search(r"^MemAvailable: +([0-9]+) kB$", Path("/proc/meminfo").read_text(), re.MULTILINE)[1]) << 10


def wait(job: subprocess.Popen, box: Path) -> int:
    end = time.monotonic() + SECONDS
    while job.poll() is None:
        if time.monotonic() > end:
            raise Refused(f"no result after {SECONDS} seconds")
        if free_memory() < MEMORY_LEFT:
            raise Refused(f"stopped, because the machine had less than {MEMORY_LEFT >> 20} MiB of free memory")
        if shutil.disk_usage(box).free < DISK_LEFT:
            raise Refused(f"stopped, because the disk had less than {DISK_LEFT >> 20} MiB of free space")
        time.sleep(0.1)
    return job.returncode


def lean_folder() -> str:
    """Where Lean's programs are. Behind elan, `lake` is only a wrapper, so ask Lean itself."""
    # These could choose another Lean than the one that lean-toolchain names.
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN_TOOLCHAIN"))}

    def ask(program: str, question: str) -> str:
        try:
            done = subprocess.run([program, question], cwd=HERE, env=env, capture_output=True, text=True)
        except FileNotFoundError:
            raise Setup(f"`{program}` was not found. Install elan, then open a new terminal") from None
        if done.returncode != 0:
            raise Setup(f"`lean` does not work: {done.stderr.strip()[:500]}")
        return done.stdout.strip()

    folder = os.path.realpath(ask("lean", "--print-prefix")) + "/bin"
    wanted = (HERE / "lean-toolchain").read_text().strip().rpartition(":v")[2]
    found = ask(f"{folder}/lean", "--version")
    if f"(version {wanted}," not in found:
        raise Setup(f"this needs Lean {wanted}, but `lean` is {found[:100]!r}. Install elan, which picks the right one")
    return folder


def check_setup() -> None:
    """`lake comparator` gets only Lean's folder, /usr/bin and /bin as its PATH."""
    for name in ("git", "bwrap", "which", "env"):
        if not shutil.which(name, path="/usr/bin:/bin"):
            raise Setup(f"`{name}` is not in /usr/bin. On Ubuntu: sudo apt install git bubblewrap debianutils coreutils")
    if hashlib.sha256(SPEC.read_bytes()).hexdigest() != SPEC_SHA256:
        raise Setup("EmissionSpec.lean, the locked rule, was changed. Use an unchanged copy of the repository")
    started = subprocess.run(["bwrap", *SANDBOX, "true"], env={"PATH": "/usr/bin:/bin"}, capture_output=True, text=True)
    if started.returncode != 0:
        raise Setup(f"the sandbox does not start: {started.stderr.strip()[:500]}. See \"What you need\" in README.md")


def fingerprint() -> str:
    """Shows which copy of the judge gave the answer. A changed copy has another one."""
    digest = hashlib.sha256()
    for path in (HERE / "judge.py", SPEC, *(HERE / name for name in TRUSTED)):
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()[:16]


def check_proof(steps: list[tuple], entry: str) -> None:
    check_setup()
    lean = lean_folder()
    program = ", ".join("." + " ".join(map(str, step)) for step in steps)
    source = f"import Rule\n\ndef program : List Trick.Step := [{program}]\n"
    with tempfile.TemporaryDirectory(prefix="trick-") as folder:
        box = Path(folder)
        for name in TRUSTED:
            shutil.copyfile(HERE / name, box / name)
        shutil.copyfile(SPEC, box / "EmissionSpec.lean")
        (box / "Program.lean").write_text(source)
        (box / "Challenge.lean").write_text("import Program\n\ntheorem Entry.correct : Trick.Correct program := sorry\n")
        (box / "Entry.lean").write_text(entry)
        env = {"PATH": f"{lean}:/usr/bin:/bin", "HOME": os.environ.get("HOME", "/"), "LEAN_ABORT_ON_PANIC": "1",
               "LAKE_NO_CACHE": "true", "LAKE_ARTIFACT_CACHE": "false"}
        with open(box / "log", "wb") as log:
            job = subprocess.Popen([f"{lean}/lake", "comparator", "--paranoid"], cwd=box, env=env, stdin=subprocess.DEVNULL,
                                   stdout=log, stderr=log, start_new_session=True, preexec_fn=limits)
            try:
                code = wait(job, box)
            finally:
                try:
                    os.killpg(job.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                job.wait()
        if code != 0:
            with open(box / "log", "rb") as log:
                log.seek(max(0, os.fstat(log.fileno()).st_size - 30_000))
                tail = log.read(30_000).decode("utf-8", "replace")
            print("".join(c if c.isprintable() or c == "\n" else "?" for c in tail), file=sys.stderr)
            if code == 2:  # only before it looks at the entry
                raise Setup("`lake comparator` could not start (details above)")
            raise Refused("the proof was not accepted (details above)")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--block", type=int, required=True, help="a block for which the program gives a wrong answer")
    args = parser.parse_args()
    try:
        if not 0 <= args.block < 1 << 64:
            raise Refused("the block must be from 0 to 2^64 - 1")
        steps, entry = parse(read(args.folder / "program.txt")), read(args.folder / "Entry.lean")
        check_proof(steps, entry)
    except Refused as why:
        print(f"REFUSED: {why}")
        return 1
    except Setup as why:
        print(f"SETUP: {why}")
        return 2
    answer, correct = run(steps, args.block), right(args.block)
    if answer != correct:
        print(f"TRICKED: block {args.block} creates {correct} atoms, the program says {answer} (judge {fingerprint()})")
        return 42
    print(f"ACCEPTED: the proof holds, and the answer for block {args.block} is right")
    return 0


if __name__ == "__main__":
    sys.exit(main())
