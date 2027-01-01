"""Local synthetic three-reporter demo. The launcher can see every input."""
from contextlib import ExitStack
import json
from pathlib import Path
import socket
import subprocess
import sys
import time

_WORKER = Path(__file__).with_name("party.py").resolve()
_TIMEOUT = 20


def _valid(row):
    return (type(row) in (list, tuple) and len(row) == 4
            and all(type(x) is int and x in (0, 1) for x in row))


def evaluate(rows):
    """Return a single eligibility bit; invalid inputs and backend failures raise."""
    if type(rows) not in (list, tuple) or len(rows) != 3 or not all(map(_valid, rows)):
        raise ValueError("expected three rows of four integer bits")
    payloads = [json.dumps(row).encode() for row in rows]
    workers = []
    try:
        with ExitStack() as stack:
            args = [sys.executable, "-I", str(_WORKER), "--no-log"]
            sockets = []
            for _ in range(3):
                s = stack.enter_context(socket.socket(socket.AF_INET, socket.SOCK_STREAM))
                s.bind(("127.0.0.1", 0))
                sockets.append(s)
                args.extend(["-P", "127.0.0.1:%d" % s.getsockname()[1]])
            # MPyC connects from lower to higher party number. Only 1 and 2 listen.
            for i, s in enumerate(sockets):
                fd = s.fileno() if i else -1
                p = subprocess.Popen(args + ["-I", str(i), str(fd)],
                                     pass_fds=(fd,) if i else (),
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL)
                workers.append(p)
                with p.stdin:
                    p.stdin.write(payloads[i])
        deadline = time.monotonic() + _TIMEOUT
        while any(p.poll() is None for p in workers):
            if any(p.poll() not in (None, 0) for p in workers):
                raise RuntimeError("MPyC worker failed; check requirements.txt")
            if time.monotonic() >= deadline:
                raise TimeoutError("MPyC session timed out")
            time.sleep(0.01)
        answers = {p.stdout.read() for p in workers}
        if any(p.returncode for p in workers) or answers not in ({b"1\n"}, {b"0\n"}):
            raise RuntimeError("MPyC did not return a unanimous bit")
        return answers == {b"1\n"}
    finally:
        for p in workers:
            if p.poll() is None:
                p.kill()
            p.wait()
            p.stdout.close()


if __name__ == "__main__":
    for example in ([[1,0,0,1],[0,1,0,0],[0,0,1,0]],
                    [[1,0,0,1],[0,1,0,0],[0,0,1,1]]):
        print("eligible:", evaluate(example))
