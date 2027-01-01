"""Run with the virtual environment containing requirements.txt."""
from itertools import combinations
import json
from pathlib import Path
import socket
import subprocess
import sys
import unittest
from unittest.mock import patch

import private_gate as gate


class GateTests(unittest.TestCase):
    def test_disjoint(self):
        self.assertIs(gate.evaluate([[0] * 4 for _ in range(3)]), True)
        self.assertIs(gate.evaluate([[1,0,0,1],[0,1,0,0],[0,0,1,0]]), True)

    def test_each_collision(self):
        for i, j in combinations(range(3), 2):
            for k in range(4):
                with self.subTest(i=i, j=j, k=k):
                    rows = [[0] * 4 for _ in range(3)]
                    rows[i][k] = rows[j][k] = 1
                    self.assertIs(gate.evaluate(rows), False)
        self.assertIs(gate.evaluate([[1] * 4 for _ in range(3)]), False)

    def test_standalone_cli(self):
        # Test harness supplies synthetic inputs independently; real mode has
        # no process that reads all the rows.
        for rows, expected in (
            ([[1,0,0,1],[0,1,0,0],[0,0,1,0]], b"1\n"),
            ([[1,0,0,1],[0,1,0,0],[0,0,1,1]], b"0\n"),
        ):
            with socket.socket() as s:
                s.bind(("127.0.0.1", 0))
                base = s.getsockname()[1] - 1
            peers = []
            try:
                for i, row in enumerate(rows):
                    p = subprocess.Popen(
                        [sys.executable, str(Path(__file__).with_name("standalone_party.py")),
                         "--party", str(i), "--base-port", str(base)],
                        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    peers.append(p)
                    p.stdin.write(json.dumps(row).encode() + b"\n")
                    p.stdin.flush()
                for p in peers:
                    output, errors = p.communicate(timeout=20)
                    self.assertEqual(p.returncode, 0, errors)
                    self.assertEqual(output, expected)
            finally:
                for p in peers:
                    if p.poll() is None:
                        p.kill()
                    p.wait()
                    for stream in (p.stdin, p.stdout, p.stderr):
                        stream.close()

    def test_invalid_not_a_decision(self):
        for bad in [True, 0.0, -1, 2, "0", None]:
            with self.assertRaises(ValueError):
                gate.evaluate([[0, 0, bad, 0]] * 3)
        for bad in [None, [], [[0]*4]*2, [[0]*3]*3, [[0]*5]*3]:
            with self.assertRaises(ValueError):
                gate.evaluate(bad)

    def test_backend_failure_never_falls_back(self):
        with patch.object(gate, "_WORKER", "missing-mpc-worker-do-not-create.py"):
            with self.assertRaises((RuntimeError, OSError)):
                gate.evaluate([[0] * 4 for _ in range(3)])

    def test_timeout_never_falls_back(self):
        with patch.object(gate, "_TIMEOUT", 0):
            with self.assertRaises(TimeoutError):
                gate.evaluate([[0] * 4 for _ in range(3)])


if __name__ == "__main__":
    unittest.main()
