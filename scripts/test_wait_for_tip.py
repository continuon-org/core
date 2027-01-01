"""Boundary tests for the local tip waiter, with a simulated clock and RPC client."""

import contextlib
import io
import json
import subprocess
import unittest
from unittest.mock import patch

import wait_for_tip as tip


GENESIS = "01" * 32
A = "ab" * 32
B = "ba" * 32


def reply(height, block=A, genesis=GENESIS):
    data = {"height": height, "tip": block, "genesis_id": genesis}
    return subprocess.CompletedProcess([], 0, json.dumps(data).encode())


class TestTipWait(unittest.TestCase):
    def call(self, replies, *args, times=(0, 0, 0, 1, 1)):
        out, err = io.StringIO(), io.StringIO()
        with patch.object(tip.subprocess, "run", side_effect=replies) as rpc, \
                patch.object(tip.time, "monotonic", side_effect=times), \
                patch.object(tip.time, "sleep"), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            result = tip.main(["--genesis", GENESIS, "--timeout", "2", *args])
        self.rpc = rpc.call_args_list
        if result:
            self.assertEqual(out.getvalue(), "")
            self.assertTrue(err.getvalue())
            return result, None
        self.assertEqual(err.getvalue(), "")
        return result, json.loads(out.getvalue())

    def test_height_and_total_budget(self):
        result = self.call([reply(6), reply(7, B)], "--height", "7", "--port", "1234")
        self.assertEqual(result, (0, {"height": 7, "tip": B, "genesis_id": GENESIS}))
        self.assertEqual([call.kwargs["timeout"] for call in self.rpc], [2, 1])
        self.assertEqual(self.rpc[0].args[0][1:], ["call", "getchaininfo", "{}", "1234"])
        for height in (0, 8):
            self.assertEqual(self.call([reply(height)], "--height", str(max(0, height-1)))[0], 0)

    def test_tip_change_including_reorg(self):
        for height in (6, 7, 8):
            result = self.call([reply(7), reply(height, B)], "--after", A.upper())
            self.assertEqual(result, (0, {"height": height, "tip": B, "genesis_id": GENESIS}))

    def test_timeout_is_not_success(self):
        self.assertEqual(self.call([reply(1)], "--height", "1", times=(0, 0, 2)), (1, None))
        self.assertEqual(self.call([reply(1)], "--after", A, times=(0, 0, 1, 2)), (1, None))
        self.assertEqual(len(self.rpc), 1)
        self.assertEqual(self.call([subprocess.TimeoutExpired([], 2)], "--height", "1"), (1, None))

    def test_wrong_chain_invalid_reply_or_rpc_failure(self):
        for bad in (reply(1, A, B), reply(1, "0"), reply(True), reply(-1), reply(2**64),
                    subprocess.CompletedProcess([], 0, b"not json"),
                    subprocess.CalledProcessError(1, []), FileNotFoundError()):
            self.assertEqual(self.call([bad], "--after", B), (2, None))

    def test_bad_arguments_do_not_poll(self):
        for args in ([], ["--height", "-1"], ["--after", A, "--height", "1"],
                     ["--after", "?"], ["--height", "0", "--timeout", "0"]):
            with self.assertRaises(SystemExit) as error:
                self.call([], *args)
            self.assertEqual(error.exception.code, 2)
