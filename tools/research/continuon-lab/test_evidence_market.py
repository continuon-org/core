from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import sqlite3

import evidence_market as m


class MarketTests(TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.path = Path(d.name) / "market.db"

    def freeze(self, bit):
        with patch("private_gate.evaluate", return_value=bit):
            m.open_market(self.path, None)

    def test_real_gate_and_replay(self):
        actual = m.demo()
        self.assertEqual(actual["policy"], {"cases":64, "terminal_runs":168, "worst_questions":8})
        self.assertEqual(actual["separate"], dict(status="planner", reward=10, refund=2,
                                                   held=0, decision=9, questions=7))
        self.assertEqual(actual["shared"], dict(status="challenger", reward=4, refund=8,
                                                held=0, decision=None, questions=0))

    def test_gate_failure_is_neither_branch(self):
        m.open_market(self.path, [[0]])
        self.assertFalse(m.submit(self.path, challenge=m.witness()))
        self.assertFalse(m.submit(self.path, plan=m.policy(), ask=lambda i,t: False))
        self.assertEqual(m.balance(self.path)["held"], 12)

    def test_backend_failure(self):
        with patch("private_gate.evaluate", side_effect=TimeoutError):
            m.open_market(self.path, None)
        self.assertFalse(m.submit(self.path, challenge=m.witness()))
        self.assertEqual(m.balance(self.path)["reward"], 0)

    def test_non_boolean_gate(self):
        self.freeze(0)
        self.assertFalse(m.submit(self.path, challenge=m.witness()))

    def test_bad_negative_certificates(self):
        self.freeze(False)
        for i in range(3):
            cert = m.witness()
            cert[i][2][i] += 1
            self.assertFalse(m.submit(self.path, challenge=cert))
        for bad in (None, False, [], m.witness()[:2], [[1,1,[1]*3]]*3, [[False,1,[1]*3]]*3):
            self.assertFalse(m.submit(self.path, challenge=bad))
        self.assertFalse(m.submit(self.path, plan=m.policy(), ask=lambda i,t: True))
        self.assertEqual(m.balance(self.path)["reward"], 0)
        self.assertTrue(m.submit(self.path, challenge=m.witness()))

    def test_policy_rejection(self):
        self.freeze(True)
        self.assertFalse(m.submit(self.path, challenge=m.witness()))
        for key, value in (("threshold",True), ("source",3), ("extra",0),
                           ("yes", {"pay":0}), ("yes", {"stop":"contradiction"}),
                           ("yes", m.policy())):
            p = m.policy()
            p[key] = value
            # The observed path never takes "yes", but both branches must pass.
            self.assertFalse(m.submit(self.path, plan=p, ask=lambda i,t: False))
        self.assertEqual(m.balance(self.path)["held"], 12)

    def test_missing_answer(self):
        self.freeze(True)
        for bad in (None, 0, "no"):
            self.assertFalse(m.submit(self.path, plan=m.policy(), ask=lambda i,t: bad))
        self.assertEqual(m.balance(self.path)["held"], 12)
        self.assertTrue(m.submit(self.path, plan=m.policy(), ask=lambda i,t: False))
        self.assertEqual(m.balance(self.path)["decision"], 15)

    def test_race_reopen_and_repeated_offer(self):
        self.freeze(False)
        with ThreadPoolExecutor(4) as pool:
            wins = list(pool.map(lambda _: m.submit(self.path, challenge=m.witness()), range(8)))
        self.assertEqual(sum(wins), 1)
        with self.assertRaises(sqlite3.OperationalError):
            self.freeze(True)
        self.assertFalse(m.submit(self.path, challenge=m.witness()))
        self.assertEqual(m.balance(self.path)["reward"], 4)
