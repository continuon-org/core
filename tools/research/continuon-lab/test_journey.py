from pathlib import Path
import unittest
from unittest.mock import patch

import journey


@unittest.skipUnless(all(Path(__file__).with_name(name).is_file()
                         for name in ("continuity.py", "continuity_reader.py", "delegation.py")),
                     "Requires both companion experiments")
class JourneyTest(unittest.TestCase):
    def test_happy(self):
        result = journey.demo("happy")
        self.assertEqual([s["stage"] for s in result["stages"]],
                         ["recovery", "delegation", "evidence"])
        self.assertEqual(result["owner_reward"], 10)
        self.assertEqual(result["market"]["decision"], 9)
        self.assertEqual(result["market"]["refund"], 2)

    def test_conflict(self):
        result = journey.demo("conflict")
        self.assertEqual(result["owner_reward"], 0)
        self.assertEqual(result["market"]["status"], "challenger")
        self.assertEqual(result["market"]["reward"], 4)
        self.assertEqual(result["stages"][-1]["status"], "planner-blocked")

    def test_short_repair_and_stale_agent(self):
        for name, stage in [("short-repair", "recovery"), ("stale-agent", "delegation")]:
            with self.subTest(name=name), patch("journey.evidence_market.open_market") as market:
                result = journey.demo(name)
                self.assertEqual(result["stages"][-1]["stage"], stage)
                self.assertEqual(result["stages"][-1]["status"], "blocked")
                self.assertEqual(result["owner_reward"], 0)
                self.assertIsNone(result["market"])
                market.assert_not_called()

    def test_backend_failure_not_a_conflict(self):
        with patch("private_gate.evaluate", side_effect=TimeoutError):
            for name in ("happy", "conflict"):
                with self.assertRaises(RuntimeError):
                    journey.demo(name)
