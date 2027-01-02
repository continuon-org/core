"""Tests of lag_sim.py. Expected values are published ones or worked out by hand, as noted."""
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lag_sim as sim  # noqa: E402


class Forks(unittest.TestCase):
    def test_equal_work_up_to_one_block_more_than_the_lag(self):
        # The reference of block L + 1 of a branch is the last common block. That of block L + 2 is not.
        for lag in (0, 3, 30):
            for length, equal in ((lag + 1, True), (lag + 2, False)):
                _, same = sim.equal_length_forks(lag, length, True, 50, random.Random(1))
                self.assertEqual(same == 1.0, equal, (lag, length))

    def test_the_lag_is_that_of_the_specification(self):
        # Wave 2 section 3.3: r = max(0, h - 31). On schedule but for block 1, which is a half-life
        # late, only block 32 has twice the target.
        times = [0] + [sim.T * h for h in range(1, 40)]
        times[1] += sim.H
        for h in range(1, 40):
            expected = sim.ANCHOR << (h == 32)
            self.assertEqual(sim.next_target(times[:h], 30), expected, h)


class Withholding(unittest.TestCase):
    def test_published_values(self):
        # Eyal and Sirer 2014: without winning ties, withholding pays from 1/3 for their strategy.
        # Sapirshtein, Sompolinsky and Zohar 2016, table 1: the best strategy needs 0.3294, and
        # earns 0.37077 of the blocks at 0.35.
        self.assertAlmostEqual(sim.withholding_threshold(None), 0.3294, delta=0.001)
        self.assertAlmostEqual(sim.best_share(0.35, None), 0.37077, delta=0.0005)

    def test_double_spend_by_hand(self):
        # One confirmation, share q, no wins in ties: the attacker finds k blocks before the honest
        # one with probability p q^k, and then has to come from behind by 2 - k.
        # k = 0: p (q/p)^2, k = 1: p q (q/p), k >= 2: q^2.
        q = 0.2
        p = 1 - q
        by_hand = p * (q / p) ** 2 + p * q * (q / p) + q**2
        self.assertAlmostEqual(sim.double_spend(q, 1, None), by_hand, places=6)


class Costs(unittest.TestCase):
    def test_false_chain_by_hand(self):
        # With nothing but the jump, it costs one real block. With 100 blocks, the first lag + 1
        # cost one each, and the 30 days of the jump are 15 half-lives, so the rest cost next to nothing.
        self.assertEqual(sim.false_chain_cost(30, 30), 1.0)
        missing = 30 - 100 * sim.T / 86_400
        for lag in (0, 10, 30):
            self.assertAlmostEqual(sim.false_chain_cost(lag, missing), lag + 1, delta=0.01)

    def test_a_constant_hashrate_needs_no_time(self):
        step = sim.hashrate_step(30, 1.0)
        self.assertEqual(step["days_to_within_10_percent"], 0)
        self.assertEqual(step["overshoot_percent"], 0)


if __name__ == "__main__":
    unittest.main()
