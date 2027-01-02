"""Tests for the numbers in rfcs/proposals/003-two-path-coins.md."""

import itertools
import unittest
from pathlib import Path

import two_path_coins as tp

RFC = Path(__file__).resolve().parents[1] / "rfcs/proposals/003-two-path-coins.md"


class Sizes(unittest.TestCase):
    def test_published_weights(self):
        # Wave 2 section 4.5 and the table of 003-coin-types.md section 4.5.
        self.assertEqual(tp.payment(tp.SINGLE, outputs=1), 8458)
        self.assertEqual(tp.payment(tp.custody(1, 1, 7856), outputs=1), 8500)
        self.assertEqual(tp.payment(tp.custody(4, 3, 2 * 7856), outputs=1), 16467)
        self.assertEqual(tp.payment(tp.SINGLE), 8970)
        self.assertEqual(tp.per_block(8970), 233)

    def test_block_is_full(self):
        for weight in (tp.payment(w) for w in (tp.SINGLE, tp.SHORT, tp.LONG)):
            n = tp.per_block(weight)

            def block(k):
                return 144 + tp.compact(k + 1) + 524 + k * weight

            self.assertLessEqual(block(n), tp.W_MAX)
            self.assertGreater(block(n + 1), tp.W_MAX)

    def test_text_has_the_rows(self):
        text = RFC.read_text(encoding="utf-8")
        for row in tp.rows() + tp.mix_rows():
            self.assertIn(row, text)


class OneTimeKey(unittest.TestCase):
    def test_count_by_hand(self):
        for lows in ((0, 0, 0, 0), (1, 0, 2, 0), (3, 3, 0, 0)):
            brute = sum(
                sum(d) == 6 and all(x >= low for x, low in zip(d, lows))
                for d in itertools.product(range(4), repeat=4)
            )
            self.assertEqual(tp.count(lows, digits=4, target=6), brute)

    def test_one_signature_opens_only_itself(self):
        rng = tp.random.Random(5)
        for _ in range(20):
            self.assertEqual(tp.count(tp.signed_digest(rng)), 1)

    def test_two_signatures_open_others(self):
        # Far below the 128 bits of the key, for every pair tried.
        bits = tp.forgery_bits(60, seed=9)
        self.assertLess(bits[-1], 64)
        self.assertGreater(bits[0], 20)
        self.assertLess(abs(bits[30] - 39), 3)


if __name__ == "__main__":
    unittest.main()
