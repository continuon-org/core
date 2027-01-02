import unittest
from random import Random

from rescan import LocalIndex, Segment, full


class RescanTests(unittest.TestCase):
    def test_widened_keys_revisit_old_receipts_and_spends(self):
        snapshot = (Segment(((1, 8, 42),)), Segment(((3, 8, None),)))
        index = LocalIndex(snapshot, 12)
        self.assertEqual(index.scan(snapshot, {1}), ({}, 0))
        self.assertEqual(index.scan(snapshot, {1, 42}), ({8: (42, 1, 3)}, 2))

    def test_same_segment_in_order(self):
        snapshot = (Segment(((1, 8, 42), (1, 8, None), (2, 9, 42))),)
        self.assertEqual(LocalIndex(snapshot, 12).scan(snapshot, {42}),
                         ({8: (42, 1, 1), 9: (42, 2, None)}, 1))

    def test_collisions_only_add_reads(self):
        snapshot = (Segment(((1, 8, 17),)), Segment(((2, 8, None),)))
        self.assertEqual(LocalIndex(snapshot, 4).scan(snapshot, {1}), ({}, 1))

    def test_same_height_replacement_and_missing_tail(self):
        old = Segment(((1, 9, 99),))
        new = Segment(((1, 8, 42),))
        tail = Segment(((2, 8, None),))
        index = LocalIndex((old,), 12)
        self.assertEqual(index.scan((new, tail), {42}), ({8: (42, 1, 2)}, 2))

    def test_generated_against_full(self):
        rng = Random(180)
        for _ in range(100):
            live = []
            events = []
            for i in range(100):
                if live and rng.randrange(3) == 0:
                    events.append((i, live.pop(rng.randrange(len(live))), None))
                else:
                    live.append(i)
                    events.append((i, i, rng.randrange(64)))
            for size in (1, 7, 100):
                snapshot = tuple(Segment(tuple(events[i:i + size]))
                                 for i in range(0, len(events), size))
                for bits in (1, 4, 16):
                    index = LocalIndex(snapshot[::2], bits)
                    for n in (0, 1, 20, 64):
                        watched = range(n)
                        self.assertEqual(index.scan(snapshot, watched)[0],
                                         full(snapshot, watched))


if __name__ == "__main__":
    unittest.main()
