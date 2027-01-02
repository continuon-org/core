"""Can a returning wallet close every gap? Synthetic model, not wallet code.

Run: python3 tools/research/recovery_coverage.py -v
The caller supplies an independently pinned, contiguous canonical path and
a local store of already validated blocks. A peer supplies only hints.
"""

from dataclasses import dataclass
from itertools import product
import unittest


@dataclass(frozen=True)
class Ref:
    network: str
    height: int
    block_id: str


@dataclass(frozen=True)
class Tx:
    # Labels stand for outpoints and locking digests. No real wallet data.
    spends: tuple[str, ...] = ()
    outputs: tuple[tuple[str, str], ...] = ()


@dataclass(frozen=True)
class Block:
    ref: Ref
    txs: tuple[Tx, ...]


@dataclass(frozen=True)
class Local:
    ref: Ref
    digests: frozenset[str]
    prevouts: frozenset[str]


def summarize(block):
    """Only from complete validated local blocks; never from peer claims."""
    return Local(
        block.ref,
        frozenset(d for tx in block.txs for _, d in tx.outputs),
        frozenset(p for tx in block.txs for p in tx.spends),
    )


def recover(path, watched, local, bodies, peer_hits):
    """Return complete history at path[-1], or None and first unresolved ref.

    path is a nonempty canonical snapshot from the first scanned block
    (height 1 here). Local summaries are trusted in-memory objects, not
    deserialized input. bodies models full block fetch *after* validation.
    """
    if not path or any(r.network != path[0].network or r.height != i
                       for i, r in enumerate(path, 1)):
        raise ValueError("need a contiguous local snapshot")
    history = {}
    reads = 0
    for ref in path:
        summary = local.get(ref.height)
        local_negative = (
            summary is not None and summary.ref == ref
            and summary.digests.isdisjoint(watched)
            and summary.prevouts.isdisjoint(history)
        )
        if local_negative and ref not in peer_hits:
            continue
        block = bodies.get(ref.height)
        if block is None or block.ref != ref:
            if local_negative:  # An optional peer hit cannot force a gap.
                continue
            return None, ref, reads
        reads += 1
        for tx in block.txs:
            for prevout in tx.spends:
                if prevout in history:
                    created, _ = history[prevout]
                    history[prevout] = (created, ref.height)
            for outpoint, digest in tx.outputs:
                if digest in watched:
                    history[outpoint] = (ref.height, None)
    return history, None, reads


PATH = tuple(Ref("test", i, f"block-{i}") for i in range(1, 6))
BLOCKS = {
    1: Block(PATH[0], (Tx(outputs=(("old:0", "mine"),)),)),
    2: Block(PATH[1], (Tx(outputs=(("other:0", "other"),)),)),
    3: Block(PATH[2], (Tx(("old:0",)),)),
    4: Block(PATH[3], (Tx(outputs=(("new:0", "later"),)),)),
    5: Block(PATH[4], (Tx(outputs=(("pay:0", "mine"),)),
                       Tx(("pay:0",), (("change:0", "mine"),)))),
}
LOCAL = {i: summarize(b) for i, b in BLOCKS.items()}
WATCH = {"mine"}
# Hand-written oracle: payment, spend-only block, same-block spend and change.
EXPECTED = {"old:0": (1, 3), "pay:0": (5, 5), "change:0": (5, None)}


class Coverage(unittest.TestCase):
    def test_all_peer_and_local_masks(self):
        for mask in product(range(4), repeat=len(PATH)):
            hints = {ref for ref, bits in zip(PATH, mask) if bits & 1}
            cache = {r.height: LOCAL[r.height] for r, bits in zip(PATH, mask)
                     if bits & 2}
            history, gap, _ = recover(PATH, WATCH, cache, BLOCKS, hints)
            self.assertEqual((history, gap), (EXPECTED, None), mask)

    def test_no_remote_negatives(self):
        self.assertEqual(recover(PATH, WATCH, {}, BLOCKS, set()), (EXPECTED, None, 5))
        self.assertEqual(recover(PATH, WATCH, LOCAL, BLOCKS, set()), (EXPECTED, None, 3))

    def test_unavailable_body_never_means_empty(self):
        for i in BLOCKS:
            partial = BLOCKS.copy()
            del partial[i]
            self.assertEqual(recover(PATH, WATCH, {}, partial, set())[:2],
                             (None, PATH[i - 1]))
            history, gap, _ = recover(PATH, WATCH, LOCAL, partial, set())
            if i in (2, 4):
                self.assertEqual((history, gap), (EXPECTED, None))
            else:
                self.assertEqual((history, gap), (None, PATH[i - 1]))

    def test_reorg_or_wrong_network_invalidates_empty_entry(self):
        for wrong in (Ref("test", 3, "fork"), Ref("other", 3, "block-3")):
            stale = Block(wrong, ())
            cache = {**LOCAL, 3: summarize(stale)}
            self.assertEqual(recover(PATH, WATCH, cache, BLOCKS, set())[0], EXPECTED)
            stale_source = {**BLOCKS, 3: stale}
            self.assertEqual(recover(PATH, WATCH, cache, stale_source, set())[:2],
                             (None, PATH[2]))

    def test_false_positive_cannot_force_gap(self):
        partial = {i: BLOCKS[i] for i in (1, 3, 5)}
        self.assertEqual(recover(PATH, WATCH, LOCAL, partial, set(PATH)),
                         (EXPECTED, None, 3))

    def test_watch_expansion_replays_history(self):
        result = recover(PATH, WATCH | {"later"}, LOCAL, BLOCKS, set())
        self.assertEqual(result, ({**EXPECTED, "new:0": (4, None)}, None, 4))

    def test_missing_height_in_snapshot(self):
        with self.assertRaises(ValueError):
            recover(PATH[:2] + PATH[3:], WATCH, LOCAL, BLOCKS, set())


if __name__ == "__main__":
    unittest.main()
