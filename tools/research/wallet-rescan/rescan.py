"""Local rescan experiment. Only synthetic, already validated, ordered data."""
from dataclasses import dataclass


@dataclass(frozen=True, eq=False)
class Segment:
    # Immutable snapshot; each event models one output or one spend.
    # A block may have multiple events. outpoint IDs are unique integers.
    # (height, outpoint, locking digest or None for a spend)
    events: tuple[tuple[int, int, int | None], ...]


def apply(segment, watched, coins):
    for height, point, key in segment.events:
        if key is None:
            if point in coins:
                owner, created, _ = coins[point]
                coins[point] = owner, created, height
        elif key in watched:
            coins[point] = key, height, None


def full(snapshot, watched):
    coins = {}
    for segment in snapshot:
        apply(segment, watched, coins)
    return coins


class LocalIndex:
    """No import or disk path. Cache keys have object identity, not height."""

    def __init__(self, snapshot, bits):
        if not 1 <= bits <= 64:
            raise ValueError("expected 1..64 bits")
        self._mask = (1 << bits) - 1
        self._entries = {}
        for segment in snapshot:
            receipts = frozenset(key & self._mask
                                 for _, _, key in segment.events if key is not None)
            spends = frozenset(point & self._mask
                               for _, point, key in segment.events if key is None)
            self._entries[segment] = receipts, spends

    def scan(self, snapshot, watched):
        # Never carry results or a negative decision between calls.
        watched = frozenset(watched)
        tags = {key & self._mask for key in watched}
        coins = {}
        read = 0
        for segment in snapshot:
            entry = self._entries.get(segment)
            if entry is not None:
                receipts, spends = entry
                if tags.isdisjoint(receipts) and not any(
                    point & self._mask in spends
                    for point, (_, _, spent) in coins.items() if spent is None
                ):
                    continue
            apply(segment, watched, coins)
            read += 1
        return coins, read


def demo():
    from random import Random

    rng = Random(180)
    # Each segment has 128 unrelated receipts. Add one wallet receipt
    # and a later spend. The random background excludes the watched range.
    snapshot = []
    for i in range(180):
        events = [(i, 128 * i + j, rng.randrange(1024, 2**63)) for j in range(128)]
        if i == 20:
            events.append((i, 99999, 0))
        if i == 179:
            events.append((i, 99999, None))
        snapshot.append(Segment(tuple(events)))
    print("tag_bits watched segments_read total_segments")
    for bits in (12, 16, 20, 24):
        index = LocalIndex(snapshot, bits)
        for n in (1, 20, 1000):
            watched = range(n)
            coins, read = index.scan(snapshot, watched)
            if coins != full(snapshot, watched):
                raise RuntimeError("indexed history differs from full scan")
            print(bits, n, read, len(snapshot))


if __name__ == "__main__":
    demo()
