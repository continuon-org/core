#!/usr/bin/env python3
"""Numbers of the proposal rfcs/proposals/003-two-path-coins.md.

It is not consensus code and nothing imports it:

    python3 scripts/two_path_coins.py

`test_two_path_coins.py` requires the printed rows, word for word, in the text.
"""

from __future__ import annotations

import math
import random

W_MAX = 2_097_152
BLOCKS_PER_YEAR = 262_980
PEOPLE = 8_200_000_000

SLH_SIG = 7856
CHAINS, DIGITS, TARGET = 32, 16, 240
ONE_TIME_SIG = 16 + 2 + CHAINS * 16  # randomizer, counter, one value per chain


def compact(n: int) -> int:
    return 1 if n <= 252 else 3


def payment(witness: int, inputs: int = 1, outputs: int = 2) -> int:
    """Weight of a payment whose inputs each carry `witness` bytes."""
    base = 1 + 4 + 8 + compact(inputs) + 40 * inputs + compact(outputs) + 41 * outputs
    return base + compact(inputs) + inputs * witness + 471 * outputs


def custody(keys: int, branches: int, signatures: int) -> int:
    """Witness bytes of a `0x01` coin (003-coin-types.md, section 4.5)."""
    return 37 + 33 * keys + 6 * branches + signatures


SINGLE = 1 + 33 + SLH_SIG
SHORT = custody(2, 2, ONE_TIME_SIG)
LONG = custody(2, 2, SLH_SIG)


def per_block(weight: float) -> int:
    """Payments beside a coinbase with one output."""
    n = 0
    for count_bytes in (1, 3):
        fit = int((W_MAX - 144 - count_bytes - 524) // weight)
        if compact(fit + 1) == count_bytes:
            n = max(n, fit)
    return n


def years(weight: float) -> float:
    return PEOPLE / (per_block(weight) * BLOCKS_PER_YEAR)


def rows() -> list[str]:
    table = [
        ("Today, `0x00` with one SLH-DSA key", SINGLE),
        ("Two paths, short signature", SHORT),
        ("Two paths, SLH-DSA signature", LONG),
    ]
    return [
        f"| {name} | {wit:,} | {payment(wit):,} | {per_block(payment(wit)):,} | {years(payment(wit)):.1f} |"
        for name, wit in table
    ]


def mix_rows() -> list[str]:
    out = []
    for share in (0, 10, 25, 50, 100):
        weight = (payment(SHORT) * (100 - share) + payment(LONG) * share) / 100
        gain = payment(SINGLE) / weight
        out.append(f"| {share}% | {weight:,.0f} | {years(weight):.1f} | {gain:.2f} |")
    return out


# --- what two short signatures with one key give away -------------------------


def count(lows, digits: int = DIGITS, target: int = TARGET) -> int:
    """How many digit strings reach `target` with no digit below its entry in `lows`."""
    ways = [1] + [0] * target
    for low in lows:
        after = [0] * (target + 1)
        for total, w in enumerate(ways):
            if w:
                for d in range(low, min(digits, target - total + 1)):
                    after[total + d] += w
        ways = after
    return ways[target]


def signed_digest(rng: random.Random) -> list[int]:
    while True:
        digest = [rng.randrange(DIGITS) for _ in range(CHAINS)]
        if sum(digest) == TARGET:
            return digest


def forgery_bits(pairs: int, seed: int = 1) -> list[float]:
    """Work, in bits, to hit a digest that two random signatures open. Sorted."""
    rng = random.Random(seed)
    bits = []
    for _ in range(pairs):
        a, b = signed_digest(rng), signed_digest(rng)
        open_digests = count([min(x, y) for x, y in zip(a, b)]) - 2
        bits.append(4 * CHAINS - math.log2(open_digests))
    return sorted(bits)


def main() -> None:
    print("\n".join(rows()))
    print(f"SLH-DSA path against today: {payment(LONG) - payment(SINGLE):+} weight")
    print("\n".join(mix_rows()))
    trials = 2 ** (4 * CHAINS) / count([0] * CHAINS)
    print(f"tries of the signer to find a counter: {trials:.0f} on average")
    bits = forgery_bits(300)
    print(
        f"two signatures with one key, 300 random pairs: a forgery takes 2^{bits[0]:.0f} "
        f"to 2^{bits[-1]:.0f} tries, median 2^{bits[150]:.0f}"
    )


if __name__ == "__main__":
    main()
