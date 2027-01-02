#!/usr/bin/env python3
"""What the reference block of the difficulty rule changes (wave2 section 3.3).

Compares a target that follows the parent (lag 0) with one that follows an older block. Standard
library only. It does no hashing and opens no network connection. README.md explains the tables.
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys
from pathlib import Path
from typing import Any, Callable, Sequence

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "hopping-sim"))
from hopping_sim import (  # noqa: E402
    SPEC_HALF_LIFE_SECS as H,
    SPEC_LAG_BLOCKS,
    TARGET_SPACING_SECS as T,
    asert_next_target_u256,
    compress_target,
    expand_nbits,
    mtp11,
)

ANCHOR = 1 << 200
LAGS = (0, 10, SPEC_LAG_BLOCKS)
PULSE_HOURS = (0.5, 1, 4, 12, 48)


def next_target(timestamps: Sequence[int], lag: int) -> int:
    """Target of the block after `timestamps`, which start with genesis at 0."""
    reference = max(0, len(timestamps) - 1 - lag)
    return expand_nbits(
        compress_target(asert_next_target_u256(ANCHOR, reference, timestamps[reference]))
    )


def work(target: int) -> int:
    return (1 << 256) // (target + 1)


# --- 1. Who wins between branches of equal length ---------------------------------------------


def equal_length_forks(
    lag: int, length: int, false_times: bool, trials: int, rng: random.Random
) -> tuple[float, float]:
    """Shares of forks in which the withheld branch has more work, and the same work.

    Both branches start from the same 60 honest blocks and have `length` blocks. Every draw is a
    fork in which the withheld branch was finished first, as it is when its miner can still decide
    to publish it. With `false_times` its blocks carry the earliest valid timestamps, else the real
    ones."""
    heavier = equal = done = 0
    while done < trials:
        t = 0.0
        base = [0]
        for _ in range(60):
            t += rng.expovariate(1 / T)
            base.append(max(int(t), base[-1], mtp11(base) + 1))
        ends, works = [], []
        for withheld in (True, False):
            now, chain, total = t, list(base), 0
            for _ in range(length):
                total += work(next_target(chain, lag))
                now += rng.expovariate(1 / (2 * T))
                least = max(chain[-1], mtp11(chain) + 1)
                chain.append(least if withheld and false_times else max(int(now), least))
            ends.append(now)
            works.append(total)
        if ends[0] > ends[1]:
            continue
        done += 1
        heavier += works[0] > works[1]
        equal += works[0] == works[1]
    return heavier / trials, equal / trials


# --- 2. What withholding earns ----------------------------------------------------------------


def best_gain(alpha: float, rho: float, first_won_tie: int | None, size: int = 40) -> float:
    """A bound with the sign of the best average of (1 - rho) * own blocks - rho * other blocks.

    The Markov decision process of Sapirshtein, Sompolinsky and Zohar (2016) without delays, for a
    miner with share `alpha` of the hashrate. A state holds the lengths of both branches, cut at
    `size`. `first_won_tie` is the shortest length at which the withheld branch wins against a
    public one of equal length (None: never). In other ties everybody keeps the public branch."""
    value = [[0.0] * (size + 2) for _ in range(size + 2)]
    low = high = 0.0
    for _ in range(20_000):
        after = [alpha * value[a + 1][0] + (1 - alpha) * value[a][1] for a in range(size + 1)]
        new = [[0.0] * (size + 2) for _ in range(size + 2)]
        low, high = math.inf, -math.inf
        for a in range(size + 1):
            for h in range(size + 1):
                best = after[0] - rho * h  # give up, and take the public branch
                if a > h:  # publish one block more than the public branch has
                    best = max(best, (1 - rho) * (h + 1) + after[a - h - 1])
                if first_won_tie is not None and a >= h >= first_won_tie:  # publish as many
                    best = max(best, (1 - rho) * h + after[a - h])
                if a < size and h < size:  # go on in private
                    best = max(best, alpha * value[a + 1][h] + (1 - alpha) * value[a][h + 1])
                new[a][h] = best
                change = best - value[a][h]
                low, high = min(low, change), max(high, change)
        if low > 0 or high < 0 or high - low < 1e-9:
            break
        shift = new[0][0]
        value = [[v - shift for v in row] for row in new]
    return low if low > 0 else high if high < 0 else (low + high) / 2


def best_share(alpha: float, first_won_tie: int | None, size: int = 40) -> float:
    """Largest share of the blocks of the final chain that such a miner can reach."""
    low, high = alpha, 1.0
    for _ in range(14):
        rho = (low + high) / 2
        if best_gain(alpha, rho, first_won_tie, size) > 0:
            low = rho
        else:
            high = rho
    return (low + high) / 2


def withholding_threshold(first_won_tie: int | None, size: int = 40) -> float:
    """Smallest share of the hashrate from which withholding earns more than honest mining."""
    low, high = 0.15, 0.40
    for _ in range(10):
        alpha = (low + high) / 2
        if best_gain(alpha, alpha + 1e-4, first_won_tie, size) > 0:
            high = alpha
        else:
            low = alpha
    return (low + high) / 2


def double_spend(q: float, confirmations: int, first_won_tie: int | None) -> float:
    """Chance that a miner with share `q` ever replaces a payment with this many confirmations.

    The miner starts its branch with the payment's block and never gives up. In a tie that it does
    not win, everybody keeps the public branch."""
    p, z = 1 - q, confirmations
    if first_won_tie is None:
        # catch[d]: chance to win from `d` blocks behind.
        catch = [(q / p) ** (d + 1) for d in range(z + 1)]
    else:
        catch = [(q / p) ** d for d in range(z + 2 + max(0, first_won_tie - z))]
        for _ in range(z, first_won_tie):  # the public branch is still too short for a won tie
            nearer, row = 1.0, []
            for behind in catch[1:]:
                nearer = q * nearer + p * behind
                row.append(nearer)
            catch = row
    total, left, chance = 0.0, 1.0, p**z
    for a in range(z + 1):  # blocks of the miner when the payment has its confirmations
        total += chance * catch[z - a]
        left -= chance
        chance *= (z + a) / (a + 1) * q
    return total + left


# --- 3. Changes of the hashrate ---------------------------------------------------------------


def expected_chain(
    lag: int, hashrate: Callable[[float], float], seconds: float
) -> list[tuple[float, float, float]]:
    """Each block at its expected time: (start, expected wait, relative difficulty)."""
    timestamps, now, blocks = [0], 0.0, []
    while now < seconds:
        difficulty = (ANCHOR + 1) / (next_target(timestamps, lag) + 1)
        wait = T * difficulty / hashrate(now)
        blocks.append((now, wait, difficulty))
        now += wait
        timestamps.append(max(int(now), timestamps[-1], mtp11(timestamps) + 1))
    return blocks


def hashrate_step(lag: int, factor: float) -> dict[str, float]:
    """The hashrate is multiplied by `factor` after 3 days and stays there."""
    start = 3 * 86_400
    blocks = expected_chain(lag, lambda t: 1.0 if t < start else factor, start + 60 * 86_400)
    after = [b for b in blocks if b[0] >= start]
    settled = next(b[0] for b in after if 0.9 * T <= b[1] <= 1.1 * T)
    waits = [b[1] for b in after]
    return {
        "days_to_within_10_percent": (settled - start) / 86_400,
        "longest_expected_wait_s": max(waits),
        "shortest_expected_wait_s": min(waits),
        # How far the wait passes 120 s on its way back.
        "overshoot_percent": 100 * (1 - min(waits) / T if factor < 1 else max(waits) / T - 1),
        "blocks_in_60_days": len(after),
    }


def pulsing_miner(lag: int, size: float, on_hours: float, off_hours: float) -> float:
    """Coins per unit of work of a miner who comes and goes, over those of the steady miners, minus 1.

    The steady miners have hashrate 1. Every block pays the same. The first 10 days do not count."""
    period = (on_hours + off_hours) * 3600
    blocks = expected_chain(
        lag, lambda t: 1 + size * (t % period < on_hours * 3600), 60 * 86_400
    )
    visitor = visitor_work = steady = steady_work = 0.0
    for start, wait, _ in blocks:
        if start < 10 * 86_400:
            continue
        on = size * (start % period < on_hours * 3600)
        steady += 1 / (1 + on)
        steady_work += wait
        visitor += on / (1 + on)
        visitor_work += on * wait
    return (visitor / visitor_work) / (steady / steady_work) - 1


# --- 4. False chains for a node whose peers are all hostile -----------------------------------


def false_chain_cost(lag: int, missing_days: float, fork_days: float = 30) -> float:
    """Work of a false chain that leaves the real one `fork_days` ago and ends now with
    `missing_days` of blocks too few, in real blocks (docs/p2p-wire.md section 10.2).

    Its first block jumps to the present. So a block is easy as soon as its reference block is
    that one or a later one."""
    total = 0.0
    for k in range(1, max(round((fork_days - missing_days) * 86_400 / T), 1) + 1):
        reference = k - 1 - lag  # the reference block is this false block, or a real one
        drift = fork_days * 86_400 - T * reference if reference > 0 else 0.0
        total += 2.0 ** (-drift / H)
    return total


# --- Report -----------------------------------------------------------------------------------


def build_report(trials: int, seed: int, lags: Sequence[int]) -> dict[str, Any]:
    report: dict[str, Any] = {"lags": list(lags), "trials": trials, "seed": seed}
    forks = []
    for length in (1, 2, 3, 6, 12, 31, 32):
        for false_times in (False, True):
            row: dict[str, Any] = {"length": length, "false_times": false_times}
            for lag in lags:
                rng = random.Random(f"{seed}/{lag}/{length}/{false_times}")
                row[str(lag)] = equal_length_forks(lag, length, false_times, trials, rng)
            forks.append(row)
    report["equal_length_forks"] = forks
    report["withholding"] = {
        str(lag): {
            "threshold": withholding_threshold(lag + 2, max(40, lag + 15)),
            "share_at_30_percent": best_share(0.30, lag + 2, max(40, lag + 15)),
        }
        for lag in lags
    }
    report["double_spend"] = [
        {"share": q, "confirmations": z, **{str(lag): double_spend(q, z, lag + 2) for lag in lags}}
        for q, z in ((0.1, 6), (0.2, 6), (0.3, 10), (0.3, 30), (0.4, 30), (0.4, 60))
    ]
    report["hashrate_steps"] = [
        {"factor": f, **{str(lag): hashrate_step(lag, f) for lag in lags}}
        for f in (0.01, 0.03, 0.1, 0.5, 2.0, 10.0, 100.0)
    ]
    pulses = []
    for size in (0.5, 1.0, 3.0, 10.0):
        row = {"size": size}
        for lag in lags:
            gains = [
                (pulsing_miner(lag, size, on, off), on, off)
                for on in PULSE_HOURS
                for off in PULSE_HOURS
            ]
            row[str(lag)] = max(gains)
        pulses.append(row)
    report["pulsing_miner"] = pulses
    report["false_chain"] = [
        {"missing_days": d, **{str(lag): false_chain_cost(lag, d) for lag in lags}}
        for d in (30, 20, 10, 6, 0)
    ]
    return report


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=2000)
    parser.add_argument("--seed", type=int, default=20270102)
    parser.add_argument("--lags", type=int, nargs="+", default=list(LAGS))
    args = parser.parse_args(argv)
    if args.trials < 1 or any(not 0 <= lag <= 100 for lag in args.lags):
        parser.error("--trials must be positive and every lag from 0 to 100")
    print(json.dumps(build_report(args.trials, args.seed, args.lags), indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
