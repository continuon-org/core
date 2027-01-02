#!/usr/bin/env python3
"""Vectors, sizes and toy attacks for rfcs/proposals/003-two-hash-families.md.

It is not consensus code and nothing imports it:

    python3 scripts/two_hash_families.py

It first rebuilds published vectors of rfcs/specs/wave2-tier1-consensus.md, so a
wrong encoder stops here. `test_two_hash_families.py` requires the printed rows
in the text and runs the toy attacks.
"""

from __future__ import annotations

import hashlib
from typing import Callable, NamedTuple

Hash = Callable[[bytes], bytes]

# One whole SHA-256 block, so it costs no extra work once it is precomputed.
PREFIX = b"Continuon rules: second hash family, SHA-256, version 1 --------"
W_MAX = 2_097_152
SLH_WITNESS = 7_890


def K(b: bytes) -> bytes:
    return hashlib.sha3_256(b).digest()


def S(b: bytes) -> bytes:
    return hashlib.sha256(PREFIX + b).digest()


def u32(n: int) -> bytes:
    return n.to_bytes(4, "little")


def u64(n: int) -> bytes:
    return n.to_bytes(8, "little")


def compact(n: int) -> bytes:
    if n < 253:
        return bytes([n])
    return b"\xfd" + n.to_bytes(2, "little")


# --- outputs and locks --------------------------------------------------------

LOCK_BYTES = {0x00: 32, 0x02: 32, 0x03: 64}  # SHA-3, SHA-2, both (SHA-3 first)


def spendable(tag: int, amount: int, lock_bytes: bytes) -> bytes:
    assert len(lock_bytes) == LOCK_BYTES[tag]
    return bytes([tag]) + u64(amount) + lock_bytes


def burn(amount: int, payload: bytes) -> bytes:
    return b"\1" + u64(amount) + compact(len(payload)) + payload


def lock(tag: int, template: int, params: bytes) -> bytes:
    body = bytes([0x30, template]) + params
    return {0x00: K(body), 0x02: S(body), 0x03: K(body) + S(body)}[tag]


class Coin(NamedTuple):
    txid: bytes
    vout: int
    age: int
    amount: int
    tag: int
    lock: bytes
    origin: bytes  # S(0x10 || BaseTx that made it); stored for tags 0x02 and 0x03


# --- signed message -----------------------------------------------------------


def message(H: Hash, genesis: bytes, coins, outputs, index: int, scheme: int, draft: bool) -> bytes:
    def sub(tag: int, elements: list[bytes]) -> bytes:
        return H(bytes([tag]) + u32(len(elements)) + b"".join(elements))

    def name(c: Coin) -> bytes:
        plain = c.txid + u32(c.vout)
        if not draft or H is not S:
            return plain
        return plain + (bytes(32) if c.tag == 0 else c.origin)

    total = sum(c.amount for c in coins)
    paid = sum(int.from_bytes(o[1:9], "little") for o in outputs)
    digests = [
        sub(0x21, [name(c) for c in coins]),
        sub(0x22, [u64(c.amount) for c in coins]),
        sub(0x23, [(bytes([c.tag]) if draft else b"") + c.lock for c in coins]),
        sub(0x24, [u32(c.age) for c in coins]),
        sub(0x25, outputs),
    ]
    pre = b"\x20" + genesis + u32(1) + u64(0) + b"".join(digests)
    pre += u64(total) + u64(total - paid) + u32(index) + bytes([scheme, 0, 0])
    assert len(pre) == 228
    return H(pre)


# --- header -------------------------------------------------------------------


def tree(H: Hash, ids: list[bytes]) -> bytes:
    width = 1
    while width < len(ids):
        width *= 2
    level = [H(b"\0" + i) for i in ids] + [H(b"\2")] * (width - len(ids))
    while len(level) > 1:
        level = [H(b"\1" + level[i] + level[i + 1]) for i in range(0, len(level), 2)]
    return level[0]


def header(roots: tuple[bytes, bytes]) -> bytes:
    """A header at time 0 with no parent, as in the G vectors."""
    h = bytes(64) + roots[0] + roots[1] + u64(0) + u32(0x20100000) + u32(1)
    assert len(h) == 144
    return h


def roots_today(txs):
    ids = [K(b"\x10" + b) for b, _ in txs]
    wids = [K(b"\x12" + i + K(b"\x11" + w)) for i, (_, w) in zip(ids, txs)]
    n = u64(len(txs))
    return K(b"\3" + n + tree(K, ids)), K(b"\4" + n + tree(K, wids))


def roots_draft(txs, parent: bytes = bytes(144)):
    n = u64(len(txs))

    def two(H: Hash) -> bytes:
        return tree(H, [H(b"\x10" + b) for b, _ in txs]) + tree(H, [H(b"\x11" + w) for _, w in txs])

    return K(b"\3" + n + two(K)), S(b"\4" + n + two(S) + parent)


def coinbase(height: int, tag: bytes = b"") -> bytes:
    return b"\0" + u64(height) + compact(len(tag)) + tag + compact(0)


G0 = [(coinbase(0), b"\0")]
GENESIS = K(b"\6" + header(roots_draft(G0)))


def check_published() -> None:
    """Wave 2's own G-0, G-2 and S-1 vectors."""
    def same(got: bytes, want: str) -> None:
        assert got.hex() == want, (got.hex(), want)

    g0 = K(b"\6" + header(roots_today(G0)))
    same(g0, "1ce1c3569331b2e18dc02c15bc65163edba6048f3d095e7894cf938d50560ad3")
    tag = b"CTN1" + bytes(range(0x20)) + bytes(range(0xA0, 0xC0))
    g2 = roots_today([(coinbase(0, tag), b"\0")])
    same(g2[0], "e11bae927f925f21aaa7a0a66102567c409fd0bc8ae0049feecfbd57f8c98f21")
    same(g2[1], "55701e7338d23c99df3ef391c6641c230f5658b85e1e6b42010a968a1bb0b40a")
    coins = [
        Coin(b"\x11" * 32, 0, 0, 5000, 0, b"\xaa" * 32, b""),
        Coin(b"\x22" * 32, 3, 720, 7000, 0, b"\xbb" * 32, b""),
    ]
    outputs = [spendable(0, 9000, b"\xcc" * 32), burn(1000, b"pqr")]
    same(
        message(K, g0, coins, outputs, 1, 1, draft=False),
        "359b5ea82230ca8e58be341f4ef1255059bf0ba8c139824c90cb27c2bb549ae0",
    )


def three_devices() -> bytes:
    """Devices 1, 2 and 3 hold A1, B1 and A2 with B2. Branches A1+B1, A2+B1, A1+B2."""
    keys = [b"\1" + b"\xa1" * 32, b"\1" + b"\xa2" * 32, b"\2" + b"\xb1" * 32, b"\2" + b"\xb2" * 32]
    masks = [0b0101, 0b0110, 0b1001]
    branches = b"".join(bytes([m, 2]) + u32(0) for m in masks)
    return b"\x5a" * 32 + bytes([4]) + b"".join(keys) + bytes([3]) + branches


def vectors() -> list[str]:
    roots = roots_draft(G0)
    both = lock(3, 1, three_devices())
    coins = [
        Coin(b"\x11" * 32, 0, 0, 5000, 2, lock(2, 0, b"\1" + b"\xe1" * 32), b"\x33" * 32),
        Coin(b"\x22" * 32, 3, 720, 7000, 3, both, b"\x44" * 32),
    ]
    outputs = [spendable(3, 9000, both), burn(1000, b"pqr")]
    table = [
        ("`G-0` `tx_merkle_root`", roots[0]),
        ("`G-0` `witness_commitment_root`", roots[1]),
        ("`G-0` `block_id`", GENESIS),
        ("`O-1` origin of a coinbase at height 1 without outputs or tag", S(b"\x10" + coinbase(1))),
        ("`L-1` `0x02` lock of the key `01 ‖ [0xe1; 32]`", coins[0].lock),
        ("`L-2` SHA-2 half of the `0x03` lock of the three devices", both[32:]),
        ("`S-2` message, SHA-2 key", message(S, GENESIS, coins, outputs, 1, 1, draft=True)),
        ("`S-2` message, SHAKE key", message(K, GENESIS, coins, outputs, 1, 2, draft=True)),
    ]
    return [f"| {name} | `{value.hex()}` |" for name, value in table]


# --- sizes --------------------------------------------------------------------

# Stored: outpoint, amount, one 32-byte lock, height, flag, checksum. Weight 512.
STORED = 36 + 8 + 32 + 8 + 1 + 4


def coin_weight(tag: int) -> int:
    """The same weight for each stored byte as today."""
    return -(-512 * stored(tag) // STORED)


def stored(tag: int) -> int:
    return STORED + (LOCK_BYTES[tag] - 32) + (0 if tag == 0 else 32)


def payment(tag: int, witness: int) -> tuple[int, int, int]:
    """Bytes, weight and number in a block, for one input and two outputs."""
    out = 9 + LOCK_BYTES[tag]
    size = 1 + 4 + 8 + 1 + 40 + 1 + 2 * out + 1 + witness
    weight = size + 2 * (coin_weight(tag) - out)
    return size, weight, (W_MAX - 144 - 1 - 524) // weight


def size_rows() -> list[str]:
    names = {0x00: "`0x00`, SHA-3 lock (today's)", 0x02: "`0x02`, SHA-2 lock", 0x03: "`0x03`, both locks"}
    rows = []
    for tag, name in names.items():
        out = 9 + LOCK_BYTES[tag]
        rows.append(f"| {name} | {out} B | {stored(tag)} B | {coin_weight(tag)} |")
    return rows


def payment_rows() -> list[str]:
    devices = 37 + 33 * 4 + 6 * 3 + 7856 * 2
    table = [
        ("One key, `0x00` coins (today)", 0x00, SLH_WITNESS),
        ("One SHA-2 key, `0x02` coins", 0x02, SLH_WITNESS),
        ("Three devices, `0x00` coins", 0x00, devices),
        ("Three devices, `0x03` coins", 0x03, devices),
    ]
    rows = []
    for name, tag, witness in table:
        size, weight, n = payment(tag, witness)
        rows.append(f"| {name} | {size:,} B | {weight:,} | {n} |")
    return rows


def main() -> None:
    check_published()
    print("\n".join(size_rows() + [""] + payment_rows() + [""] + vectors()))
    print(f"a node without old signatures: {64 * 262_980 / 1e6:.0f} MB a year")
    print(f"a light client that checks the second link: {72 * 262_980 / 1e6:.0f} MB a year more")


if __name__ == "__main__":
    main()
