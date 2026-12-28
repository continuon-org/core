#!/usr/bin/env python3
"""Reference model of the draft coin types in rfcs/proposals/003-coin-types.md.

It is not consensus code and nothing imports it. It exists so that every byte
layout, digest, weight and limit in that RFC can be recomputed:

    python3 scripts/coin_types.py

Signature checks are abstract: a "signature" here is only its 7,856 bytes, and
`unlock` returns the keys whose signatures a node would still have to verify.
"""

from __future__ import annotations

import functools
import hashlib
import itertools
from typing import NamedTuple

SIG = 7856
MAX_KEYS = 8
MAX_BRANCHES = 40
MAX_SENTENCES = 16  # what a signing device shows; not a consensus limit
U32, U64 = 2**32 - 1, 2**64 - 1
W_MAX = 2_097_152
SPENDABLE = 41 + 471  # wire bytes plus surcharge of one Spendable output


class Invalid(ValueError):
    """The bytes, or the spend, must be rejected."""


class Reader:
    def __init__(self, data: bytes):
        self.data, self.pos = data, 0

    def take(self, n: int) -> bytes:
        if self.pos + n > len(self.data):
            raise Invalid("truncated")
        self.pos += n
        return self.data[self.pos - n : self.pos]

    def uint(self, n: int) -> int:
        return int.from_bytes(self.take(n), "little")

    def end(self) -> None:
        if self.pos != len(self.data):
            raise Invalid("trailing bytes")


def sha3(data: bytes) -> bytes:
    return hashlib.sha3_256(data).digest()


def need(ok: bool, why: str) -> None:
    if not ok:
        raise Invalid(why)


def check_key(key: bytes) -> bytes:
    """`scheme_id || pk`, 33 bytes."""
    need(len(key) == 33 and key[0] in (1, 2), "scheme_id")
    return key


def check_signatures(signatures: tuple[bytes, ...], count: int) -> None:
    need(len(signatures) == count, "number of signatures")
    need(all(len(s) == SIG for s in signatures), "signature length")


# --- 0x01 shared custody -----------------------------------------------------


class Branch(NamedTuple):
    mask: int  # bit i: key i may sign
    threshold: int
    wait: int  # blocks since the coin was created


class Custody(NamedTuple):
    salt: bytes
    keys: tuple[bytes, ...]
    branches: tuple[Branch, ...]

    def check(self) -> Custody:
        need(len(self.salt) == 32, "salt")
        need(1 <= len(self.keys) <= MAX_KEYS, "number of keys")
        for key in self.keys:
            check_key(key)
        need(all(a < b for a, b in zip(self.keys, self.keys[1:])), "key order")
        need(1 <= len(self.branches) <= MAX_BRANCHES, "number of branches")
        for b in self.branches:
            need(0 < b.mask < 1 << len(self.keys), "key mask")
            need(1 <= b.threshold <= b.mask.bit_count(), "threshold")
            need(0 <= b.wait <= U32, "wait")
        order = [(b.mask, b.threshold) for b in self.branches]
        need(all(a < b for a, b in zip(order, order[1:])), "branch order")
        return self

    def params(self) -> bytes:
        self.check()
        out = self.salt + bytes([len(self.keys)]) + b"".join(self.keys)
        out += bytes([len(self.branches)])
        for b in self.branches:
            out += bytes([b.mask, b.threshold]) + b.wait.to_bytes(4, "little")
        return out

    def digest(self) -> bytes:
        return sha3(b"\x30\x01" + self.params())


class CustodyWitness(NamedTuple):
    policy: Custody
    branch: int
    signer_mask: int
    signatures: tuple[bytes, ...]

    def check(self) -> CustodyWitness:
        self.policy.check()
        need(0 <= self.branch < len(self.policy.branches), "branch index")
        b = self.policy.branches[self.branch]
        need(self.signer_mask & ~b.mask == 0, "signer outside the branch")
        need(self.signer_mask.bit_count() == b.threshold, "number of signers")
        check_signatures(self.signatures, b.threshold)
        return self

    def encode(self) -> bytes:
        self.check()
        head = b"\x01" + self.policy.params() + bytes([self.branch, self.signer_mask])
        return head + b"".join(self.signatures)

    def unlock(self, lock: bytes, height: int, created: int) -> tuple[int, list[bytes]]:
        """`(spend_branch_tag, keys that must have signed)` for a coin locked by `lock`."""
        self.check()
        need(self.policy.digest() == lock, "locking digest")
        need(created + self.policy.branches[self.branch].wait <= height, "wait")
        keys = self.policy.keys
        return self.branch, [k for i, k in enumerate(keys) if self.signer_mask >> i & 1]


def decode_custody(r: Reader) -> CustodyWitness:
    salt = r.take(32)
    n = r.uint(1)
    need(1 <= n <= MAX_KEYS, "number of keys")
    keys = tuple(r.take(33) for _ in range(n))
    m = r.uint(1)
    need(1 <= m <= MAX_BRANCHES, "number of branches")
    branches = tuple(Branch(r.uint(1), r.uint(1), r.uint(4)) for _ in range(m))
    policy = Custody(salt, keys, branches).check()
    branch, signer_mask = r.uint(1), r.uint(1)
    need(branch < m, "branch index")
    signatures = tuple(r.take(SIG) for _ in range(branches[branch].threshold))
    return CustodyWitness(policy, branch, signer_mask, signatures).check()


def useless_branches(branches: tuple[Branch, ...], keys: int) -> list[int]:
    """Branches a signing device refuses. Nodes do not check this.

    A branch is useless if every group of keys that can use it can also use
    some other branch with an equal or shorter wait. Branches that cover each
    other are all listed: the user removes one, and the device checks again.
    """
    groups = range(1, 1 << keys)

    def usable(b: Branch, group: int) -> bool:
        return (group & b.mask).bit_count() >= b.threshold

    return [
        i
        for i, b in enumerate(branches)
        if all(
            any(usable(o, g) and o.wait <= b.wait for j, o in enumerate(branches) if j != i)
            for g in groups
            if usable(b, g)
        )
    ]


class Sentence(NamedTuple):
    """One line on a signing device: "any `threshold` of these keys", for a
    two-group rule also "and any `threshold2` of those", after this wait."""

    mask: int
    threshold: int
    mask2: int  # 0 if the line is a single branch
    threshold2: int
    wait: int

    def check(self, keys: int) -> None:
        need(0 <= self.mask | self.mask2 < 1 << keys, "sentence key")
        need(0 <= self.wait <= U32, "sentence wait")
        need(1 <= self.threshold <= self.mask.bit_count(), "sentence threshold")
        need(self.mask & self.mask2 == 0, "groups share a key")
        low = 1 if self.mask2 else 0
        need(low <= self.threshold2 <= self.mask2.bit_count(), "sentence threshold")

    def branches(self) -> list[Branch]:
        """The branches that say exactly this."""
        if not self.mask2:
            return [Branch(self.mask, self.threshold, self.wait)]
        both = self.threshold + self.threshold2
        pairs = itertools.product(groups(self.mask, self.threshold), groups(self.mask2, self.threshold2))
        return [Branch(a | b, both, self.wait) for a, b in pairs]


def groups(mask: int, size: int) -> list[int]:
    """Every group of `size` keys out of `mask`."""
    bits = [1 << i for i in range(MAX_KEYS) if mask >> i & 1]
    return [sum(c) for c in itertools.combinations(bits, size)]


@functools.lru_cache(maxsize=None)
def two_group_rules(keys: int) -> list[tuple[Sentence, frozenset[Branch]]]:
    """Every two-group rule of more than one branch, without a wait, longest list first."""
    rules = []
    for a, b in itertools.product(range(1, 1 << keys), repeat=2):
        if a < b and not a & b:
            for t, u in itertools.product(range(1, a.bit_count() + 1), range(1, b.bit_count() + 1)):
                rule = Sentence(a, t, b, u, 0)
                rules.append((rule, frozenset(rule.branches())))
    return sorted((r for r in rules if len(r[1]) > 1), key=lambda r: (-len(r[1]), r[0]))


def find_sentences(policy: Custody) -> list[Sentence]:
    """The device's own search: always takes the longest two-group rule that fits."""
    found: list[Sentence] = []
    for wait in sorted({b.wait for b in policy.branches}):
        left = {b._replace(wait=0) for b in policy.branches if b.wait == wait}
        for rule, needed in two_group_rules(len(policy.keys)):
            if needed <= left:
                left -= needed
                found.append(rule._replace(wait=wait))
        found += [Sentence(b.mask, b.threshold, 0, 0, wait) for b in sorted(left)]
    return found


def sentences(policy: Custody, given: list[Sentence] | None = None) -> list[Sentence]:
    """What a signing device shows (RFC §6.1). Raises `Invalid` if it must refuse.

    `given` comes from a computer that may be dishonest. The device shows the
    shorter of that list and its own, so nobody can bury a branch in a long one.
    """
    policy.check()
    shown = find_sentences(policy)
    check_sentences(policy, shown)
    if given is not None:
        check_sentences(policy, given)
        shown = min(shown, given, key=len)
    need(len(shown) <= MAX_SENTENCES, "too long to read")
    return shown


def check_sentences(policy: Custody, shown: list[Sentence]) -> None:
    """The sentences must rebuild the branches byte for byte, each exactly once."""
    for s in shown:
        s.check(len(policy.keys))
    rebuilt = tuple(sorted(b for s in shown for b in s.branches()))
    same = policy._replace(branches=rebuilt)
    need(same.params() == policy.params(), "sentences say something else")


# --- 0x03 swap ---------------------------------------------------------------

CLAIM, REFUND, JOINT = 0, 1, 2


class Swap(NamedTuple):
    hash_lock: bytes
    claim_key: bytes
    refund_key: bytes
    refund_height: int

    def params(self) -> bytes:
        need(len(self.hash_lock) == 32, "hash lock")
        check_key(self.claim_key)
        check_key(self.refund_key)
        need(self.claim_key != self.refund_key, "equal keys")
        need(0 <= self.refund_height <= U64, "refund height")
        return (
            self.hash_lock
            + self.claim_key
            + self.refund_key
            + self.refund_height.to_bytes(8, "little")
        )

    def digest(self) -> bytes:
        return sha3(b"\x30\x03" + self.params())


class SwapWitness(NamedTuple):
    terms: Swap
    path: int
    secret: bytes  # 32 bytes for CLAIM, empty otherwise
    signatures: tuple[bytes, ...]

    def check(self) -> SwapWitness:
        need(self.path in (CLAIM, REFUND, JOINT), "path")
        need(len(self.secret) == (32 if self.path == CLAIM else 0), "secret length")
        check_signatures(self.signatures, 2 if self.path == JOINT else 1)
        return self

    def encode(self) -> bytes:
        self.check()
        head = b"\x03" + self.terms.params() + bytes([self.path])
        return head + self.secret + b"".join(self.signatures)

    def unlock(self, lock: bytes, height: int) -> tuple[int, list[bytes]]:
        self.check()
        t = self.terms
        need(t.digest() == lock, "locking digest")
        if self.path == CLAIM:
            need(hashlib.sha256(self.secret).digest() == t.hash_lock, "secret")
            return CLAIM, [t.claim_key]
        if self.path == REFUND:
            need(t.refund_height <= height, "refund height")
            return REFUND, [t.refund_key]
        return JOINT, [t.claim_key, t.refund_key]


def decode_swap(r: Reader) -> SwapWitness:
    terms = Swap(r.take(32), r.take(33), r.take(33), r.uint(8))
    terms.params()
    path = r.uint(1)
    need(path in (CLAIM, REFUND, JOINT), "path")
    secret = r.take(32) if path == CLAIM else b""
    count = 2 if path == JOINT else 1
    return SwapWitness(terms, path, secret, tuple(r.take(SIG) for _ in range(count))).check()


# --- 0x04 payout list (trial) ------------------------------------------------

UNFOLD, OPEN, SWEEP = 0, 1, 2


def outputs_digest(outputs: list[bytes]) -> bytes:
    """The `0x25` sighash sub-digest (wave 2 §4.4.1) of encoded outputs. That
    file needs at least one output. The empty list is new, for the open path."""
    return sha3(b"\x25" + len(outputs).to_bytes(4, "little") + b"".join(outputs))


class Payout(NamedTuple):
    outputs: bytes  # an outputs_digest
    sweep_key: bytes
    sweep_height: int

    def digest(self) -> bytes:
        check_key(self.sweep_key)
        need(len(self.outputs) == 32 and 0 <= self.sweep_height <= U64, "payout fields")
        tail = self.sweep_key + self.sweep_height.to_bytes(8, "little")
        return sha3(b"\x30\x04" + self.outputs + tail)


class PayoutWitness(NamedTuple):
    path: int
    sweep_key: bytes
    sweep_height: int
    swept_outputs: bytes = b""  # an outputs_digest for SWEEP, empty otherwise
    signatures: tuple[bytes, ...] = ()

    def check(self) -> PayoutWitness:
        need(self.path in (UNFOLD, OPEN, SWEEP), "path")
        check_key(self.sweep_key)
        need(0 <= self.sweep_height <= U64, "sweep height")
        need(len(self.swept_outputs) == (32 if self.path == SWEEP else 0), "swept digest")
        check_signatures(self.signatures, 1 if self.path == SWEEP else 0)
        return self

    def encode(self) -> bytes:
        self.check()
        head = bytes([4, self.path]) + self.sweep_key + self.sweep_height.to_bytes(8, "little")
        return head + self.swept_outputs + b"".join(self.signatures)

    def unlock(
        self,
        lock: bytes,
        height: int,
        *,
        tx_outputs: list[bytes],
        inputs: int = 1,
        min_spend_height: int = 0,
        min_age: int = 0,
    ) -> list[bytes]:
        """Keys that must have signed. Only an unfold is limited to one input."""
        self.check()
        need(1 <= inputs <= 1024, "number of inputs")
        need(1 <= len(tx_outputs) <= 1024, "number of outputs")
        committed = self.swept_outputs
        if self.path == UNFOLD:
            need(inputs == 1 and min_spend_height == 0 and min_age == 0, "unfold shape")
            committed = outputs_digest(tx_outputs)
        elif self.path == OPEN:
            committed = outputs_digest([])
        else:
            need(self.sweep_height <= height, "sweep height")
        coin = Payout(committed, self.sweep_key, self.sweep_height)
        need(coin.digest() == lock, "locking digest")
        return [self.sweep_key] if self.path == SWEEP else []


def decode_payout(r: Reader) -> PayoutWitness:
    path, sweep_key, sweep_height = r.uint(1), r.take(33), r.uint(8)
    if path != SWEEP:
        return PayoutWitness(path, sweep_key, sweep_height).check()
    return PayoutWitness(path, sweep_key, sweep_height, r.take(32), (r.take(SIG),)).check()


# --- sizes and limits --------------------------------------------------------


def custody_witness_len(keys: int, branches: int, signatures: int) -> int:
    return 37 + 33 * keys + 6 * branches + SIG * signatures


SINGLE_WITNESS = 7890
CLAIM_WITNESS = 1 + 106 + 1 + 32 + SIG
REFUND_WITNESS = 1 + 106 + 1 + SIG
JOINT_WITNESS = 1 + 106 + 1 + 2 * SIG
UNFOLD_WITNESS = 1 + 1 + 33 + 8  # template, path, sweep key, sweep height
SWEEP_WITNESS = UNFOLD_WITNESS + 32 + SIG


def compact(n: int) -> int:
    return 1 if n < 253 else 3


def spend_weight(witnesses: list[int], outputs: int = 1) -> int:
    n = len(witnesses)
    base = 1 + 4 + 8 + compact(n) + 40 * n + compact(outputs)
    return base + SPENDABLE * outputs + compact(n) + sum(witnesses)


def max_signatures_per_block() -> int:
    """Most signature checks in one valid block, over every mix of 0x00, 0x01 and 0x03.

    One Spend with one empty BurnData output beside a coinbase without outputs.
    A single Spend is the cheapest frame, because every further one adds bytes.
    """
    room = W_MAX - 144 - 1 - 12 - (13 + 1 + 1 + 10 + 1)
    kinds = [(40 + SINGLE_WITNESS, 1), (40 + JOINT_WITNESS, 2)]
    kinds += [(40 + custody_witness_len(k, 1, k), k) for k in range(1, MAX_KEYS + 1)]
    best = [0]
    while best[-1] <= room:
        s = len(best)
        best.append(min(best[s - k] + w for w, k in kinds if k <= s))
    return len(best) - 2


def max_open_inputs_per_block() -> int:
    """Most 0x04 open inputs in one valid block: Spends of up to 1,024 inputs,
    each with one empty BurnData output."""

    def weight(n: int) -> int:
        return 13 + compact(n) + 1 + 10 + compact(n) + n * (40 + UNFOLD_WITNESS)

    room = W_MAX - 144 - 1 - 12
    full, rest = divmod(room, weight(1024))
    return full * 1024 + max(n for n in range(1024) if n == 0 or weight(n) <= rest)


def spendables_with_open_inputs() -> int:
    """Most new `Spendable` outputs in one valid block with 0x04 open inputs: a
    coinbase and three Spends with one open input each, of up to 1,024 outputs."""
    room = W_MAX - 144 - 1 - (11 + 3) - 3 * (13 + 1 + 40 + 3 + 1 + UNFOLD_WITNESS)
    return min(room // SPENDABLE, 4 * 1024)


# --- wallet rules, not consensus ---------------------------------------------


SALT_LABEL = "CTN-WALLET-SALT-V1"
NETWORKS = (0, 1, 2)  # docs/wallet-format.md
POLICY_LABEL = "CTN-WALLET-POLICY-V1"


def wallet_salt(salt_secret: bytes, network: int, branch: int, index: int) -> bytes:
    """The salt that every device derives itself (RFC §4.4)."""
    need(len(salt_secret) == 32, "salt secret")
    need(network in NETWORKS, "network")
    need(branch in (0, 1) and 0 <= index <= 9_999, "address path")
    path = bytes([network, branch]) + index.to_bytes(4, "little")
    return hashlib.shake_256(SALT_LABEL.encode() + salt_secret + path).digest(32)


def policy_code(salt_secret: bytes, network: int, policy: Custody) -> bytes:
    """What the screens of all devices must show alike (RFC §6.1)."""
    need(len(salt_secret) == 32, "salt secret")
    need(network in NETWORKS, "network")
    rest = policy.params()[32:]  # keys and branches, without the salt
    return hashlib.shake_256(POLICY_LABEL.encode() + salt_secret + bytes([network]) + rest).digest(32)


# --- worked examples of the RFC ----------------------------------------------


def key(scheme: int, byte: int) -> bytes:
    return bytes([scheme]) + bytes([byte]) * 32


EX_CUSTODY = Custody(
    salt=b"\x5a" * 32,
    keys=(key(1, 0xA1), key(1, 0xA2), key(2, 0xB1), key(2, 0xB2)),
    # A1+B1, A2+B1, A1+B2 at once; any 1 of A2, B2 after 262,980 blocks.
    branches=(
        Branch(0b0101, 2, 0),
        Branch(0b0110, 2, 0),
        Branch(0b1001, 2, 0),
        Branch(0b1010, 1, 262_980),
    ),
)
# Any 3 of 6 owners and any 1 of 2 checkers: the only two-group rule with 40 branches.
EX_TWO_GROUPS = Sentence(0b0011_1111, 3, 0b1100_0000, 1, 0)
EX_LONGEST = Custody(
    salt=b"\x5a" * 32,
    keys=tuple(key(1, i) for i in range(0xA1, 0xA7)) + (key(2, 0xB1), key(2, 0xB2)),
    branches=tuple(sorted(EX_TWO_GROUPS.branches())),
)
EX_SECRET = b"\x07" * 32
EX_SWAP = Swap(hashlib.sha256(EX_SECRET).digest(), key(1, 0xC1), key(2, 0xD1), 100_000)
EX_OUTPUT = b"\x00" + (9_000).to_bytes(8, "little") + b"\xcc" * 32
EX_PAYOUT = Payout(outputs_digest([EX_OUTPUT]), key(1, 0xE1), 200_000)


EX_SALT_SECRET = b"\x42" * 32


def quotes() -> list[str]:
    """Rows and phrases of the RFC that hold a computed value, built from the
    model. `test_coin_types.py` requires each one, word for word, in the text."""

    def n(value: int) -> str:
        return f"{value:,}"

    def row(name: str, witness: int) -> str:
        return f"| {name} | {n(witness)} | {n(spend_weight([witness]))} |"

    preimage = 2 + 32 + 2 + 33 * MAX_KEYS + 6 * MAX_BRANCHES
    swap_params = len(EX_SWAP.params())
    checks = max_signatures_per_block()
    return [
        f"| `key_count` = `n` | 1 | `1..={MAX_KEYS}` |",
        f"| `branch_count` = `m` | 1 | `1..={MAX_BRANCHES}` |",
        f"`params` is {swap_params} bytes. With the two tag bytes, "
        f"the hash input is {swap_params + 2} bytes",
        row("`0x00` single key, for comparison", SINGLE_WITNESS),
        row("`0x01`, one key", custody_witness_len(1, 1, 1)),
        row("`0x01`, 2 of 3", custody_witness_len(3, 1, 2)),
        row(
            "`0x01`, three devices: 4 keys, 3 branches, 2 signatures",
            custody_witness_len(4, 3, 2),
        ),
        row("`0x01`, 3 of 5", custody_witness_len(5, 1, 3)),
        row("`0x03`, claim", CLAIM_WITNESS),
        row("`0x03`, refund", REFUND_WITNESS),
        row("`0x03`, joint", JOINT_WITNESS),
        f"A custody witness is `{custody_witness_len(0, 0, 0)} + 33n + 6m + "
        f"{n(SIG)} × threshold` bytes",
        f"The largest `0x01` hash input is {preimage} bytes, or {preimage // 136 + 1} Keccak permutations",
        f"0 or {MAX_BRANCHES + 1} branches",
        f"more than {MAX_KEYS} keys or {MAX_BRANCHES} branches",
        f"more than {MAX_SENTENCES} sentences",
        f"a block can hold at most {checks} signature checks",
        f"Weight. At most {checks} checks",
        f"Raise the limit from 264 to {checks} signature checks",
        f"whose limit becomes {checks} and needs a statement of its own",
        f"`locking_digest = {EX_CUSTODY.digest().hex()}`",
        f"`locking_digest = {EX_LONGEST.digest().hex()}`",
        f"`hash_lock = {EX_SWAP.hash_lock.hex()}`",
        f"`locking_digest = {EX_SWAP.digest().hex()}`",
        f'salt = SHAKE256("{SALT_LABEL}" ‖ salt_secret ‖ network ‖ branch ‖ index), 32 bytes',
        f'policy_code = SHAKE256("{POLICY_LABEL}" ‖ salt_secret ‖ network ‖ n ‖ keys ‖ m ‖ branches)',
        f"`salt = {wallet_salt(EX_SALT_SECRET, 1, 0, 7).hex()}`",
        f"`policy_code = {policy_code(EX_SALT_SECRET, 1, EX_CUSTODY).hex()}`",
        f"`params` is {32 + 33 + 8} bytes",
        f"sweep_height(8)`, which is {UNFOLD_WITNESS} bytes",
        f"The digest of the empty list is `{outputs_digest([]).hex()}`",
        f"`outputs_digest = {EX_PAYOUT.outputs.hex()}`",
        f"`locking_digest = {EX_PAYOUT.digest().hex()}`",
        f"An open input weighs {40 + UNFOLD_WITNESS}. "
        f"A block could hold about {n(max_open_inputs_per_block())} of them",
        f"such a block can create {n(spendables_with_open_inputs())}",
        f"A sweep weighs {n(spend_weight([SWEEP_WITNESS]))}.",
    ]


if __name__ == "__main__":
    print("\n".join(quotes()))
