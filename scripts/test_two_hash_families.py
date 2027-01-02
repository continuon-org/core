"""Vectors, sizes and toy attacks for rfcs/proposals/003-two-hash-families.md.

The attacks run on a toy chain whose SHA-3 is broken on purpose: payments are
named by two bytes of it, so a second payment with a given name is easy to find.
SHA-2 stays whole. A toy signature is the pair (owner, message).
"""

import hashlib
import unittest
from pathlib import Path
from typing import NamedTuple

import two_hash_families as thf

RFC = Path(__file__).resolve().parents[1] / "rfcs/proposals/003-two-hash-families.md"


class Text(unittest.TestCase):
    def test_published_vectors(self):
        thf.check_published()

    def test_text_has_the_rows(self):
        text = RFC.read_text(encoding="utf-8")
        for row in thf.size_rows() + thf.payment_rows() + thf.vectors():
            self.assertIn(row, text)
        self.assertIn(thf.PREFIX.decode(), text)

    def test_branches_cover_both_families(self):
        params = thf.three_devices()
        families = [params[33 + 33 * i] for i in range(4)]
        for j in range(3):
            mask, threshold = params[166 + 6 * j], params[167 + 6 * j]
            members = [families[i] for i in range(4) if mask >> i & 1]
            self.assertEqual(threshold, 2)
            self.assertEqual(sorted(members), [1, 2])


class Separation(unittest.TestCase):
    def test_prefix(self):
        self.assertEqual(len(thf.PREFIX), 64)
        # FIPS 205 pads PK.seed with 48 zero bytes to a whole block, and in pure
        # mode puts two zero bytes before the message, at offset 48 of H_msg.
        self.assertNotIn(0, thf.PREFIX)
        # HMAC blocks of a 16-byte key end in 48 bytes of 0x36 or of 0x5c.
        self.assertNotIn(thf.PREFIX[16:], (b"\x36" * 48, b"\x5c" * 48))

    def test_S_is_sha256_of_the_prefixed_input(self):
        text = b"Continuon rules: second hash family, SHA-256, version 1 --------\x10abc"
        self.assertEqual(thf.S(b"\x10abc"), hashlib.sha256(text).digest())

    def test_lock_order_and_tag(self):
        coins = [thf.Coin(b"\1" * 32, 0, 0, 1000, 2, b"\2" * 32, b"\3" * 32)]
        out = [thf.spendable(0, 1000, bytes(32))]

        def msg(H, **change):
            changed = [coins[0]._replace(**change)]
            return thf.message(H, thf.GENESIS, changed, out, 0, 1, draft=True)

        self.assertNotEqual(msg(thf.S), msg(thf.S, origin=b"\4" * 32))
        self.assertEqual(msg(thf.K), msg(thf.K, origin=b"\4" * 32))
        self.assertNotEqual(msg(thf.S), msg(thf.S, tag=0))


# --- the toy chain --------------------------------------------------------------


class Out(NamedTuple):
    owner: str
    amount: int


class Pay(NamedTuple):
    inputs: tuple  # ((name, vout), ...)
    outputs: tuple
    salt: int = 0  # bytes that the attacker may choose


class ToyCoin(NamedTuple):
    out: Out
    origin: bytes


def weak(pay: Pay) -> bytes:
    return hashlib.sha3_256(repr(pay).encode()).digest()[:2]


def strong(data) -> bytes:
    return hashlib.sha256(repr(data).encode()).digest()


def collide(pay: Pay, name: bytes) -> Pay:
    """A payment like `pay` with the given name. Possible only because SHA-3 is broken here."""
    return next(p for p in (pay._replace(salt=s) for s in range(1, 10**7)) if weak(p) == name)


class Chain:
    def __init__(self, with_origin: bool):
        self.with_origin = with_origin
        self.coins: dict = {}
        self.spent: list = []  # (name of the coin, the coin, payment)

    def message(self, pay: Pay, coins) -> bytes:
        origins = [c.origin for c in coins] if self.with_origin else []
        return strong((pay, [c.out for c in coins], origins))

    def sign(self, pay: Pay):
        coins = [self.coins[i] for i in pay.inputs]
        return [(c.out.owner, self.message(pay, coins)) for c in coins]

    def sign_child(self, parent: Pay, child: Pay):
        """Sign for an output of a payment that is not on the chain yet."""
        coin = ToyCoin(parent.outputs[child.inputs[0][1]], strong(parent))
        return [(coin.out.owner, self.message(child, [coin]))]

    def mint(self, out: Out, salt: int):
        pay = Pay((), (out,), salt)
        self.coins[(weak(pay), 0)] = ToyCoin(out, strong(pay))
        return weak(pay), 0

    def confirm(self, pay: Pay, signatures) -> bool:
        coins = [self.coins.get(i) for i in pay.inputs]
        if None in coins:
            return False
        message = self.message(pay, coins)
        if [(c.out.owner, message) for c in coins] != signatures:
            return False
        made = {(weak(pay), v): ToyCoin(o, strong(pay)) for v, o in enumerate(pay.outputs)}
        if any(i in self.coins for i in made):
            return False
        for i, coin in zip(pay.inputs, coins):
            self.spent.append((i, coin, pay))
            del self.coins[i]
        self.coins.update(made)
        return True

    def has(self, owner: str) -> int:
        return sum(c.out.amount for c in self.coins.values() if c.out.owner == owner)


class RepeatedName(unittest.TestCase):
    def dead_child(self, with_origin: bool) -> Chain:
        """Alice signs a payment and a child of it. The payment never confirms."""
        chain = Chain(with_origin)
        savings = chain.mint(Out("alice", 100), 1)
        first = Pay((savings,), (Out("mallory", 1), Out("alice change", 99)))
        child = Pay(((weak(first), 1),), (Out("mallory", 98), Out("alice", 1)))
        child_signature = chain.sign_child(first, child)
        # Mallory gives Alice an invoice whose bytes make the second payment
        # take the name of the first. Alice uses her change address again,
        # because it never appeared on the chain.
        second = collide(first, weak(first))
        self.assertNotEqual(first, second)
        self.assertTrue(chain.confirm(second, chain.sign(second)))
        chain.confirm(child, child_signature)
        return chain

    def test_dead_child_comes_back_without_the_origin(self):
        self.assertEqual(self.dead_child(False).has("mallory"), 1 + 98)

    def test_origin_keeps_the_dead_child_dead(self):
        chain = self.dead_child(True)
        self.assertEqual(chain.has("mallory"), 1)
        self.assertEqual(chain.has("alice change"), 99)

    def old_name(self):
        """Mallory pays Alice with a coin whose name was spent long ago."""
        chain = Chain(True)
        early = chain.mint(Out("mallory", 1), 1)
        gone = Pay((early,), (Out("mallory", 1),))
        self.assertTrue(chain.confirm(gone, chain.sign(gone)))
        money = chain.mint(Out("mallory", 100), 2)
        fund = collide(Pay((money,), (Out("alice", 100),)), early[0])
        self.assertTrue(chain.confirm(fund, chain.sign(fund)))
        return chain, early

    def test_wallet_must_compare_origins_not_names(self):
        chain, name = self.old_name()
        mine = chain.coins[name]
        by_name = [p for i, _, p in chain.spent if i == name]
        by_coin = [p for i, c, p in chain.spent if (i, c.origin) == (name, mine.origin)]
        self.assertTrue(by_name)  # "another payment spent this coin": wrong
        self.assertFalse(by_coin)  # it is still unspent

    def test_same_payment_twice_replays_even_with_the_origin(self):
        """What is left, and why a wallet must not count such a coin."""
        chain = Chain(True)
        name = chain.mint(Out("mallory", 100), 1)
        fund = Pay((name,), (Out("alice", 100),))
        self.assertTrue(chain.confirm(fund, chain.sign(fund)))
        spend = Pay(((weak(fund), 0),), (Out("bob", 100),))
        signature = chain.sign(spend)
        self.assertTrue(chain.confirm(spend, signature))
        # Free the name of Alice's payment to Bob, then repeat everything.
        bob = Pay(((weak(spend), 0),), (Out("bob", 100),), 7)
        self.assertTrue(chain.confirm(bob, chain.sign(bob)))
        other = chain.mint(Out("mallory", 100), 2)
        again = collide(Pay((other,), (Out("mallory", 100),)), name[0])
        self.assertTrue(chain.confirm(again, chain.sign(again)))
        self.assertTrue(chain.confirm(fund, chain.sign(fund)))
        self.assertTrue(chain.confirm(spend, signature))
        # Only Mallory's second 100 moved. Alice and Bob lost nothing they had.
        self.assertEqual((chain.has("mallory"), chain.has("bob")), (0, 200))


if __name__ == "__main__":
    unittest.main()
