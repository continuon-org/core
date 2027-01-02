#!/usr/bin/env python3
"""Tests of the reference model behind rfcs/proposals/003-coin-types.md."""

import hashlib
import itertools
import math
import random
import unittest
from pathlib import Path
from unittest import mock

import coin_types as ct
from coin_swap_search import FIRST_DRAFT, JOINT_RULE, find_loss

RFC = Path(__file__).resolve().parents[1] / "rfcs" / "proposals" / "003-coin-types.md"
S = b"\x99" * ct.SIG
P = ct.EX_PAYOUT
PAYOUT_WITNESSES = (
    ct.PayoutWitness(0, P.sweep_key, P.sweep_height),
    ct.PayoutWitness(1, P.sweep_key, P.sweep_height),
    ct.PayoutWitness(2, P.sweep_key, P.sweep_height, P.outputs, (S,)),
)
A, B, C = ct.key(1, 0x01), ct.key(1, 0x02), ct.key(2, 0x01)


def custody(*branches, keys=(A, B, C)):
    return ct.Custody(b"\0" * 32, tuple(keys), tuple(ct.Branch(*b) for b in branches))


def decode(data):
    r = ct.Reader(data)
    tag = r.uint(1)
    w = {1: ct.decode_custody, 3: ct.decode_swap, 4: ct.decode_payout}[tag](r)
    r.end()
    return w


class Figures(unittest.TestCase):
    def test_rfc_states_every_computed_row(self):
        text = RFC.read_text(encoding="utf-8")
        for quote in ct.quotes():
            self.assertIn(quote, text)
        overview = (RFC.parents[1] / "003-pq-cryptography-and-privacy.md").read_text(encoding="utf-8")
        self.assertIn(f"up to {ct.MAX_BRANCHES} branches", overview)

    def test_digests_from_bytes_written_out(self):
        def h(hexa):
            return hashlib.sha3_256(bytes.fromhex(hexa)).hexdigest()

        year = "44030400"  # 262,980 = 0x040344
        self.assertEqual(
            ct.EX_CUSTODY.digest().hex(),
            h(
                "3001" + "5a" * 32 + "04"
                + "01" + "a1" * 32 + "01" + "a2" * 32 + "02" + "b1" * 32 + "02" + "b2" * 32
                + "04" + "050200000000" + "060200000000" + "090200000000" + "0a01" + year
            ),
        )
        lock = hashlib.sha256(b"\x07" * 32).hexdigest()
        self.assertEqual(
            ct.EX_SWAP.digest().hex(),
            h("3003" + lock + "01" + "c1" * 32 + "02" + "d1" * 32 + "a086010000000000"),
        )
        outputs = h("25" + "01000000" + "00" + "2823000000000000" + "cc" * 32)
        self.assertEqual(
            ct.EX_PAYOUT.digest().hex(),
            h("3004" + outputs + "01" + "e1" * 32 + "400d030000000000"),
        )

    def test_witness_lengths_match_encodings(self):
        w = ct.CustodyWitness(ct.EX_CUSTODY, 0, 0b0101, (S, S)).encode()
        self.assertEqual(len(w), ct.custody_witness_len(4, 4, 2))
        for path, secret, n in ((0, b"\x07" * 32, 7996), (1, b"", 7964), (2, b"", 15820)):
            sigs = (S,) * (2 if path == 2 else 1)
            self.assertEqual(len(ct.SwapWitness(ct.EX_SWAP, path, secret, sigs).encode()), n)
        for witness, n in zip(PAYOUT_WITNESSES, (43, 43, 7_931)):
            self.assertEqual(len(witness.encode()), n)
        self.assertEqual((ct.UNFOLD_WITNESS, ct.SWEEP_WITNESS), (43, 7_931))

    def test_known_wave2_weights(self):
        self.assertEqual(ct.spend_weight([ct.SINGLE_WITNESS]), 8458)
        self.assertEqual(ct.spend_weight([ct.SINGLE_WITNESS], 2), 8970)

    def test_open_inputs_break_the_output_limit(self):
        """A coinbase with 1,024 outputs and three Spends with one open input and
        1,024, 1,024 and 1,023 outputs. Today's exact limit is 4,049."""
        spends = [ct.spend_weight([43], n) for n in (1_024, 1_024, 1_023)]
        block = 144 + 1 + (14 + 512 * 1_024) + sum(spends)
        self.assertEqual(block, 2_097_102)
        self.assertLess(block, 2_097_152)
        self.assertGreater(block + 512, 2_097_152)
        self.assertEqual(ct.spendables_with_open_inputs(), 4_095)

    def test_block_limits_worked_by_hand(self):
        """An input with 8 keys and 8 signatures is the cheapest per check:
        63,195 / 8 = 7,899.375, against 7,930 for `0x00` and the joint path."""
        room = 2_097_152 - 144 - 1 - 12 - 26
        eight = 40 + 37 + 33 * 8 + 6 + 7_856 * 8
        self.assertEqual((room, eight), (2_096_969, 63_195))
        self.assertLessEqual(33 * eight + 7_930, room)  # 33 * 8 + 1 = 265 checks
        self.assertGreater(266 * eight, 8 * room)
        self.assertEqual(ct.max_signatures_per_block(), 265)

        # Open inputs: 24 Spends of 1,024 inputs, then one of 679.
        full, last = 30 + 1_024 * 83, 30 + 679 * 83
        room = 2_097_152 - 144 - 1 - 12
        self.assertLessEqual(24 * full + last, room)
        self.assertGreater(24 * full + last + 83, room)
        self.assertEqual(ct.max_open_inputs_per_block(), 24 * 1_024 + 679)

    def test_longest_policy_from_bytes_written_out(self):
        keys = "".join(f"01{b:02x}" + f"{b:02x}" * 31 for b in range(0xA1, 0xA7))
        keys += "02" + "b1" * 32 + "02" + "b2" * 32
        # Six low bits with three set, and one of the two high bits.
        masks = [m for m in range(256) if f"{m & 63:b}".count("1") == 3 and m >> 6 in (1, 2)]
        self.assertEqual((len(masks), masks[0], masks[-1]), (40, 0x47, 0xB8))
        branches = "".join(f"{m:02x}0400000000" for m in masks)
        preimage = bytes.fromhex("3001" + "5a" * 32 + "08" + keys + "28" + branches)
        self.assertEqual(len(preimage), 540)
        self.assertEqual(ct.EX_LONGEST.digest(), hashlib.sha3_256(preimage).digest())

    def test_wallet_derivations_from_bytes_written_out(self):
        def h(text, hexa):
            return hashlib.shake_256(text + bytes.fromhex(hexa)).digest(32)

        self.assertEqual(
            ct.wallet_salt(b"\x42" * 32, 1, 0, 7),
            h(b"CTN-WALLET-SALT-V1", "42" * 32 + "01" + "00" + "07000000"),
        )
        rest = ct.EX_CUSTODY.params().hex()[64:]
        self.assertTrue(rest.startswith("0401a1"))
        self.assertEqual(
            ct.policy_code(b"\x42" * 32, 1, ct.EX_CUSTODY),
            h(b"CTN-WALLET-POLICY-V1", "42" * 32 + "01" + rest),
        )
        self.assertEqual(len(ct.wallet_salt(b"\x42" * 32, 1, 1, 9_999)), 32)
        for bad in (
            lambda: ct.wallet_salt(b"\x42" * 31, 1, 0, 7),
            lambda: ct.wallet_salt(b"\x42" * 32, 1, 2, 7),
            lambda: ct.wallet_salt(b"\x42" * 32, 1, 0, 10_000),
            lambda: ct.wallet_salt(b"\x42" * 32, 3, 0, 7),
            lambda: ct.policy_code(b"\x42" * 32, 3, ct.EX_CUSTODY),
            lambda: ct.policy_code(b"\x42" * 33, 1, ct.EX_CUSTODY),
        ):
            with self.assertRaises(ct.Invalid):
                bad()


class CustodyRules(unittest.TestCase):
    def reject(self, policy):
        with self.assertRaises(ct.Invalid):
            policy.check()

    def test_policy_limits(self):
        custody((0b111, 2, 0)).check()
        custody((0b111, 1, 9), (0b111, 2, 0)).check()  # one mask, two thresholds
        keys = tuple(ct.key(1, i) for i in range(1, 10))
        custody((255, 8, 0), keys=keys[:8]).check()
        forty = [(m, 1, 0) for m in range(1, 41)]
        custody(*forty, keys=keys[:6]).check()
        for bad in (
            custody((1, 1, 0), keys=()),
            custody((1, 1, 0), keys=keys),
            custody(*forty, (41, 1, 0), keys=keys[:6]),
            custody((1, 1, 0), keys=(B, A)),
            custody((1, 1, 0), keys=(A, A)),
            custody((1, 1, 0), keys=(b"\x03" + A[1:],)),
            custody((1, 1, 0), keys=(b"\x00" + A[1:],)),
            custody(),
            custody((0, 1, 0)),
            custody((0b1000, 1, 0)),
            custody((0b011, 0, 0)),
            custody((0b011, 3, 0)),
            custody((0b011, 1, 0), (0b001, 1, 0)),
            custody((0b011, 2, 0), (0b011, 1, 9)),
            custody((0b011, 1, 0), (0b011, 1, 9)),
            custody((0b011, 1, 0), (0b011, 1, 0)),
        ):
            self.reject(bad)

    def test_every_accepted_spend_has_its_signers(self):
        """All masks and thresholds of 1- and 2-branch policies over three keys,
        with waits 0 and 5, every signer byte below 16, one block before the
        second branch opens and at its first block."""
        rows = [(m, t) for m in range(1, 8) for t in range(1, m.bit_count() + 1)]
        policies = [(a,) for a in rows] + list(itertools.combinations(rows, 2))
        for policy, height in itertools.product(policies, (104, 105)):
            p = custody(*[(m, t, 5 * i) for i, (m, t) in enumerate(policy)])
            accepted = {}
            for branch, signers in itertools.product(range(3), range(16)):
                sigs = (S,) * signers.bit_count()
                try:
                    w = ct.CustodyWitness(p, branch, signers, sigs)
                    tag, keys = w.unlock(p.digest(), height, 100)
                except ct.Invalid:
                    continue
                self.assertEqual(tag, branch)
                accepted.setdefault(branch, []).append(tuple(keys))
            # Worked out without the model: every choice of `t` keys of the mask.
            expected = {
                i: sorted(itertools.combinations([p.keys[b] for b in _bits(m)], t))
                for i, (m, t) in enumerate(policy)
                if i == 0 or height == 105
            }
            self.assertEqual({i: sorted(k) for i, k in accepted.items()}, expected)

    def test_last_branch_and_signer_count(self):
        def spend(branch, signers, signatures, height=262_980):
            w = ct.CustodyWitness(ct.EX_CUSTODY, branch, signers, (S,) * signatures)
            return w.unlock(ct.EX_CUSTODY.digest(), height, 0)

        self.assertEqual(spend(3, 0b1000, 1), (3, [ct.key(2, 0xB2)]))
        self.assertEqual(spend(2, 0b1001, 2), (2, [ct.key(1, 0xA1), ct.key(2, 0xB2)]))
        for bad in ((3, 0b1010, 1), (3, 0b1010, 2), (3, 0b1000, 2), (0, 0b0101, 1), (4, 1, 1)):
            with self.assertRaises(ct.Invalid):
                spend(*bad)
        with self.assertRaises(ct.Invalid):
            spend(3, 0b1000, 1, height=262_979)

    def test_policy_of_another_coin(self):
        lock = bytes.fromhex("b179a1a17323569f637a46c626b9dd2284dcee416df045d279b8fc1e4f6830a1")
        p = ct.EX_CUSTODY
        ct.CustodyWitness(p, 0, 0b0101, (S, S)).unlock(lock, 1, 0)
        for changed in (
            p._replace(salt=bytes(32)),
            p._replace(branches=(ct.Branch(0b0101, 1, 0), *p.branches[1:])),
        ):
            need = changed.branches[0].threshold
            signers, sigs = (0b0101, (S, S)) if need == 2 else (0b0001, (S,))
            with self.assertRaises(ct.Invalid):
                ct.CustodyWitness(changed, 0, signers, sigs).unlock(lock, 1, 0)

    def test_key_that_no_branch_names_is_valid(self):
        w = ct.CustodyWitness(custody((0b011, 2, 0)), 0, 0b011, (S, S))
        self.assertEqual(w.unlock(w.policy.digest(), 1, 1), (0, [A, B]))

    def test_wait_boundary(self):
        w = ct.CustodyWitness(custody((1, 1, 65_536)), 0, 1, (S,))
        self.assertEqual(w.unlock(w.policy.digest(), 65_636, 100), (0, [A]))
        with self.assertRaises(ct.Invalid):
            w.unlock(w.policy.digest(), 65_635, 100)

    def test_v0_recovery_admission_rehearsal(self):
        """Reference-model admission fixture. Signatures are ABSTRACT, as in coin_types.py."""
        wait = 262_980
        created = 1_000
        # A, B, C are three independent keys; D is a separate recovery key.
        d = ct.key(2, 0x02)
        p = custody((0b0111, 2, 0), (0b1000, 1, wait), keys=(A, B, C, d))
        lock = p.digest()

        def roundtrip(branch, signers):
            proposed = ct.CustodyWitness(p, branch, signers, (S,) * signers.bit_count())
            return decode(proposed.encode())

        # After losing any one of the three ordinary keys, fresh approval from
        # the two remaining keys is sufficient. Loss of D changes nothing here.
        for missing in range(3):
            group = 0b0111 ^ (1 << missing)
            expected = [key for i, key in enumerate(p.keys) if group & (1 << i)]
            self.assertEqual(roundtrip(0, group).unlock(lock, created, created), (0, expected))
        self.assertEqual(roundtrip(0, 0b0011).unlock(lock, created, created), (0, [A, B]))
        for group in (1, 2, 4, 7, 8, 9, 10, 12):
            with self.assertRaises(ct.Invalid):
                roundtrip(0, group)

        # D alone can authorize a new transaction only once the funding
        # output reaches the agreed age. No prior signature is needed from A/B/C.
        recovery = roundtrip(1, 0b1000)
        boundary = created + wait
        with self.assertRaises(ct.Invalid):
            recovery.unlock(lock, boundary - 1, created)
        self.assertEqual(recovery.unlock(lock, boundary, created), (1, [d]))
        self.assertEqual(recovery.unlock(lock, boundary + 1, created), (1, [d]))

        # Re-inclusion of the funding output one block later moves the first
        # eligible spend height with it. Use the creation height on each history.
        with self.assertRaises(ct.Invalid):
            recovery.unlock(lock, boundary, created + 1)
        self.assertEqual(recovery.unlock(lock, boundary + 1, created + 1), (1, [d]))

        # A differently committed recovery wait is not the original policy.
        changed = p._replace(branches=(p.branches[0], ct.Branch(8, 1, wait - 1)))
        with self.assertRaises(ct.Invalid):
            ct.CustodyWitness(changed, 1, 8, (S,)).unlock(lock, boundary, created)

    def test_useless_branches(self):
        def useless(keys, *rows):
            return ct.useless_branches(tuple(ct.Branch(*r) for r in rows), keys)

        # A and B now, or A alone after a year: both branches are useful.
        self.assertEqual(useless(2, (0b01, 1, 262_980), (0b11, 2, 0)), [])
        # The same with the waits exchanged: A and B gains nothing.
        self.assertEqual(useless(2, (0b01, 1, 0), (0b11, 2, 262_980)), [1])
        # 2 of 3 next to all three pairs: no single pair covers it, together they do.
        pairs = [(0b011, 2, 0), (0b101, 2, 0), (0b110, 2, 0), (0b111, 2, 0)]
        self.assertIn(3, useless(3, *pairs))
        # Each pair is also covered by "2 of 3", so all four are listed.
        self.assertEqual(useless(3, *pairs), [0, 1, 2, 3])
        for pair in pairs[:3]:
            self.assertNotIn(1, useless(3, pair, pairs[3]))
        self.assertEqual(ct.useless_branches(ct.EX_CUSTODY.branches, 4), [])

    def test_every_two_group_rule_fits_and_is_one_sentence(self):
        """Counts and meaning come from the rule itself, not from the model's expansion."""
        sizes = {}
        for x, y in itertools.product(range(1, 8), repeat=2):
            for a, b in itertools.product(range(1, x + 1), range(1, y + 1)):
                if x + y <= 8 and (x, a) <= (y, b):
                    sizes[x, a, y, b] = math.comb(x, a) * math.comb(y, b)
        self.assertEqual(len(sizes), 110)
        self.assertEqual(sum(v > 16 for v in sizes.values()), 20)
        self.assertEqual([k for k, v in sizes.items() if v >= 40], [(2, 1, 6, 3)])
        self.assertEqual(max(sizes.values()), ct.MAX_BRANCHES)

        for (x, a, y, b), count in sizes.items():
            keys = tuple(ct.key(1, i) for i in range(x + y))
            first, second = range(x), range(x, x + y)
            masks = sorted(
                sum(1 << i for i in g)
                for g in itertools.chain.from_iterable(
                    itertools.combinations(range(x + y), size) for size in range(x + y + 1)
                )
                if len(set(g) & set(first)) == a and len(set(g) & set(second)) == b
            )
            self.assertEqual(len(masks), count)
            policy = custody(*((m, a + b, 7) for m in masks), keys=keys)
            shown = ct.sentences(policy)
            self.assertEqual(len(shown), 1)
            if count == 1:
                self.assertEqual(shown[0], (masks[0], a + b, 0, 0, 7))
                continue
            groups = {(shown[0].mask, shown[0].threshold), (shown[0].mask2, shown[0].threshold2)}
            low = (1 << x) - 1
            self.assertEqual(shown[0].wait, 7)
            self.assertEqual(groups, {(low, a), ((1 << x + y) - 1 - low, b)})

    def test_sentences_say_exactly_what_the_branches_say(self):
        longest = ct.EX_LONGEST
        self.assertEqual(ct.sentences(longest), [ct.EX_TWO_GROUPS])
        self.assertEqual(ct.useless_branches(longest.branches, 8), [])

        # One branch with another wait, or one missing: not one sentence any more.
        odd = longest.branches[:7] + (longest.branches[7]._replace(wait=1),) + longest.branches[8:]
        for branches in (odd, longest.branches[1:]):
            changed = longest._replace(branches=branches)
            self.assertGreater(len(ct.sentences(changed)), 1)
            with self.assertRaises(ct.Invalid):
                ct.check_sentences(changed, [ct.EX_TWO_GROUPS])

        # 3 of 5 and 2 of 3, or any 2 of the 8 keys after a year: two sentences.
        rule = ct.Sentence(0b0001_1111, 3, 0b1110_0000, 2, 0)
        later = ct.Branch(255, 2, 262_980)
        both = longest._replace(branches=tuple(sorted([*rule.branches(), later])))
        self.assertEqual(len(both.branches), 31)
        shown = [rule, ct.Sentence(255, 2, 0, 0, 262_980)]
        self.assertEqual(ct.sentences(both), shown)

        # What would let a thief spend: a hidden branch, or a lowered threshold.
        low = (longest.branches[0]._replace(threshold=1), *longest.branches[1:])
        for policy, claimed in (
            (both, [rule]),
            (longest._replace(branches=low), [ct.EX_TWO_GROUPS]),
            (both, [*shown, shown[1]]),  # one branch shown twice
            # Sentences that say nothing, next to the right ones.
            (both, [*shown, ct.Sentence(1, 2, 2, 1, 0)]),
            (both, [*shown, ct.Sentence(1, 1, 2, 2, 0)]),
        ):
            policy.check()
            with self.assertRaises(ct.Invalid):
                ct.check_sentences(policy, claimed)

    def test_a_computer_cannot_bury_a_branch(self):
        """Two sentences, or the same policy in 15 true ones."""
        rule = ct.Sentence(0b0001_1111, 3, 0b1110_0000, 2, 0)
        danger = ct.Sentence(0b1000_0001, 2, 0, 0, 1)  # one owner and one checker, a block later
        keys = ct.EX_LONGEST.keys
        policy = custody(*rule.branches(), danger[:2] + (1,), keys=keys)
        policy = policy._replace(branches=tuple(sorted(policy.branches)))
        # 3 of 5 owners in full: ten groups, each with "any 2 of 3 checkers".
        split = [
            ct.Sentence(sum(1 << i for i in g), 3, 0b1110_0000, 2, 0)
            for g in itertools.combinations(range(5), 3)
        ]
        singles = [ct.Sentence(b.mask, b.threshold, 0, 0, 0) for s in split[:2] for b in s.branches()]
        long = [*split[2:], danger, *singles]
        self.assertEqual(len(long), 15)
        ct.check_sentences(policy, long)  # every word of it is true
        self.assertEqual(ct.sentences(policy, long), [rule, danger])
        self.assertEqual(ct.sentences(policy, [danger, rule]), [rule, danger])  # equally long: its own
        with self.assertRaises(ct.Invalid):
            ct.sentences(policy, [rule])

    def test_malformed_sentences(self):
        ct.Sentence(0b011, 2, 0b100, 1, 0).check(3)
        ct.Sentence(0b011, 1, 0, 0, 0).check(3)
        for bad in (
            (0b011, 0, 0b100, 1),
            (0b011, 3, 0b100, 1),
            (0b011, 1, 0b100, 0),
            (0b011, 1, 0b100, 2),
            (0b011, 1, 0b110, 1),
            (0b011, 1, 0, 1),
            (0, 0, 0, 0),
            (0b1000, 1, 0, 0),  # a key that the policy does not have
            (0b001, 1, 0b1000, 1),
            (-1, 1, 0, 0),
        ):
            with self.assertRaises(ct.Invalid):
                ct.Sentence(*bad, 0).check(3)
        for wait in (-1, 2**32):
            with self.assertRaises(ct.Invalid):
                ct.Sentence(0b011, 1, 0, 0, wait).check(3)

    def test_the_shortest_list_is_not_the_easiest_to_read(self):
        """Any two of: the chair, 1 of 2 auditors, 2 of 5 directors (RFC §6.1)."""
        chair, auditors, directors = 0b1, 0b110, 0b1111_1000
        keys = tuple(ct.key(1, i) for i in range(8))

        def rule(g):
            parts = (g & chair, g & auditors, (g & directors).bit_count() >= 2)
            return sum(map(bool, parts)) >= 2

        def same(branches):
            return all(
                rule(g) == any((g & b.mask).bit_count() >= b.threshold for b in branches)
                for g in range(256)
            )

        easy = [
            ct.Sentence(chair | auditors, 1, directors, 2, 0),
            ct.Sentence(chair, 1, auditors, 1, 0),
        ]
        policy = ct.Custody(b"\0" * 32, keys, tuple(sorted(b for s in easy for b in s.branches())))
        ct.check_sentences(policy, easy)
        self.assertEqual(ct.sentences(policy, easy), easy)
        self.assertEqual(len(policy.branches), 32)
        self.assertTrue(same(policy.branches))

        # A device whose own search finds only single branches still shows the easy list.
        def search(p):
            return [ct.Sentence(b.mask, b.threshold, 0, 0, b.wait) for b in p.branches]

        with mock.patch.object(ct, "find_sentences", search):
            self.assertEqual(ct.sentences(policy, easy), easy)
            with self.assertRaises(ct.Invalid):
                ct.sentences(policy)

    def test_devices_refuse_what_is_too_long_to_read(self):
        keys = tuple(ct.key(1, i) for i in range(6))
        rows = [(m, 1, m) for m in range(1, 41)]  # valid for nodes, no two waits alike
        self.assertEqual(len(ct.sentences(custody(*rows[:16], keys=keys))), 16)
        for count in (17, 40):
            with self.assertRaises(ct.Invalid):
                ct.sentences(custody(*rows[:count], keys=keys))

    def test_three_devices_and_two_families(self):
        """The example policy of section 5 of the RFC."""
        branches = [{"A1", "B1"}, {"A2", "B1"}, {"A1", "B2"}]
        devices = [{"A1"}, {"B1"}, {"A2", "B2"}]
        everything = set().union(*devices)

        def can_spend(keys):
            return any(branch <= keys for branch in branches)

        for device in devices:
            self.assertTrue(can_spend(everything - device))  # lost or stolen
            self.assertFalse(can_spend(device))  # stolen
        for family in ({"A1", "A2"}, {"B1", "B2"}):
            self.assertFalse(can_spend(family))  # forged
            self.assertFalse(can_spend(everything - family))  # unusable


class SwapRules(unittest.TestCase):
    T = ct.EX_SWAP

    def unlock(self, path, height, secret=b"", n=1):
        return ct.SwapWitness(self.T, path, secret, (S,) * n).unlock(self.T.digest(), height)

    def test_paths(self):
        for height in (1, 99_999, 100_000, 100_001):  # a claim never expires
            self.assertEqual(self.unlock(0, height, ct.EX_SECRET), (0, [self.T.claim_key]))
        self.assertEqual(self.unlock(1, 100_000), (1, [self.T.refund_key]))
        both = [self.T.claim_key, self.T.refund_key]
        self.assertEqual(self.unlock(2, 1, n=2), (2, both))
        for path, height, secret in (
            (1, 99_999, b""),
            (0, 1, b"\x08" * 32),
            (0, 1, ct.EX_SECRET[:31]),
            (0, 1, ct.EX_SECRET + b"\0"),
            (3, 1, b""),
            (1, 100_000, ct.EX_SECRET),  # only a claim carries a secret
        ):
            with self.assertRaises(ct.Invalid):
                self.unlock(path, height, secret)

    def test_long_secret_that_matches_the_hash(self):
        secret = b"\x07" * 33
        terms = self.T._replace(hash_lock=hashlib.sha256(secret).digest())
        with self.assertRaises(ct.Invalid):
            ct.SwapWitness(terms, 0, secret, (S,)).unlock(terms.digest(), 1)

    def test_terms_of_another_coin(self):
        lock = bytes.fromhex("3e9609297545a1710f41c7e7a0103d613705bfeaed85ca2d8fadb66afb069d62")
        ct.SwapWitness(self.T, 1, b"", (S,)).unlock(lock, 100_000)
        for changed in (
            self.T._replace(refund_height=1),
            self.T._replace(refund_key=ct.key(2, 0xD2)),
        ):
            with self.assertRaises(ct.Invalid):
                ct.SwapWitness(changed, 1, b"", (S,)).unlock(lock, 100_000)

    def test_equal_keys(self):
        with self.assertRaises(ct.Invalid):
            self.T._replace(refund_key=self.T.claim_key).params()
        # The same 32 bytes under the other scheme are another key.
        self.T._replace(refund_key=b"\x02" + self.T.claim_key[1:]).params()


class Encoding(unittest.TestCase):
    def test_unknown_scheme_and_path(self):
        """Offsets counted from the layouts in sections 4.3 and 7.2 of the RFC."""
        swap = ct.SwapWitness(ct.EX_SWAP, 1, b"", (S,)).encode()
        cases = [(swap, 33, (0, 3, 255)), (swap, 66, (0, 3, 255)), (swap, 107, (3, 255))]
        for w in PAYOUT_WITNESSES:
            cases += [(w.encode(), 1, (3, 255)), (w.encode(), 2, (0, 3, 255))]
        for data, at, values in cases:
            self.assertEqual(decode(data).encode(), data)
            for value in values:
                with self.assertRaises(ct.Invalid):
                    decode(data[:at] + bytes([value]) + data[at + 1 :])

    def test_one_encoding_for_each_witness(self):
        """A changed head either fails to decode or decodes to exactly its bytes."""
        samples = [
            ct.CustodyWitness(ct.EX_CUSTODY, 0, 0b0101, (S, S)).encode(),
            ct.SwapWitness(ct.EX_SWAP, 0, ct.EX_SECRET, (S,)).encode(),
            ct.SwapWitness(ct.EX_SWAP, 1, b"", (S,)).encode(),
            ct.SwapWitness(ct.EX_SWAP, 2, b"", (S, S)).encode(),
            *(w.encode() for w in PAYOUT_WITNESSES),
        ]
        rng = random.Random(1)
        for data in samples:
            self.assertEqual(decode(data).encode(), data)
            for bad in (data[:-1], data + b"\0"):
                with self.assertRaises(ct.Invalid):
                    decode(bad)
            for _ in range(3000):
                changed = bytearray(data)
                changed[rng.randrange(1, min(210, len(data)))] = rng.randrange(256)
                try:
                    w = decode(bytes(changed))
                except ct.Invalid:
                    continue
                self.assertEqual(w.encode(), changed)


    def test_payout_bytes_written_out(self):
        head = "01" + "e1" * 32 + "400d030000000000"  # sweep key, height 200,000
        swept = "f4ff877d5e261b07d884664d2fa469ea79f80e44e509c7f379f56e05b951bc6d"
        rows = ("0400" + head, "0401" + head, "0402" + head + swept + "99" * 7_856)
        for witness, row in zip(PAYOUT_WITNESSES, rows):
            self.assertEqual(witness.encode().hex(), row)

    def test_number_and_length_of_signatures(self):
        """Encoding and unlocking reject the same malformed witnesses."""

        def swap(path, secret=b""):
            w = ct.SwapWitness(ct.EX_SWAP, path, secret, ())
            return w, lambda w: w.unlock(ct.EX_SWAP.digest(), 100_000)

        def payout(w, coin):
            return w, lambda w: w.unlock(coin.digest(), 200_000, tx_outputs=[ct.EX_OUTPUT])

        custody_witness = ct.CustodyWitness(ct.EX_CUSTODY, 0, 0b0101, ())
        opened = P._replace(outputs=ct.outputs_digest([]))
        for (witness, unlock), count in (
            ((custody_witness, lambda w: w.unlock(ct.EX_CUSTODY.digest(), 1, 0)), 2),
            (swap(0, ct.EX_SECRET), 1),
            (swap(1), 1),
            (swap(2), 2),
            (payout(PAYOUT_WITNESSES[0], P), 0),
            (payout(PAYOUT_WITNESSES[1], opened), 0),
            (payout(PAYOUT_WITNESSES[2], P), 1),
        ):
            good = (S,) * count
            unlock(witness._replace(signatures=good))
            witness._replace(signatures=good).encode()
            bad = [good + (S,)]
            if count:
                bad += [good[1:], good[1:] + (S[1:],), good[1:] + (S + b"\x99",)]
            if count == 2:  # each signature has its own length, not only the last or the sum
                long = S + b"\x99"
                bad += [(S[1:], S), (long, S), (S[1:], long), (long, S[1:])]
            for signatures in bad:
                for use in (unlock, lambda w: w.encode()):
                    with self.assertRaises(ct.Invalid):
                        use(witness._replace(signatures=signatures))

    def test_digest_in_the_payout_witness(self):
        """Only a sweep carries one, and it has 32 bytes."""
        for witness, digest in (
            (PAYOUT_WITNESSES[0], P.outputs),
            (PAYOUT_WITNESSES[1], P.outputs),
            (PAYOUT_WITNESSES[2], b""),
            (PAYOUT_WITNESSES[2], P.outputs[1:]),
            (PAYOUT_WITNESSES[2], P.outputs + b"\0"),
        ):
            with self.assertRaises(ct.Invalid):
                witness._replace(swept_outputs=digest).encode()


class SwapSearch(unittest.TestCase):
    def test_joint_rule(self):
        for honest, maker in itertools.product("CR", repeat=2):
            self.assertIsNone(find_loss(honest, maker, JOINT_RULE))
            # The first draft of the rule only asked whether the secret was known.
            self.assertIsNotNone(find_loss(honest, maker, FIRST_DRAFT))
        # Both halves of the rule are needed when the claim side made the secret.
        self.assertIsNotNone(find_loss("C", "C", JOINT_RULE._replace(show_after_exit=True)))
        half = JOINT_RULE._replace(may_sign=FIRST_DRAFT.may_sign)
        self.assertIsNotNone(find_loss("C", "R", half))


class PayoutRules(unittest.TestCase):
    def test_paths(self):
        p, out = ct.EX_PAYOUT, ct.EX_OUTPUT

        def run(path, height=1, outputs=(out,), lock=p.digest(), **kw):
            sweep = (p.outputs, (S,)) if path == 2 else ()
            w = ct.PayoutWitness(path, p.sweep_key, p.sweep_height, *sweep)
            return w.unlock(lock, height, tx_outputs=list(outputs), **kw)

        self.assertEqual(run(0), [])
        self.assertEqual(run(2, 200_000, inputs=3), [p.sweep_key])
        empty = p._replace(outputs=ct.outputs_digest([])).digest()
        self.assertEqual(run(1, lock=empty, inputs=5), [])
        self.assertEqual(run(1, lock=empty, inputs=1024, outputs=(out,) * 1024), [])
        two = [out, out[:-1] + b"\xcd"]
        pair = p._replace(outputs=ct.outputs_digest(two)).digest()
        self.assertEqual(run(0, outputs=two, lock=pair), [])
        for bad in (
            lambda: run(0, outputs=two[::-1], lock=pair),
            lambda: run(0, inputs=2),
            lambda: run(1, lock=empty, inputs=0),
            lambda: run(1, lock=empty, inputs=1025),
            lambda: run(2, 200_000, inputs=0),
            lambda: run(2, 200_000, inputs=1025),
            lambda: run(0, min_spend_height=1),
            lambda: run(0, min_age=1),
            lambda: run(0, outputs=(out, out)),
            lambda: run(1),
            lambda: run(2, 199_999),
            lambda: run(3),
            lambda: run(0, outputs=(), lock=empty),
            lambda: run(1, outputs=(out,) * 1025, lock=empty),
            lambda: run(1, outputs=(), lock=empty),
        ):
            with self.assertRaises(ct.Invalid):
                bad()


def _bits(mask):
    return [i for i in range(8) if mask >> i & 1]


if __name__ == "__main__":
    unittest.main()
