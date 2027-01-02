"""Public fixture for original device order vs RFC canonical key positions."""
import hashlib
import unittest

import coin_types as ct
import custody_rehearsal as cr

# RFC §4.2: 32-byte salt, 3, ordered 33-byte references, 1 branch,
# mask 07, threshold 02, wait 0 (little endian).
RAW = bytes.fromhex(
    "5a" * 32 + "03" + "01" + "20" * 32
    + "01" + "30" * 32 + "02" + "10" * 32 + "01070200000000"
)


class CustodyRehearsal(unittest.TestCase):
    def test_independent_layout(self):
        self.assertEqual(cr.encode_params(cr.SALT, cr.DEVICES.values()), RAW)
        self.assertEqual(cr.rehearsal()["locking_digest"], hashlib.sha3_256(b"\x30\x01" + RAW).hexdigest())
        self.assertEqual(len(RAW), 139)

    def test_all_surviving_pairs(self):
        for pair, expected in [
            (("desk", "travel"), 6),
            (("desk", "backup"), 5),
            (("travel", "backup"), 3),
        ]:
            mask, ordered = cr.select_signers(RAW, cr.DEVICES, pair)
            self.assertEqual(mask, expected)
            self.assertEqual(ordered, tuple(sorted(cr.DEVICES[d] for d in pair)))
            self.assertEqual(cr.select_signers(RAW, cr.DEVICES, pair[::-1]), (mask, ordered))
            # Compare the pre-existing generic reference model using filler
            # bytes for signature lengths only; no signature is authenticated.
            data = b"\x01" + RAW + bytes([0, mask]) + b"\0" * (2 * ct.SIG)
            reader = ct.Reader(data[1:])
            witness = ct.decode_custody(reader)
            reader.end()
            self.assertEqual(witness.unlock(hashlib.sha3_256(b"\x30\x01" + RAW).digest(), 1, 1),
                             (0, list(ordered)))
            self.assertEqual(witness.encode(), data)

    def test_wrong_mappings(self):
        for names in [(), ("desk",), ("travel",), ("backup",), ("desk", "desk"),
                      ("desk", "unknown"), ("desk", "travel", "backup")]:
            with self.assertRaises(ValueError):
                cr.select_signers(RAW, cr.DEVICES, names)
        with self.assertRaises(ValueError):
            cr.select_signers(RAW, {"desk": cr.DEVICES["travel"]}, ("desk", "travel"))

    def test_wrong_layout(self):
        for data in (RAW[:-1], RAW+b"\0",
                     RAW[:33]+RAW[66:99]+RAW[33:66]+RAW[99:],
                     RAW[:66]+RAW[33:66]+RAW[99:],
                     RAW[:33]+b"\x03"+RAW[34:],
                     RAW[:133]+b"\x06"+RAW[134:],
                     RAW[:-1]+b"\x01"):
            with self.assertRaises(ValueError):
                cr.decode_params(data)

    def test_receipt(self):
        receipt = cr.rehearsal()
        self.assertEqual(receipt["witness_bytes"], 15854)
        self.assertEqual(receipt["weight"], 16422)
        self.assertEqual(ct.spend_weight([receipt["witness_bytes"]]), 16422)
        self.assertEqual(receipt["illustrative_fee"], {"atoms_per_weight": 2, "atoms": 32844})
        self.assertEqual(set(receipt["single_device_rejections"]), set(cr.DEVICES))


if __name__ == "__main__":
    unittest.main()
