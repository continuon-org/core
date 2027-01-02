"""Exercise the public CLI with the wallet's cross-checked address fixtures."""

import json
from pathlib import Path
import subprocess
import sys
import unittest


PROGRAM = Path(__file__).with_name("payment_request.py")
TEST = "tctn1qp0qs0045vrkmndzgptcjqc3635nklv08dm9r3st2rrwgaq5qyneg39qg6w"
REG = "rctn1qp689sce8erud08cd958ntww7khkn9ncfa63pcyfe7pquh4xlru62ayn7ta"
GENESIS = "ab" * 32  # synthetic round
LINK = f"continuon:{TEST}?amount=2.50000001&genesis={GENESIS}"


class PaymentRequest(unittest.TestCase):
    def cli(self, *arguments, network="testnet", genesis=GENESIS, ok=True):
        result = subprocess.run(
            [sys.executable, "-I", PROGRAM, "--network", network, "--genesis", genesis,
             *arguments], text=True, capture_output=True, timeout=10,
        )
        self.assertEqual(result.returncode, 0 if ok else 2, result.stderr)
        if not ok:
            self.assertEqual(result.stdout, "")
        return result.stdout.strip()

    def test_fixture_and_exact_atoms(self):
        self.assertEqual(self.cli("create", TEST.upper(), "2.50000001"), LINK)
        self.assertEqual(json.loads(self.cli("read", LINK)), {
            "network": "testnet", "genesis": GENESIS, "address": TEST,
            "amount_ctn": "2.50000001", "atoms": 250_000_001,
        })

    def test_network_and_round(self):
        link = self.cli("create", REG, "1", network="regtest")
        self.assertEqual(link, f"continuon:{REG}?amount=1.00000000&genesis={GENESIS}")
        self.cli("read", link, ok=False)
        self.cli("create", REG, "1", ok=False)
        self.cli("read", LINK, genesis="cd" * 32, ok=False)
        for malformed in ("", GENESIS[:-1], GENESIS + "0", "g" * 64):
            self.cli("create", TEST, "1", genesis=malformed, ok=False)

    def test_wallet_bounds(self):
        for amount, atoms in (("0.00007930", 7930), ("0.00007931", 7931),
                              ("20999999.99999999", 2_099_999_999_999_999),
                              ("21000000", 2_100_000_000_000_000)):
            link = self.cli("create", TEST, amount)
            self.assertEqual(json.loads(self.cli("read", link))["atoms"], atoms)
        for amount in ("", "0", "0.00007929", "21000000.00000001", "1e2", "١", "01",
                       "+1", "1.", ".2", "1.000000001", "1,0", "1 ", "9" * 5000):
            self.cli("create", TEST, amount, ok=False)

    def test_bad_address(self):
        for bad in ("", TEST[:-1], TEST + "x", TEST[:-1] + "s", TEST.capitalize(),
                    TEST.replace("1q", "1b"), "tctnseed1" + "q" * 59):
            self.cli("create", bad, "1", ok=False)

    def test_only_one_reading(self):
        for malformed in (LINK + "&amount=1", LINK + "#note", LINK + "\n",
                          LINK.replace("2.50000001", "0.00000000"),
                          LINK.replace("2.50000001", "02.50000001"),
                          LINK.replace("2.50000001", "2.5"), LINK.replace("?", "%3F"),
                          LINK.replace("continuon:", "bitcoin:"), LINK.replace(TEST, TEST[:-1]+"s")):
            self.cli("read", malformed, ok=False)
