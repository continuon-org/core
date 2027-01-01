"""Independent monetary subset: test the public CLI against existing repo fixtures."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]
EMISSION = REPO / "vectors/emission_vectors.json"
CHAINS = REPO / "vectors/valid_block_vectors.json"
NODE = REPO / "crates/node/tests/fixtures/rule_chain.txt"


class CheckerCLI(unittest.TestCase):
    def run_cli(self, mode, path, *args):
        result = subprocess.run(
            [sys.executable, "-B", str(ROOT / "audit.py"), mode, str(path), *args],
            text=True, capture_output=True, check=False,
        )
        self.assertEqual(result.stderr, "")
        return result.returncode, json.loads(result.stdout)

    def run_doc(self, mode, doc):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "input.json"
            path.write_text(json.dumps(doc), encoding="utf-8")
            return self.run_cli(mode, path)

    def test_published_emission_rows(self):
        code, answer = self.run_cli("emission", EMISSION)
        self.assertEqual((code, answer["rows"]), (0, 21))

    def test_changed_expected_number_is_detected(self):
        doc = json.loads(EMISSION.read_text(encoding="utf-8"))
        doc["emission"][1]["subsidyAtHeight"] = "0"
        code, result = self.run_doc("emission", doc)
        self.assertEqual(code, 1)
        self.assertEqual(result["status"], "REJECTED_INPUT")

    def test_no_float_or_integer_coercion(self):
        doc = json.loads(EMISSION.read_text(encoding="utf-8"))
        for value in (18446744073709551615, 18446744073709551615.0):
            with self.subTest(value=value):
                doc["emission"][-1]["h"] = value
                self.assertEqual(self.run_doc("emission", doc)[0], 1)

    def test_real_node_fixture_prefix(self):
        code, result = self.run_cli("node-fixture-prefix", NODE)
        self.assertEqual(code, 0)
        self.assertEqual(result["blocks"], 13)
        self.assertEqual(result["coinbase_claimed_atoms"], 12_000)
        self.assertEqual(result["scheduled_atoms"], 9_582_434_029)
        self.assertEqual(result["status"], "MATCHED_COINBASE_ACCOUNTING_ONLY")

    def test_published_coinbase_chain_cases(self):
        doc = json.loads(CHAINS.read_text(encoding="utf-8"))
        # These eight particular cases distinguish coinbase-accounting validity.
        # Future vector names should be classified explicitly, not inferred.
        cases = {
            "no blocks": False, "genesis alone": True, "12 blocks": True,
            "12 blocks, six in one second": True, "without genesis": False,
            "without block 5": False, "the last block twice": False, "genesis twice": False,
        }
        self.assertEqual(set(cases), {case["name"] for case in doc["valid_chains"]})
        for case in doc["valid_chains"]:
            name = case["name"]
            with self.subTest(case=name):
                self.assertEqual(cases[name], case["valid"])
                code, result = self.run_cli("chain-vector", CHAINS, name)
                self.assertEqual(code, 0 if cases[name] else 1)
                if code == 0:
                    self.assertEqual(result["coinbase_claimed_atoms"], 0)

    def test_real_spend_case_not_claimed_valid(self):
        doc = json.loads(CHAINS.read_text(encoding="utf-8"))
        chain = next(case["blocks"] for case in doc["valid_chains"] if case["name"] == "12 blocks")
        block = next(case["block"] for case in doc["valid_blocks"]
                     if case["name"] == "two spends and all fees")
        code, result = self.run_doc("coinbase-sequence", chain + [block])
        self.assertEqual((code, result["status"]), (2, "UNSUPPORTED"))

    def test_truncated_fixture_not_passed(self):
        doc = json.loads(CHAINS.read_text(encoding="utf-8"))
        chain = next(case["blocks"] for case in doc["valid_chains"] if case["name"] == "12 blocks")
        chain[-1] = chain[-1][:-2]
        self.assertEqual(self.run_doc("coinbase-sequence", chain)[0], 1)

    def test_missing_named_fixture_not_passed(self):
        self.assertEqual(self.run_cli("chain-vector", CHAINS, "not a case")[0], 1)

    def test_invalid_json_not_passed(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "broken.json"
            path.write_text("{", encoding="utf-8")
            self.assertEqual(self.run_cli("coinbase-sequence", path)[0], 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
