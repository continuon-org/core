#!/usr/bin/env python3
"""Tests models/check_models.py without Lean, and that its workflow starts for every document a model describes."""

from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "models"))

import check_models as check  # noqa: E402

DOC = "# A\n\n## 1. One\n\nfirst\n\n```\n## not a heading\n```\n\n### 1.1 Sub\n\nsecond\n"
MODEL = ("module\n\npublic import Veil\n\nimmutable individual bad : Bool\nimmutable individual worse : Bool\n"
         "safety [kept] true\nassumption [no_mistake] ¬ bad\n#check_invariants\n"
         "#model_check interpreted { n := Fin 2 } { bad := false, worse := false }\nend M\n")
ENTRY = {"claims": ["kept"], "mistakes": {"bad": "kept", "worse": "kept"}}
RESULT = "  kept ... ✅\nNo violation (explored 5 states)\nCHECKED 4 theorems, axioms: [propext, Quot.sound]"


class Sections(unittest.TestCase):
    def changed(self, text: str) -> int:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            config = {"models": {"M.lean": {"sections": {"a.md ## 1. One": ""}}}}
            (root / "a.md").write_text(DOC, encoding="utf-8")
            self.assertEqual(check.changed_sections(config, root, bless=True), [])
            (root / "a.md").write_text(text, encoding="utf-8")
            return len(check.changed_sections(config, root))

    def test_only_the_named_section_counts(self) -> None:
        self.assertEqual(self.changed(DOC), 0)
        self.assertEqual(self.changed(DOC.replace("second", "other")), 0)
        self.assertEqual(self.changed(DOC.replace("first", "other")), 1)
        self.assertEqual(self.changed(DOC.replace("## not a", "## still not a")), 1)

    def test_a_lost_or_doubled_heading_counts(self) -> None:
        self.assertEqual(self.changed(DOC.replace("1. One", "1. Two")), 1)
        self.assertEqual(self.changed(DOC + "\n## 1. One\n"), 1)


class Models(unittest.TestCase):
    def test_separate_proofs_leave_searches_and_mistakes_alone(self) -> None:
        model = MODEL.replace("#check_invariants", "#gen_spec")
        proof = "assumption [clock] true\ninvariant [extra] true\n#gen_spec\n#check_invariants\n"
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(check, "HERE", Path(tmp)):
            folder = Path(tmp) / "proofs"
            folder.mkdir()
            (folder / "Clock.lean").write_text(proof, encoding="utf-8")
            normal, separate, *mistakes = check.jobs("M", model, {**ENTRY, "proofs": ["Clock"]})
        self.assertEqual([normal, *mistakes], check.jobs("M", model, ENTRY))
        self.assertEqual(separate, ("M proof Clock", check.with_axiom_list(
            model.split("#gen_spec")[0] + proof + "\nend M\n"), None))
        self.assertIsNone(check.problem(separate[1], None, 0, RESULT.replace("No violation (", "(")))
        self.assertIsNotNone(check.problem(separate[1], None, 0, "  kept ... ✅"))

    def test_a_proof_cannot_drop_part_of_the_model_or_skip_the_check(self) -> None:
        model = MODEL.replace("#check_invariants", "#gen_spec")
        proof = "#gen_spec\n#check_invariants\n"
        for bad in (MODEL, model.replace("#gen_spec", "#gen_spec\nsafety [late] false")):
            with self.assertRaises(ValueError):
                check.with_proof(bad, proof)
        for bad in ("#gen_spec\n", proof.replace("#check", "-- #check"), proof + proof, MODEL):
            with self.assertRaises(ValueError):
                check.with_proof(model, bad)

    def test_a_planted_mistake_replaces_the_proof(self) -> None:
        planted = check.with_mistake(MODEL, "bad")
        self.assertIn("{ bad := true, worse := false }", planted)
        self.assertNotIn("no_mistake", planted)
        self.assertNotIn("#check_invariants", planted)

    def test_every_mistake_in_a_file_must_be_run(self) -> None:
        self.assertEqual(len(check.jobs("M", MODEL, ENTRY)), 3)
        for mistakes in ({"bad": "kept"}, {"bad": "kept", "worse": ""}, {"bad": "kept", "worse": "helper"},
                         {"bad": "kept", "worse": "kept", "other": "kept"}):
            with self.assertRaises(ValueError):
                check.jobs("M", MODEL, {**ENTRY, "mistakes": mistakes})

    def test_a_check_that_would_not_run_is_refused(self) -> None:
        for old, new in (("#check_invariants", "-- #check_invariants"), ("#check_invariants", "#check_invariants -- all"),
                         ("#model_check", "-- #model_check"), ("#model_check interpreted", "#model_check")):
            with self.subTest(new), self.assertRaises(ValueError):
                check.jobs("M", MODEL.replace(old, new), ENTRY)

    def test_a_mistake_is_planted_in_every_search(self) -> None:
        line = next(line for line in MODEL.splitlines(True) if line.startswith("#model_check"))
        two = MODEL.replace(line, line + line)
        self.assertEqual(check.with_mistake(two, "bad").count("bad := true"), 2)
        with self.assertRaises(ValueError):
            check.jobs("M", MODEL.replace(line, line + line.replace("bad := false, ", "")), ENTRY)
        self.assertIsNotNone(check.problem(two, None, 0, RESULT))
        self.assertIsNone(check.problem(two, None, 0, RESULT + "\nNo violation (explored 7 states)"))
        found = "No violation (explored 5 states)\nViolation: safety_failure (violates: kept)"
        self.assertIsNone(check.problem(two, "kept", 1, found))

    def test_a_claim_cannot_disappear(self) -> None:
        for claims in (["kept", "gone"], []):
            with self.assertRaises(ValueError):
                check.jobs("M", MODEL, {**ENTRY, "claims": claims})

    def test_another_solver_is_refused(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "lib").mkdir()
            (Path(tmp) / "lib" / "a").write_text("solver")
            config = {"solver": {"folder": "lib", "sha256": "0"}}
            config["solver"]["sha256"] = check.solver(config, Path(tmp))[0].split(": ")[1].split(".")[0]
            self.assertEqual(check.solver(config, Path(tmp)), [])
            (Path(tmp) / "lib" / "a").write_text("other")
            self.assertEqual(len(check.solver(config, Path(tmp))), 1)

    def test_a_problem_fails_the_job(self) -> None:
        with mock.patch.object(check, "changed_sections", return_value=["changed"]), contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(check.main(["sections"]), 1)

    def test_results(self) -> None:
        self.assertIsNone(check.problem(MODEL, None, 0, RESULT))
        for code, output in ((1, RESULT), (0, ""), (0, RESULT.replace("propext", "sorryAx")),
                             (0, RESULT.replace("propext", "myAxiom")), (0, RESULT.replace("CHECKED 4", "CHECKED 0")),
                             (0, RESULT.replace("No violation (", "(")), (0, RESULT.replace("explored 5", "explored 0")),
                             (0, RESULT.replace("kept ... ✅", "kept ... ❌"))):
            self.assertIsNotNone(check.problem(MODEL, None, code, output), output)

    def test_a_mistake_must_break_the_named_clause(self) -> None:
        found = "Violation: safety_failure (violates: kept)"
        self.assertIsNone(check.problem(MODEL, "kept", 1, found))
        self.assertIsNone(check.problem(MODEL, "kept", 1, found.replace("kept", "other, kept")))
        self.assertIsNotNone(check.problem(MODEL, "", 0, RESULT))
        for code, output in ((0, RESULT), (1, "error: unknown identifier"), (1, found.replace("kept", "other")),
                             (1, "Violation: assumption_failure (violates: kept)")):
            self.assertIsNotNone(check.problem(MODEL, "kept", code, output), output)


class Repository(unittest.TestCase):
    config = json.loads(check.CONFIG.read_text(encoding="utf-8"))

    def test_every_model_is_listed(self) -> None:
        files = {path.name for path in check.HERE.glob("*.lean")}
        self.assertEqual(files, set(self.config["models"]))
        for name, entry in self.config["models"].items():
            check.jobs(name, (check.HERE / name).read_text(encoding="utf-8"), entry)

    def test_every_separate_proof_is_run_once(self) -> None:
        files = [path.stem for path in (check.HERE / "proofs").glob("*.lean")]
        listed = [stem for entry in self.config["models"].values() for stem in entry.get("proofs", [])]
        self.assertCountEqual(files, listed)

    def test_the_workflow_starts_for_every_described_document(self) -> None:
        workflow = (ROOT / ".github/workflows/protocol-models.yml").read_text(encoding="utf-8")
        paths = workflow.split("    paths:\n", 1)[1].split("  workflow_dispatch:", 1)[0]
        for entry in self.config["models"].values():
            for place in entry["sections"]:
                document = place.split(" ", 1)[0]
                folder = document.split("/", 1)[0]
                self.assertIn(f"      - '{folder}/**'\n" if "/" in document else f"      - '{document}'\n", paths)


if __name__ == "__main__":
    unittest.main()
