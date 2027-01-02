"""docs/rust-rule-coverage.md and verification/rule-functions.txt: which rule code is proved (#735).

This reads only text, so it runs on every pull request. Whether the list has every function that the rules
reach needs Charon: test_rules_aeneas_check.py asks that in the Rule Code Proofs job.
"""

import os
import re
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "verification")]
import rule_functions  # noqa: E402
from rule_functions import METHODS, claims, read, short, write  # noqa: E402
from test_valid_block_coverage import SPECS, table  # noqa: E402

DOC = "docs/rust-rule-coverage.md"
RULES = "docs/valid-block-coverage.md"
LIST = "verification/rule-functions.txt"
AXIOMS = "verification/rules-aeneas/Axioms.lean"
WORKFLOWS = ".github/workflows/rules-aeneas.yml"
NODE = "crates/node/src/"
FILES = {**SPECS, "DomainMerkleSpec": "lean/domain-merkle/DomainMerkle/DomainMerkleSpec.lean",
         "RustSpec": "verification/rules-aeneas/RulesAeneas/RustSpec.lean"}
NO_PROOF = "—"
# What each file of the node calls in `chain_rules`. Together with a method that only a miner needs, these are METHODS.
CALLS = {"rules.rs": {"link", "chain_work", "outworks", "unmined_header_valid"}, "spending.rs": {"connect"},
         "header_rules.rs": {"outworks"}, "signatures.rs": set(), "genesis.rs": set()}
# The other methods of the trait. They are only for blocks of which the node has dropped the signatures.
OLD_BLOCKS = ("signatures", "link_unsigned", "connect_unsigned")


def names(cell: str) -> list[str]:
    return re.findall(r"`([^`]+)`", cell)


def production(text: str) -> str:
    """The code without the tests at the end of the file."""
    return text.split("\n#[cfg(test)]\nmod tests {", 1)[0]


def without_comments(text: str) -> str:
    return re.sub(r"//.*", "", text)


def all_functions(text: str) -> list[tuple[str, str, str]]:
    """Type and name of each function, and `{` if it has a body. The type can be a trait.
    It is empty for a function outside of an `impl` or a trait."""
    parts = re.split(r"^(?:impl|(?:pub(?:\([^)]*\))? )?trait)(?:<.*?>)? (?:.+ for )?(\w+).*\{\n", text, flags=re.M)
    return [(kind if indent else "", name, end) for kind, part in zip(["", *parts[1::2]], parts[::2])
            for indent, name, end in re.findall(
                r"^( *)(?:pub(?:\([^)]*\))? )?(?:(?:const|async|unsafe) )*fn (\w+)(?s:.*?)(;$|\{)", part, re.M)]


def rust_functions(text: str) -> list[tuple[str, str]]:
    return [(kind, name) for kind, name, end in all_functions(text) if end == "{"]


def unread(text: str) -> list[str]:
    """What `all_functions` cannot read in a whole file."""
    code = without_comments(production(text))
    missed = Counter(re.findall(r"\bfn\s+(\w+)", code)) - Counter(name for _, name, _ in all_functions(production(text)))
    out = [f"the function {name}, because it is written in an unusual way" for name in sorted(missed)]
    if production(text) != text and not text.split("\n#[cfg(test)]\nmod tests {", 1)[1].split("\n}", 1)[1] in ("", "\n"):
        out.append("the code after the tests")
    return out


def own_names(text: str) -> tuple[set[str], list[str]]:
    """How the page names the functions of a file: a method with its type if the file has the name more than once.
    Also the names that still stand for more than one function."""
    found = rust_functions(text)
    bare = Counter(name for _, name in found)
    full = Counter(f"{kind}::{name}" if kind and bare[name] > 1 else name for kind, name in found)
    return set(full), sorted(name for name, count in full.items() if count > 1)


def assumptions(cell: str) -> set[int]:
    """`A1 to A3, A8` as numbers. Empty if it is written in another way."""
    if not re.fullmatch(r"A\d( to A\d)?(, A\d( to A\d)?)*", cell):
        return set()
    parts = [[int(n) for n in re.findall(r"\d", part)] for part in cell.split(",")]
    return {n for part in parts for n in range(part[0], part[-1] + 1)}


def subtables(text: str, heading: str) -> dict[str, list[list[str]]]:
    """The table under each `### ` heading of the section `heading`."""
    section = text.split(f"\n## {heading}\n", 1)[1].split("\n## ", 1)[0]
    return {part.split("\n", 1)[0].strip("`"): table(f"\n## x\n{part.split(chr(10), 1)[1]}", "x")
            for part in section.split("\n### ")[1:]}


def problems(files: dict[str, str]) -> list[str]:
    """What is wrong in the page. `files` has the text of each file by its path."""
    out = []
    doc = files[DOC]
    listed = {name.removeprefix("core_types::"): entry[:2] for name, entry in read(files[LIST]).items()}
    claimed = {short(path).removeprefix("core_types::"): claim for path, claim in claims(files[AXIOMS]).items()}
    theorem = {function: claim[0] for function, claim in claimed.items()}
    known = {int(n) for n in re.findall(r"^- \*\*A(\d)\. ", doc, re.M)}
    jobs = set(re.findall(r"^    name: (.+)$", files[WORKFLOWS], re.M))

    def cited(row: list[str], cell: str) -> None:
        if not (numbers := assumptions(cell)) or numbers - known:
            out.append(f"assumptions that this page does not list: {row}")

    def rows(found: list[list[str]], width: int) -> list[list[str]]:
        bad = [row for row in found if len(row) != width or not all(row)]
        out.extend(f"empty or missing cell: {row}" for row in bad)
        return [row for row in found if row not in bad]

    # The list and the statements.
    for name, (state, _) in listed.items():
        if (state == "proved") != (name in theorem):
            out.append(f"{name} is {state} in {LIST}, but {'has' if name in theorem else 'has no'} statement")
    counts = re.search(r"\n\*\*No method is proved as a whole yet\.\*\* (\d+) of the (\d+) functions ", doc)
    methods_proved = [m for m in METHODS if f"chain_rules::{m}" in theorem]
    want = (sum(state == "proved" for state, _ in listed.values()), len(listed))
    if not methods_proved and (not counts or tuple(map(int, counts.groups())) != want):
        out.append(f"the page should say that {want[0]} of the {want[1]} functions have a proof")
    if methods_proved and counts:
        out.append(f"the page says that no method is proved, but these are: {methods_proved}")

    def proved_by(row: list[str], cell: str, functions: list[str]) -> None:
        cells = [c.strip().strip("`") for c in cell.split(",")]
        right = [theorem.get(f, NO_PROOF) for f in functions]
        if cells != right:
            out.append(f"'Proved by' should be {', '.join(right)}: {row}")

    # The four methods.
    methods = rows(table(doc, "The four methods"), 4)
    if [(names(m), names(f)) for m, f, _, _ in methods] != [([m], [f"chain_rules::{m}"]) for m in METHODS]:
        out.append("the four methods are not those of ChainRules")
    for row in methods:
        proved_by(row, row[2], names(row[1]))
        cited(row, row[3])

    # The statements.
    statements = rows(table(doc, "Statements"), 7)
    shown = [(row[0].strip("`"), row[1].strip("`")) for row in statements]
    if sorted(shown) != sorted((t, f) for f, t in theorem.items()):
        out.append(f"the statements should be those of Axioms.lean: {sorted((t, f) for f, t in theorem.items())}")
    for _, statement in claimed.values():
        if not re.search(rf"^def {statement} : Prop :=", files[FILES["RustSpec"]], re.M):
            out.append(f"{statement} is not in RustSpec.lean")
    for row in statements:
        if row[3] not in FILES:
            out.append(f"unknown file {row[3]}: {row}")
            continue
        if not names(row[2]) and row[3] != "RustSpec":
            out.append(f"no definition: {row}")
        for name in names(row[2]):
            if not re.search(rf"^(?:def|abbrev) {re.escape(name)}(?![\w.])", files[FILES[row[3]]], re.M):
                out.append(f"{name} is not defined in {row[3]}")
        cited(row, row[5])
        if row[6] not in jobs:
            out.append(f"no job has the name {row[6]}")

    # The rules.
    rules = {tuple(row[:2]) for row in table(files[RULES], "Rules")}
    found = subtables(doc, "Rules by method")
    if list(found) != list(METHODS):
        out.append(f"the rules should be under the methods {METHODS}")
    covered = set()
    for method, body in found.items():
        for row in rows(body, 4):
            covered.add(tuple(row[:2]))
            functions = names(row[2])
            if not functions:
                out.append(f"no function: {row}")
            for name in functions:
                if name not in listed:
                    out.append(f"{name} is not in {LIST}")
                elif method not in listed[name][1]:
                    out.append(f"{method} does not reach {name}")
            proved_by(row, row[3], functions)
    out += [f"no row for the rule {rule}" for rule in sorted(rules - covered)]
    out += [f"not a rule of {RULES}: {rule}" for rule in sorted(covered - rules)]

    # The code in the node.
    section = doc.split("\n## Between the node and the rule code\n", 1)[1].split("\n## ", 1)[0]
    named: dict[str, list[str]] = {file: [] for file in CALLS}
    others = re.findall(r"^- `(\w+\.rs)`: (.+)$", section.split("\nThe other functions ", 1)[1], re.M)

    def unproved(row: list[str]) -> None:
        """The third cell is a dash, because Axioms.lean has no statement for the node yet. The fourth names tests."""
        if row[2] != NO_PROOF:
            out.append(f"'Proved by' should be {NO_PROOF}: {row}")
        tests = re.findall(r"((?:`\w+`(?:, )?)+) in `(\w+\.rs)`", row[3])
        if not tests:
            out.append(f"no test: {row}")
        for group, test_file in tests:
            for test in names(group):
                if f"#[test]\nfn {test}()" not in files.get(f"crates/node/tests/{test_file}", ""):
                    out.append(f"{test} is not a test in {test_file}")

    for row in rows(table(doc, "Between the node and the rule code"), 4):
        file = row[0].strip("`")
        if file not in named:
            out.append(f"unknown file {file}: {row}")
            continue
        named[file] += names(row[1])
        unproved(row)
    for file, cell in others:
        if file not in named:
            out.append(f"unknown file {file} under the other functions")
            continue
        named[file] += names(cell)
    # What the store decides. Each function has a row or is one of the others.
    section = doc.split("\n## The store's decisions\n", 1)[1].split("\n## ", 1)[0]
    placed = set(names(re.findall(r"^The other functions .*$", section, re.M)[0]))
    for row in rows(table(doc, "The store's decisions"), 4):
        placed |= set(names(row[1]))
        unproved(row)
    # A function of another type than the store is named with its type, so no name stands for two functions.
    found = Counter(f"{kind}::{name}" if kind not in ("", "ChainStore") else name
                    for kind, name in rust_functions(production(files[NODE + "chain.rs"])))
    out += [f"{NODE}chain.rs has {name} more than once, so the page cannot tell them apart" for name in found if found[name] > 1]
    store = set(found)
    out += [f"{name} is not a function of the store" for name in sorted(placed - store)]
    out += [f"{NODE}chain.rs has {name}, which the page does not name" for name in sorted(store - placed)]
    if ("BlockEntry", "link") not in rust_functions(files[NODE + "index.rs"]) or "`BlockEntry::link` in `index.rs`" not in section:
        out.append(f"the page and {NODE}index.rs should both have BlockEntry::link")
    code = {file: production(files[NODE + file]) for file in named}
    out += [f"{NODE}{file}: this test cannot read {what}"
            for file in (*named, "chain.rs", "index.rs") for what in unread(files[NODE + file])]
    for file, text in code.items():
        text = without_comments(text)
        if ("\nuse core_types::chain_rules;\n" in text) != bool(CALLS[file]) or (
                calls := set(re.findall(r"\bchain_rules::(\w+)\(", text))) != CALLS[file]:
            out.append(f"{NODE}{file} should call these functions of chain_rules: {sorted(CALLS[file])}")
        # Only the import, the calls and one type may use the name. Otherwise a function could be called by another name.
        rest = re.sub(r"\bchain_rules::\w+\(", "(", text.replace("\nuse core_types::chain_rules;\n", "\n", 1))
        if file == "rules.rs":
            rest = re.sub(r"\bchain_rules::Ancestors\b", "", rest)
        if re.search(r"\bchain_rules\b", rest):
            out.append(f"{NODE}{file} uses chain_rules in another way than to call its functions")
    # No other file of the node may use chain_rules. The store only passes on the name of a type.
    for path in sorted(path for path in files if path.startswith(NODE) and path.removeprefix(NODE) not in named):
        text = without_comments(files[path])
        if path == NODE + "chain.rs":
            text = text.replace("\npub use core_types::chain_rules::BlockLink;\n", "\n")
        if re.search(r"\bchain_rules\b", text):
            out.append(f"{path} uses chain_rules, but the page has no place for it")
    trait = files[NODE + "chain.rs"].split("\npub trait ChainRules {\n", 1)[1].split("\n}\n", 1)[0]
    if sorted(re.findall(r"^    fn (\w+)", trait, re.M)) != sorted((*METHODS, *OLD_BLOCKS)):
        out.append(f"the methods of ChainRules are not {(*METHODS, *OLD_BLOCKS)}")
    for file, listed_names in named.items():
        defined, twice = own_names(code[file])
        out += [f"{NODE}{file} has {name} more than once, so the page cannot tell them apart" for name in twice]
        out += [f"{name} is not in {NODE}{file}" for name in listed_names if name not in defined]
        out += [f"{NODE}{file} has {name}, which the page does not name" for name in sorted(defined - set(listed_names))]
    return out


def without_reason(before: str, after: str) -> list[str]:
    """The functions that `after` calls unproved, that `before` did not, and that have no reason."""
    old = {name for name, entry in read(before).items() if entry[0] == "unproved"}
    return [name for name, (state, _, reason) in read(after).items()
            if state == "unproved" and name not in old and not reason]


class RustRuleCoverageTests(unittest.TestCase):
    def setUp(self):
        paths = [DOC, RULES, LIST, AXIOMS, WORKFLOWS, *FILES.values(),
                 *(str(p.relative_to(ROOT)) for p in (ROOT / "crates/node/tests").glob("*.rs")),
                 *(str(p.relative_to(ROOT)) for p in (ROOT / NODE).rglob("*.rs"))]
        self.files = {path: (ROOT / path).read_text(encoding="utf-8") for path in paths}

    def edited(self, path, old, new):
        """The first problem after one edit."""
        self.assertEqual(self.files[path].count(old), 1, old)
        found = problems({**self.files, path: self.files[path].replace(old, new)})
        self.assertTrue(found, f"nothing noticed: {old} -> {new}")
        return "\n".join(found)

    def test_the_page_is_true(self):
        self.assertEqual(problems(self.files), [])

    def test_the_list_is_as_the_script_writes_it(self):
        entries = read(self.files[LIST])
        self.assertEqual(self.files[LIST], write({n: e[:2] for n, e in entries.items()}, {n: e[2] for n, e in entries.items()}))

    def test_a_function_without_a_proof_is_not_called_proved(self):
        row = "| `chain_rules::link` | — | A1"
        self.assertIn("'Proved by' should be —", self.edited(DOC, row, row.replace("—", "`subsidy_matches`")))
        row = "`block::genesis_body_valid` | — |"
        self.assertIn("'Proved by' should be —", self.edited(DOC, row, row.replace("—", "`header_read_matches`")))
        self.assertIn("'Proved by' should be —", self.edited(DOC, row, row.replace("—", "`genesis_body_valid_matches`")))
        row = "`spend::name_inputs`, `spend::is_named`, `spend::take_inputs` | —, —, —, — |"
        self.assertIn("'Proved by' should be —, —, —, —", self.edited(DOC, row, row.replace("—, —, —, —", "—")))
        line = next(line for line in self.files[LIST].splitlines() if line.endswith("::genesis_body_valid"))
        self.assertIn("is proved in", self.edited(LIST, line, line.replace("unproved", "proved  ")))
        self.assertIn("is unproved in", self.edited(LIST, "proved    link                            core_types::block",
                                                    "unproved  link                            core_types::block"))

    def test_names_that_do_not_exist(self):
        self.assertIn("block_idx is not in", self.edited(DOC, "| 2.2 | `block_id` | `codec::block_id`", "| 2.2 | `block_id` | `codec::block_idx`"))
        self.assertIn("should be those of Axioms.lean",
                      self.edited(DOC, "| `div_rem_matches` | `u256", "| `div_matches` | `u256"))
        self.assertIn("should be those of Axioms.lean",
                      self.edited(DOC, "`emission::scheduled_supply_after`", "`emission::subsidy_at_height`"))
        self.assertIn("headerCode is not defined in CodecSpec",
                      self.edited(DOC, "`headerCodec` | CodecSpec", "`headerCode` | CodecSpec"))
        self.assertIn("unknown file", self.edited(DOC, "`headerCodec` | CodecSpec", "`headerCodec` | WireSpec"))
        job = "| `root` | DomainMerkleSpec | The hash and the leaf encoding always return, and give the same answer for" \
              " the same input | A1 to A6 | Rule Code Proofs |"
        self.assertIn("no job has the name Rule Proofs", self.edited(DOC, job, job.replace("Code ", "")))
        self.assertIn("no job has the name", self.edited(WORKFLOWS, "    name: Rule Code Proofs", "    name: Proofs"))
        self.assertIn("is not in RustSpec.lean",
                      self.edited(FILES["RustSpec"], "def DivRemMatchesStmt :", "def DivRemStmt :"))
        self.assertIn("does not reach", self.edited(DOC, "| `block::genesis_body_valid` |", "| `block::pow_valid` |"))
        self.assertIn("is not a test in", self.edited(DOC, "`hashes_are_the_published_functions`", "`hashes_are_right`"))

    def test_nothing_is_left_out(self):
        rows = self.files[DOC].splitlines(keepends=True)
        for start, message in (("| 4.3 | `min_spend_height`", "no row for the rule"),
                               ("| `subsidy_matches` |", "should be those of Axioms.lean"),
                               ("| `outworks` |", "the four methods"),
                               ("- **A5.", "assumptions that this page does not list")):
            with self.subTest(start=start):
                [row] = [row for row in rows if row.startswith(start)]
                self.assertIn(message, self.edited(DOC, row, ""))
        self.assertIn("empty or missing cell", self.edited(DOC, "| `block::measure` | — |", "| `block::measure` | |"))
        self.assertIn("no row for the rule", self.edited(RULES, "| 5 | Subsidy and", "| 5 | A new rule | `x` | y |\n| 5 | Subsidy and"))
        row = "`signatures`, `link_unsigned`, `Rules::connect_unsigned`, `signature_places`"
        self.assertIn("has Rules::connect_unsigned, which the page does not name",
                      self.edited(DOC, row, row.replace(" `Rules::connect_unsigned`,", "")))
        self.assertIn("fn_new", self.edited(NODE + "rules.rs", "\nfn chain<", "\nfn fn_new() {}\nfn chain<"))
        [proved] = re.findall(r"\*\* (\d+) of the", self.files[DOC])
        self.assertIn(f"the page should say that {proved} of the",
                      self.edited(DOC, f"** {proved} of the", f"** {int(proved) + 1} of the"))
        # A claim that the script cannot read is an error, not a missing row.
        with self.assertRaises(ValueError):
            self.edited(AXIOMS, "def claims : List Claim := [\n", "def claims : List Claim := [\n  extra,\n")

    def test_the_code_around_the_methods_is_unproved(self):
        for row in ("| `rules.rs` | `sha3`, `blake3` | — |",
                             "| `mark_invalid`, `first_invalid`, `first_invalid_before` | — |"):
            with self.subTest(row=row):
                self.assertIn("'Proved by' should be —", self.edited(DOC, row, row.replace("—", "`expand_matches`")))
                self.assertIn("empty or missing cell", self.edited(DOC, row, row.replace("—", "")))
        self.assertIn("chain.rs has move_towards, which the page does not name", self.edited(DOC, "`activate_best`, `move_towards`", "`activate_best`"))
        self.assertIn("is not a function of the store", self.edited(DOC, "| `mark_invalid`, `first_invalid`, `first_invalid_before` |", "| `mark_valid`, `first_invalid`, `first_invalid_before` |"))
        [row] = [r for r in self.files[DOC].splitlines(keepends=True) if "| `mark_invalid`, `first_invalid`, `first_invalid_before` |" in r]
        self.assertIn("chain.rs has mark_invalid", self.edited(DOC, row, ""))
        self.assertIn("chain.rs has X::height", self.edited(NODE + "chain.rs", "\nimpl Coins<'_> {\n", "\nimpl X {\n    pub(super) fn height() {}\n}\n\nimpl Coins<'_> {\n"))

    def test_the_node_calls_the_four_methods(self):
        for file, old, new in (("rules.rs", "chain_rules::link(&sha3, block)", "core_types::block::link(&sha3, block)"),
                               ("spending.rs", "chain_rules::connect(", "chain_rules::connect_all("),
                               ("header_rules.rs", "chain_rules::outworks(a, b)", "a > b"),
                               ("signatures.rs", "use core_types::Hash32;", "use core_types::chain_rules;\nuse core_types::Hash32;")):
            with self.subTest(file=file):
                self.assertIn("should call these functions", self.edited(NODE + file, old, new))
        self.assertIn("the methods of ChainRules", self.edited(NODE + "chain.rs", "    fn outworks(&self, a: &ChainWork, b: &ChainWork) -> bool;\n",
                                                               "    fn outworks(&self, a: &ChainWork, b: &ChainWork) -> bool;\n    fn undo(&self);\n"))

    def test_a_name_stands_for_one_function_of_one_file(self):
        # Each name has a place on the page already, but for another function.
        for file, old, new, message in (
                ("rules.rs", "\nfn chain<", "\nfn verdict() {}\nfn chain<", "rules.rs has verdict"),
                ("signatures.rs", "\nimpl Check {\n", "\nimpl Check {\n    pub fn new() -> Self {}\n", "signatures.rs has new"),
                ("rules.rs", "\nfn chain<", "\nimpl Other {\n    async fn verify() {}\n}\n\nfn chain<", "rules.rs has Other::verify"),
                ("genesis.rs", "\nimpl fmt::Display for OpenError {\n",
                 "\nimpl Error for OpenError {\n    fn fmt() {}\n}\n\nimpl fmt::Display for OpenError {\n", "OpenError::fmt more than once")):
            with self.subTest(file=file, new=new):
                self.assertIn(message, self.edited(NODE + file, old, new))
        self.assertIn("header_rules.rs has RealHeaders::threshold", self.edited(DOC, "`RealHeaders::threshold`, ", ""))
        self.assertIn("unknown file", self.edited(DOC, "- `genesis.rs`: ", "- `genesys.rs`: "))

    def test_a_name_stands_for_one_function_of_the_store(self):
        for new in ("pub fn best() {}\n", "impl<F, I, R> Other for ChainStore<F, I, R> {\n    fn best() {}\n}\n",
                    "impl Other for Coins<'_> {\n    fn get() {}\n}\n"):
            with self.subTest(new=new):
                self.assertIn("more than once", self.edited(NODE + "chain.rs", "\nimpl Coins<'_> {\n", f"\n{new}\nimpl Coins<'_> {{\n"))

    def test_the_rules_are_called_by_their_own_name(self):
        for file, old, new in (
                ("signatures.rs", "use core_types::Hash32;", "use core_types::Hash32;\nuse core_types::chain_rules::outworks;"),
                ("rules.rs", "use core_types::chain_rules;\n", "use core_types::chain_rules;\nuse core_types::chain_rules as r;\n"),
                ("genesis.rs", "\nimpl NetworkConfig {\n", "\nuse core_types::{chain_rules::link, Hash32 as H};\n\nimpl NetworkConfig {\n"),
                ("header_rules.rs", "chain_rules::outworks(a, b)", "chain_rules::outworks(a, b) && ask(chain_rules::link)")):
            with self.subTest(file=file, new=new):
                self.assertIn("in another way than to call", self.edited(NODE + file, old, new))

    def test_what_it_cannot_read_is_an_error(self):
        for new in ("#[inline] fn extra() {}", 'extern "C" fn extra() {}', "impl X { fn extra() {} }", "impl X {\n\tfn extra() {}\n}"):
            with self.subTest(new=new):
                self.assertIn("cannot read the function extra", self.edited(NODE + "rules.rs", "\nfn chain<", f"\n{new}\n\nfn chain<"))
        for file in ("chain.rs", "signatures.rs", "header_rules.rs"):
            with self.subTest(file=file):
                path = NODE + file
                self.assertEqual(problems({**self.files, path: self.files[path] + "\nfn extra() {}\n"}),
                                 [f"{path}: this test cannot read the code after the tests"])

    def test_the_functions_of_a_file(self):
        text = ("pub trait T {\n    fn a(x: [u8; 2]) -> u8;\n    fn b(\n        x: u8,\n    ) -> u8;\n    fn c() {\n    }\n}\n"
                "impl<'a> T for X<'a> {\n    fn a(x: [u8; 2]) -> u8 {\n    }\n}\nfn d(x: [u8; 2]) {}\npub(crate) const unsafe fn e() {\n}\n")
        self.assertEqual(rust_functions(text), [("T", "c"), ("X", "a"), ("", "d"), ("", "e")])

    def test_no_other_file_of_the_node_asks_the_rules(self):
        use = "use core_types::chain_rules;\n"
        for path in ("index.rs", "chain.rs", "p2p/headers.rs"):
            with self.subTest(path=path):
                found = problems({**self.files, NODE + path: use + self.files[NODE + path]})
                self.assertEqual(found, [f"{NODE}{path} uses chain_rules, but the page has no place for it"])
        self.assertIn("BlockEntry::link", self.edited(NODE + "index.rs", "pub fn link(&self)", "pub fn block_link(&self)"))

    def test_the_list_may_only_get_shorter(self):
        after = "unproved  link  core_types::a::f\nunproved  link  core_types::a::g  # split out of f\n"
        before = "unproved  link  core_types::a::f\n"
        self.assertEqual(without_reason(before, after), [])
        self.assertEqual(without_reason(before, after.replace("  # split out of f", "")), ["core_types::a::g"])
        self.assertEqual(without_reason("proved    link  core_types::a::f\n", before), ["core_types::a::f"])
        self.assertEqual(without_reason(after, ""), [])
        for text in ("open  link  core_types::a::f\n", before + before, "unproved  link  core_types::a::f  # \n"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                read(text)

    def test_new_functions_have_a_reason(self):
        # The job docs-and-manifests has main next to this checkout.
        base = ROOT.parent / "base"
        if os.environ.get("GITHUB_JOB") == "docs-and-manifests":
            self.assertTrue((base / "ARCHITECTURE.md").is_file(), "main is not where this test looks for it")
        if not (base / LIST).is_file():
            self.skipTest("nothing to compare with")
        missing = without_reason((base / LIST).read_text(encoding="utf-8"), self.files[LIST])
        self.assertEqual(missing, [], "give a reason after each of these in rule-functions.txt")


class ReadCharonTests(unittest.TestCase):
    """What rule_functions.py makes of Charon's answer. The job Rule Code Proofs runs it with the real one."""

    CLAIMS = """\
def claims : List Claim := [
  ⟨`RulesAeneas.read_matches, `RulesAeneas.ReadStmt,
    `core_types.a.T.read,
    "core_types::a::{impl core_types::a::W for core_types::a::T}::read",
    `RulesAeneas.read_refuted⟩]
"""

    def llbc(self, *functions):
        """Functions as (name parts, src). A part in braces is an implementation. If src is a word, it is a trait,
        with a derived implementation, or with one written by hand if the word starts with `my `."""
        traits, impls, functions = [], [], list(functions)
        for i, (parts, src) in enumerate(functions):
            if isinstance(src, str) and src != "Normal":
                derived = [] if src.startswith("my ") else [{"Builtin": "AutomaticallyDerived"}]
                functions[i] = parts, {"TraitImpl": {"trait_ref": {"id": len(traits)}, "impl_ref": {"id": len(impls)}}}
                traits.append({"item_meta": {"name": [{"Ident": [src.removeprefix("my "), 0]}]}})
                impls.append({"src": "Normal", "item_meta": {"attr_info": {"attributes": derived}}})
        decls = [{"def_id": i, "src": src, "item_meta": {"is_local": True, "name": [
            {"Impl": {}} if part.startswith("{") else {"Ident": [part, 0]} for part in parts]}}
            for i, (parts, src) in enumerate(functions)]
        return {"translated": {"fun_decls": [*decls, None], "trait_decls": traits, "trait_impls": impls,
                               "ordered_decls": [{"Fun": {"NonRec": d["def_id"]}} for d in decls]}}

    def test_functions(self):
        text = """\
// Full name: core_types::a::{impl W for core_types::a::T}::read
#[inline(hint)]
pub fn impl_W_for_T::read(_1: u8) -> u8
= <opaque>

pub fn core_types::a::{T}::new(_1: u8) -> T
{
    return
}

// Full name: core_types::a::{impl Clone for T}::clone
pub fn impl_Clone_for_T::clone(_1: u8) -> u8
{
}

// Full name: core_types::a::LIMIT
fn LIMIT() -> u8
{
}
"""
        others = ((["core_types", "a", "{", "read"], "my W"), (["core_types", "a", "{", "new"], "Normal"),
                  (["core_types", "a", "LIMIT"], {"GlobalInitializer": {}}))
        clone = ["core_types", "a", "{", "clone"]
        llbc = self.llbc(*others, (clone, "Clone"))
        want = {"core_types::a::{impl W for T}::read": False, "core_types::a::{T}::new": True}
        self.assertEqual(rule_functions.functions(text, llbc), want)
        with self.assertRaisesRegex(ValueError, "written by hand.*clone"):
            rule_functions.functions(text, self.llbc(*others, (clone, "my Clone")))
        # A function that Charon prints in an unexpected way is an error. Otherwise it would be missing from the list.
        with self.assertRaisesRegex(ValueError, "cannot find these functions.*new"):
            rule_functions.functions(text.replace("pub fn core_types::a", "pub async fn core_types::a"), llbc)

    def test_a_proved_function_is_not_looked_into(self):
        self.assertEqual(rule_functions.pattern("core_types::a::{impl core_types::a::W for core_types::a::T}::read"),
                         "{impl core_types::a::W for core_types::a::T}::read")
        self.assertEqual(rule_functions.pattern("core_types::u256::{core_types::u256::U256}::div_rem"),
                         "core_types::u256::_::div_rem")
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / AXIOMS).parent.mkdir(parents=True)
            (root / AXIOMS).write_text(self.CLAIMS, encoding="utf-8")
            read_name = "core_types::a::{impl W for T}::read"
            original = rule_functions.charon
            self.addCleanup(setattr, rule_functions, "charon", original)
            answer = {read_name: False, "core_types::a::f": True}
            rule_functions.charon = lambda *_: answer
            self.assertEqual(rule_functions.reached(root)[read_name], ("proved", list(METHODS)))
            self.assertEqual(rule_functions.reached(root)["core_types::a::f"], ("unproved", list(METHODS)))
            for wrong in ({read_name: True}, {"core_types::a::f": False}):
                answer = wrong
                with self.assertRaisesRegex(ValueError, "inside"):
                    rule_functions.reached(root)

    def test_usage(self):
        result = subprocess.run([sys.executable, "-I", str(ROOT / "verification/rule_functions.py"), "--blessed"],
                                capture_output=True)
        self.assertEqual(result.returncode, 2)


if __name__ == "__main__":
    unittest.main()
