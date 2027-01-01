#!/usr/bin/env python3
"""Count AGENTS.md §1.7 review passes on a pull request (stdlib only).

Reads the PR, its files, commits, reviews and issue comments from the GitHub REST
API, applies the counting rules in AGENTS.md §1.7, prints a report, and can post
the result as a commit status on the PR head.

  GITHUB_TOKEN=... python3 scripts/check_review_passes.py --repo OWNER/NAME --pr 123
  ... --post-status   # also set the "AGENTS 1.7 Review Passes" commit status

All PR content (bodies, comments, reviews) is untrusted: it is only parsed with
regular expressions here, never executed.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterator
from dataclasses import dataclass, field
import fnmatch
import html
import json
import os
from pathlib import Path
import re
import sys
import urllib.error
import urllib.request

STATUS_CONTEXT = "AGENTS 1.7: Review Passes"
API = os.environ.get("GITHUB_API_URL", "https://api.github.com")

# G1-locked paths (must match the G1 job in .github/workflows/ci-gates.yml).
G1_GLOBS = [
    "CONSTITUTION.md", "deny.toml", "LEDGER.json", "INCENTIVES.md", ".github/workflows/*",
    # Once this is committed, no file of the frozen specification can change without a G1 change.
    "SPEC-MANIFEST.sha256", "lean/consensus-registry.yaml",
    # Git rewrites files at checkout as these say, for example with working-tree-encoding=ASCII//TRANSLIT.
    # So CI could run and compile another text than the diff of a locked file shows (Claude review of #598).
    "*.gitattributes",
    # Every Lean package under lean/, present or future. Axioms.lean binds each locked theorem to its
    # *Stmt, so unlocked it could be weakened together with a proof file. The other three decide which
    # file supplies a module and which Lean checks it: a srcDir change could swap in an unlocked copy
    # of a spec. AxiomCheck.lean stays editable, because Axioms.lean requires every locked theorem in it.
    "lean/*Spec.lean", "lean/*/Axioms.lean", "lean/*/lakefile.*", "lean/*/lake-manifest.json",
    "lean/*/lean-toolchain",
    # Shared definitions for specs. In a file that a spec imports, a definition or instance can
    # change what the spec's statements say. scripts/lean_check.py fails if a locked module imports an unlocked one.
    "lean/CoreLemmas/CoreLemmas.lean", "lean/CoreLemmas/CoreLemmas/Basic.lean",
    # The proofs about the Rust rule code (#528), with the scripts that compare the translation and
    # pin its tools.
    "verification/rules-aeneas/*Spec.lean", "verification/rules-aeneas/Axioms.lean",
    "verification/rules-aeneas/lakefile.*", "verification/rules-aeneas/lake-manifest.json",
    "verification/rules-aeneas/lean-toolchain", "verification/rules-aeneas/check.sh",
    "verification/rules-aeneas/install.sh",
    # The proof that the Aegis spending limits follow their rules.
    "verification/aegis-aeneas/*Spec.lean", "verification/aegis-aeneas/Axioms.lean",
    "verification/aegis-aeneas/lakefile.*", "verification/aegis-aeneas/lake-manifest.json",
    "verification/aegis-aeneas/lean-toolchain", "verification/aegis-aeneas/check.sh",
    # What decides if the signature check is proved. No CI job runs it yet, and the statements and the script that it
    # needs are not locked. That comes with the job. The same holds for all of verification/fips205-agree.
    "verification/slh-verify-aeneas/Axioms.lean",
    # The rule proofs are about the programs that these two build. A change here could build other rules, and the
    # proof job does not run this script (review of #600).
    "scripts/repro_build.sh", "scripts/release-toolchain.env",
    # What puts those programs into the folder that people download (review of #813).
    "scripts/release_build.sh", "scripts/release_licences.py", "scripts/musl-*-COPYRIGHT",
    # What G2 runs to judge a PR. It runs the PR's own copy, which a PR without the label cannot change.
    "scripts/install_lean.sh", "scripts/lean_check.py", "scripts/lean_export.lean",
    "scripts/spec_manifest.py", "scripts/test_axiom_audits.py", "scripts/test_g2_stmt_binding.py",
    "scripts/test_lean_check.py", "scripts/test_proof_inventory.py", "scripts/test_spec_manifest.py",
    # The permanent tests of people who broke an earlier version, and their records (breaks/README.md).
    # The script runs them by name in G3.
    "breaks/*", "crates/*/tests/break_*.rs", "scripts/run_breaks.py",
]

# What the Aegis release gate trusts: its checks, and the lists that say what a
# person has reviewed (aegis/android/README.md, "Safety gate").
AEGIS_GATE_GLOBS = [
    "scripts/aegis_apk_surface.py", "scripts/aegis_release_gate.py", "scripts/verify_aegis_apk.py",
    "aegis/android/apk-surface.txt", "aegis/android/accepted-findings.json", "aegis/android/security-review.json",
    "aegis/android/make-candidate.sh", "aegis/android/mobsf.sh", "aegis/android/shipped-crates.sh",
    "aegis/android/network-test/*",
    # What decides which code and libraries go into the app, and with which tools.
    "aegis/android/app/build.gradle.kts", "aegis/android/build.sh", "aegis/android/gradle.sh", "aegis/android/build.gradle.kts",
    "aegis/android/settings.gradle.kts", "aegis/android/gradle.properties", "aegis/android/tree-hash.sh",
    "aegis/android/release-evidence.json", "scripts/aegis_sbom.py", "aegis/android/gradle/verification-metadata.xml", "aegis/android/release-toolchain.env",
    # The tests that a release must pass.
    "aegis/android/check-release-signing.sh", "aegis/android/jni-smoke/run.sh", "aegis/android/jni-smoke/build.gradle.kts",
    "aegis/android/jni-smoke/gradle/verification-metadata.xml", "aegis/android/restart-test/build.sh", "aegis/android/restart-test/ci.sh",
    "aegis/android/restart-test/run.sh",
]

# Paths that put a PR in the §1.7 multi-pass category, besides every G1-locked path except the ledger.
# Other consensus-rule changes in crates/ cannot be detected from paths; maintainers add the
# `multi-pass-review` label.
CATEGORY_GLOBS = [
    *AEGIS_GATE_GLOBS,
    "ARCHITECTURE.md", "AGENTS.md", "CLAUDE.md", "REVIEW.md", "LESSONS.md", "CONTRIBUTING.md",
    "SECURITY.md", "docs/mining-fairness.md",
    ".agents/skills/*", ".claude/skills/*", "lessons/*", "scripts/repo_lint.py",
    "scripts/lesson_id.py", "scripts/check_review_passes.py", "scripts/check_learning_rollout.py",
    "scripts/review_package.py", "scripts/openrouter_review.py", "scripts/public_api.py",
    "scripts/aegis_inputs.py",
    "scripts/check_gradle_licences.py", "aegis/android/gradle-licences.json", "rfcs/*",
    # The rules in Rust, the node code that asks them, and the files that say which code those names mean.
    "crates/core-types/src/*", "crates/core-types/Cargo.toml", "crates/node/Cargo.toml", "crates/node/src/lib.rs",
    "crates/node/src/rules.rs", "crates/node/src/spending.rs",
    "crates/node/src/header_rules.rs", "crates/node/src/signatures.rs",
    "*Spec.lean", "lean/*/Axiom*.lean",
    *(glob for glob in G1_GLOBS if glob != "LEDGER.json"),
]
CATEGORY_LABEL = "multi-pass-review"

# Not G1-locked, but a PR that touches these needs a counted maintainer pass on its
# head too: CI runs main's copy of the public-API checker and of the Android Gradle
# licence checker, and the maintainer labels that run a PR's own copy are not bound
# to a commit (AGENTS.md §2 G3d for the first, §1.7 for the second). The Gradle licence table is where build-only
# licence exceptions are granted, so the maintainer reviews every change to it.
# The Aegis release gate runs the PR's own copies, so for it this pass is the only check.
# scripts/aegis_inputs.py decides whether the Aegis gates run at all; CI runs main's copy.
MAINTAINER_PASS_GLOBS = [
    *AEGIS_GATE_GLOBS,
    "scripts/public_api.py", "scripts/check_gradle_licences.py", "aegis/android/gradle-licences.json",
    "scripts/aegis_inputs.py",
]

# Model family is decided by the model, never by the harness: Antigravity, OpenCode
# and Cursor can all run models from several vendors.
# No \b after a name: a version may be glued to it ("Gemini3 Pro", "GeminiPro").
FAMILY_PATTERNS = [
    ("anthropic", r"\b(claude|opus|sonnet|haiku|fable)"),
    ("openai", r"\b(gpt|chatgpt|codex|o[1-9])"),
    ("google", r"\b(gemini|gemma)"),
    ("xai", r"\bgrok"),
    ("deepseek", r"\bdeepseek"),
    ("moonshot", r"\bkimi"),
    ("alibaba", r"\bqwen"),
    ("meta", r"\b(llama|muse)"),
    ("mistral", r"\b(mistral|devstral|codestral)"),
]

# One counted pass must come from one of these families: Codex, or Gemini in any
# harness (AGENTS.md §1.7). When both helped write a change no pass can meet this,
# and the count stays red: an exemption would let a stray disclosure line lift the rule.
REQUIRED_FAMILIES = {"openai", "google"}
# FAMILY_PATTERNS match broadly, which is safe for disclosures but not here: Gemma, GPT-OSS
# (which Antigravity also offers), GPT-NeoX or "GLM-5 in Codex CLI" are neither Codex nor Gemini.
# The name must come first, but vendor or API prefixes are fine. A harness in the model field
# ("Codex CLI running Falcon 3", "Gemini API: Phi-4") hides which model ran, so it does not count.
REQUIRED_MODEL = re.compile(
    r"(?i)(?!.*(?:\bgemma|(?:\b|gpt)oss(?![a-z])|\bglm|\bminimax))"
    r"(?!.*\b(?:cli|api|app|sdk|plugin|harness|running)\b(?<!codex github app))"
    r"(?:(?:openai|google|models|vertex ai|google-vertex|azure|github-copilot|openrouter)[/: ]+)*"
    r"(?:(?:gemini(?:pro|flash)?|codex|chatgpt)(?![a-z])|gpt(?:[- ]?\d+(?:\.\d+)*o?(?!\.?\w)|(?=,|$)))")

AI_LINE = re.compile(
    r"^Reviewer:\s*@(?P<handle>[A-Za-z0-9][A-Za-z0-9-]*(?:\[bot\])?)\s+via\s+(?P<harness>.+?)\s+"
    r"\((?P<model>[^()]+)\),\s*session\s+(?P<session>\S+?)\s+[—–-]+\s+(?P<tail>.+)$"
)
HUMAN_LINE = re.compile(
    r"^Reviewer:\s*@(?P<handle>[A-Za-z0-9][A-Za-z0-9-]*)\s+\(human\)\s+[—–-]+\s+(?P<tail>.+)$"
)
SHA_LINE = re.compile(r"(?im)^Commit Reviewed:\s*`?([0-9a-f]{40})`?\s*$")
# Markdown marks around the label or the verdict are fine, except ">": a quoted verdict is not the
# reviewer's own. One class for blanks and marks
# after the colon: "\s*\**\s*" took a minute on a comment of 65,000 line feeds.
# The template's "APPROVE | COMMENT | REQUEST CHANGES" is no verdict; an objection always is one.
VERDICT_LINE = re.compile(r"(?im)^[ \t#*_`+\-\d.)]*Verdict[*_`]*:[\s*_`]*(REQUEST CHANGES|(?:APPROVE|COMMENT)"
                          r"(?!.*[|/][ \t*_`]*(?:APPROVE|COMMENT|REQUEST CHANGES)(?![a-z])))")
# Disclosure lines match anywhere on a line, in any Markdown form (list, heading,
# quote, table). Over-matching prose only excludes more families, which is the
# safe direction; anchoring kept missing valid forms.
# The label's hyphens may be non-breaking ones, spaces or underscores.
HYPHEN = r"[-\u2010\u2011 _]"
LABEL = rf"(assisted{HYPHEN}by|co{HYPHEN}authored{HYPHEN}by)"
DISCLOSURE = re.compile(rf"(?im){LABEL}[^:\n]*:\**\s*(.+|\Z)$")
LIST_ITEM = re.compile(r"([ \t>]*)(?:[-*+]|\d+[.)])[ \t]+(.+)")
NO_DISCLOSURE = re.compile(r"(?i)^[`*\s]*(none|n/a|null)\b")
# A harness-only line blocks AI passes only where it is the line's own field (after
# list, quote, heading, table or emphasis markup; never inside backticks), so prose
# that quotes one, such as "`Assisted-by: Antigravity` hides the family", does not
# block a PR.
DISCLOSURE_FIELD = re.compile(rf"(?i)^[\s>*#+\-|_\[\]xX\d.)]*{LABEL}")
# What ends the lines that belong to a disclosure: a blank line, a heading or another field ("Name: ...").
NEW_BLOCK = re.compile(r"[ \t>]*(?:$|#)")
OTHER_FIELD = re.compile(r"[\s>*+\-|_`\d.)]*[A-Za-z][^:]*:")
# The addresses of tools. Any other noreply address could be a person's.
TOOL_ADDRESS = re.compile(r"(?i)<(?:noreply@(?:anthropic|openai)\.com|cursoragent@cursor\.com)>")
ADDRESS = re.compile(r"<[^<>\s@]+@[^<>\s]+>")
NOREPLY_LOGIN = re.compile(r"(?i)<(?:\d+\+)?([A-Za-z0-9][A-Za-z0-9-]*(?:\[bot\])?)@users\.noreply\.github\.com>")
# GitHub App reviewers whose identity GitHub itself vouches for ("[bot]" logins
# cannot be taken by user accounts). Their passes need no Reviewer: header.
CODEX_BOT = "chatgpt-codex-connector[bot]"
CODEX_STATE = re.compile(r"<!--\s*codex-review-state:v1\s+(.+?)\s*-->", re.S)
NON_AUTHOR_ACCOUNTS = {"web-flow", "github-actions[bot]"}


def plain(text: str) -> str:
    """text without Markdown marks ("_" is a word character, so "_Gemini_" would hide a family from \\b),
    with plain hyphens."""
    return " ".join(re.sub(r"[`*_]", " ", re.sub(r"[\u2010\u2011]", "-", text)).split()).replace(" ,", ",")


# A comment, or a tag with its attributes. An address such as <bob@example.org> is no tag.
TAG = r"""<!--.*?(?:-->|\Z)|</?[a-zA-Z][a-zA-Z0-9-]*(?:[\s/](?:"[^"]*"|'[^']*'|[^"'<>])*)?>"""


def rendered(text: str) -> str:
    """text as a reader of the page sees it: without HTML comments and tags, and with "&#45;" as "-"."""
    return html.unescape(re.sub(TAG, "", text, flags=re.S))


def families_in(text: str) -> set[str]:
    lower = plain(text).lower()
    return {fam for fam, pat in FAMILY_PATTERNS if re.search(pat, lower)}


def matches(path: str, globs: list[str]) -> bool:
    # fnmatch's "*" also matches "/", so "rfcs/*" and "*Spec.lean" cover nested paths.
    return any(fnmatch.fnmatch(path, g) for g in globs)


@dataclass
class Pass:
    url: str
    poster: str
    at: str
    kind: str  # "ai" | "human"
    handle: str
    model: str = ""
    family: str = ""
    session: str = ""
    sha: str = ""
    verdict: str = ""
    dismissed: bool = False
    problems: list[str] = field(default_factory=list)


class GitHub:
    def __init__(self, token: str | None):
        self.token = token

    def request(self, method: str, path: str, body: dict | None = None):
        req = urllib.request.Request(API + path, method=method, data=json.dumps(body).encode() if body else None)
        req.add_header("Accept", "application/vnd.github+json")
        req.add_header("X-GitHub-Api-Version", "2022-11-28")
        if self.token:
            req.add_header("Authorization", f"Bearer {self.token}")
        with urllib.request.urlopen(req, timeout=30) as resp:
            return json.load(resp)

    def pages(self, path: str) -> list:
        out, page = [], 1
        sep = "&" if "?" in path else "?"
        while True:
            batch = self.request("GET", f"{path}{sep}per_page=100&page={page}")
            out.extend(batch)
            if len(batch) < 100:
                return out
            page += 1


def disclosures(text: str) -> Iterator[re.Match]:
    """Every DISCLOSURE match, also one on the line that an empty label above it takes as its value."""
    at = 0
    while m := DISCLOSURE.search(text, at):
        yield m
        value = text.rfind("\n", 0, m.start(2)) + 1
        at = value if value > m.start() and DISCLOSURE_FIELD.match(text[value:m.end()]) else m.end()


def list_below(text: str, m: re.Match) -> list[str]:
    """The further items when a DISCLOSURE match has an empty label with a list below it."""
    label, first = (LIST_ITEM.match(text, text.rfind("\n", 0, at) + 1) for at in (m.start(), m.start(2)))
    # An item level with the label is the next field of the PR template, not a disclosure.
    if not first or label and len(first[1]) <= len(label[1]):
        return []
    items, end = [], m.end()
    while True:
        blank = re.compile(r"\s*\n").match(text, end)
        item = blank and LIST_ITEM.match(text, blank.end())
        if not item or len(item[1]) < len(first[1]):
            return items
        items.append(item[2])
        end = item.end()


def lines_below(text: str, start: int, end: int) -> list[str]:
    """The lines right below a disclosure (from start to end) that are still part of it."""
    def indent(at: int) -> int:
        return re.compile(r"[ \t>]*").match(text, at).end() - at

    level, out = indent(start), []
    while (at := text.find("\n", end) + 1):
        end = text.find("\n", at)
        end = len(text) if end < 0 else end
        line = text[at:end].rstrip()
        # A level line with a colon is the next field, unless a model stands before the colon.
        field = OTHER_FIELD.match(line) if indent(at) <= level else None
        if NEW_BLOCK.match(line) or field and not families_in(field[0]):
            break
        out.append(line)
    return out


def no_value(text: str, m: re.Match) -> bool:
    """Whether a DISCLOSURE match has nothing after its label, so that its value is the next part of the text."""
    if "\n" not in text[m.end(1):m.start(2)]:
        return not m[2]
    line = text[text.rfind("\n", 0, m.start(2)) + 1:m.end(2)]
    if DISCLOSURE_FIELD.match(line):  # under a template's empty line, the label may follow with its value
        return False
    field = OTHER_FIELD.match(line)
    new_paragraph = text.count("\n", m.end(1), m.start(2)) > 1 and not LIST_ITEM.match(line)
    return bool(NEW_BLOCK.match(line) or new_paragraph or field and not families_in(field[0]))


def scan_disclosures(text: str) -> tuple[set[str], list[str]]:
    """Return the model families disclosed in text, and its harness-only Assisted-by lines.

    Read as written and as shown on the page: a comment may hold a disclosure, or split its label.
    """
    families, ambiguous = scan_text(text)
    if (shown := rendered(text)) != text:
        more, unclear = scan_text(shown)
        families, ambiguous = families | more, list(dict.fromkeys(ambiguous + unclear))
    return families, ambiguous


def scan_text(text: str) -> tuple[set[str], list[str]]:
    families: set[str] = set()
    ambiguous: list[str] = []
    for m in disclosures(text):
        values = [m.group(2), *list_below(text, m)]
        families |= set().union(*map(families_in, values))
        # An Assisted-by line that names only a harness (Antigravity, Cursor, ...)
        # hides which family wrote the change: no AI pass can be checked against it.
        start = text.rfind("\n", 0, m.start()) + 1
        if not DISCLOSURE_FIELD.match(text[start:m.end()]):
            continue
        # Lines below only add families: prose there must not make a clear disclosure unclear.
        families |= families_in(" ; ".join(lines_below(text, start, m.end())))
        if m.group(1).lower().startswith("assisted"):
            if no_value(text, m):
                values = [""]
            ambiguous += [v.strip() for v in values if not families_in(v) and not NO_DISCLOSURE.match(v)]
    return families, ambiguous


def co_authors(text: str) -> tuple[list[str], list[str]]:
    """Return the lines that belong to Co-Authored-By labels, as written and as shown on the page, and those
    of them that name somebody without a GitHub noreply address."""
    lines: list[str] = []
    unknown: list[str] = []
    for source in dict.fromkeys((text, rendered(text))):
        for m in disclosures(source):
            start = source.rfind("\n", 0, m.start()) + 1
            if m[1].lower().startswith("assisted") or not DISCLOSURE_FIELD.match(source[start:m.end()]):
                continue
            value_at = source.rfind("\n", 0, m.start(2)) + 1
            first = source[value_at:m.end()]
            values = [m[2], *list_below(source, m)]
            below = lines_below(source, start, m.end())
            lines += [*values, *below]
            # Who is named below an empty label gives no pass, but other text there blocks nobody else. A label on
            # the next line is read by itself.
            if value_at > start and DISCLOSURE_FIELD.match(first) or no_value(source, m) and not re.match(
                    rf"[^:<>]*{ADDRESS.pattern}", first):
                continue
            indent = len(source[start:m.end()]) - len(source[start:m.end()].lstrip())
            # In a value or its indented next line, every name needs an address. Other lines below may be prose.
            # A note in brackets is no name, and a comma in quotes divides none.
            entries: list[str] = []
            for line in (*values, *(b for b in below if len(b) - len(b.lstrip()) > indent)):
                if not NO_DISCLOSURE.match(line):
                    line = re.sub(r"\([^()]*\)", "", re.sub(r'"[^"]*"', "name", line))
                    entries += [e for e in re.split(r"[,;&]|\band\b", line) if e.strip(" \t*_`.")]
            unknown += [e.strip() for e in entries if not ADDRESS.search(e)]
            unknown += [a for line in (*values, *below) for a in ADDRESS.findall(line)
                        if not (NOREPLY_LOGIN.match(a) or TOOL_ADDRESS.match(a))]
    return list(dict.fromkeys(lines)), list(dict.fromkeys(unknown))


def parse_pass(body: str, url: str, poster: str, at: str) -> Pass | None:
    lines = [ln.strip() for ln in (body or "").splitlines() if ln.strip()]
    if not lines or not lines[0].startswith("Reviewer:"):
        return None
    first = " ".join(lines[0].split())  # a long run of blanks would keep AI_LINE busy
    m = AI_LINE.match(first)
    if m:
        session = re.search(r"[^\W_](?:.*[^\W_])?", m["session"])  # without Markdown marks or a comma around it
        p = Pass(url, poster, at, "ai", m["handle"], model=plain(m["model"]), session=session[0] if session else "")
        fams = families_in(p.model)
        if len(fams) == 1:
            p.family = fams.pop()
        else:
            p.problems.append(f"model '{p.model}' does not name exactly one known model family")
        if len(p.session) < 8 or re.fullmatch(r"[\d-]+", p.session):
            p.problems.append("session id is missing or looks like a date")
    else:
        m = HUMAN_LINE.match(first)
        if not m:
            p = Pass(url, poster, at, "?", "")
            p.problems.append("Reviewer: line is not in a canonical REVIEW.md §5 form")
            return p
        p = Pass(url, poster, at, "human", m["handle"])
    sha = SHA_LINE.search(body)
    p.sha = sha.group(1).lower() if sha else ""
    # Lines that disagree leave the verdict unreadable, which blocks: the first may only repeat an older one.
    verdicts = {v.upper() for v in VERDICT_LINE.findall(body)}
    p.verdict = verdicts.pop() if len(verdicts) == 1 else ""
    if p.handle.lower() != poster.lower():
        p.problems.append(f"handle @{p.handle} is not the posting account @{poster}")
    return p


def parse_codex_state(body: str, url: str, at: str) -> tuple[Pass | None, str | None]:
    """Turn the Codex App's review-summary comment into a pass on the commit it covers.

    The summary carries a machine-readable state block that Codex edits in place:
    code_review / security_review, each with commit_sha, status and
    has_unresolved_findings. A completed code review is an OpenAI-family pass on
    that commit; unresolved findings from either review on that commit make it
    REQUEST CHANGES until they are resolved. Also returns the commit of a completed
    security review with unresolved findings, which blocks that commit on its own,
    with or without a matching code review.
    """
    m = CODEX_STATE.search(body or "")
    if not m:
        return None, None
    try:
        state = json.loads(html.unescape(m.group(1)))
    except ValueError:
        return None, None
    sec = state.get("security_review") or {}
    sec_block = sec.get("commit_sha") if (sec.get("status") == "completed"
                                          and sec.get("has_unresolved_findings")) else None
    code = state.get("code_review") or {}
    if code.get("status") != "completed" or not code.get("commit_sha"):
        return None, sec_block
    sha = code["commit_sha"]
    unresolved = bool(code.get("has_unresolved_findings")) or sec_block == sha
    return Pass(url, CODEX_BOT, at, "ai", CODEX_BOT, model="Codex GitHub App", family="openai",
                session=f"codex-app:{sha}", sha=sha,
                verdict="REQUEST CHANGES" if unresolved else "APPROVE"), sec_block


LESSON_ID = re.compile(r"L(?:[0-9]{3,}|-[0-9]{6}-[a-z0-9]{4})")


def decision_lines(body: str):
    """Ignore template comments and fenced examples in the PR description."""
    fence = ""
    comment = False
    for line in body.splitlines():
        if fence:
            # CommonMark closing fence: at most three spaces of indent, at least
            # as long as the opener, and nothing after it but blanks.
            if re.fullmatch(rf" {{0,3}}{re.escape(fence[0])}{{{len(fence)},}}[ \t]*", line):
                fence = ""
            continue
        if not comment:
            opening = re.match(r"^ {0,3}(?:(`{3,})[^`]*$|(~{3,}))", line)
            if opening:
                fence = opening[1] or opening[2]
                continue
        # Four spaces or a tab make an indented code block or nested example.
        # Skip it before scanning, so an example <!-- cannot hide later lines.
        if not comment and line.startswith(("    ", "\t")):
            continue
        # Only paired, equal-width backtick runs form a same-line code span.
        # A literal <!-- inside one must not hide the rest of the description.
        tokens = list(re.finditer(r"`+|<!--|-->", line))
        last = {m[0]: m.start() for m in tokens if m[0].startswith("`")}
        visible = []
        start = 0
        span = ""
        for match in tokens:
            token = match[0]
            if comment:
                if token == "-->":
                    comment = False
                    start = match.end()
            elif span:
                if token == span:
                    span = ""
            elif token == "<!--":
                visible.append(line[start:match.start()])
                comment = True
            elif last.get(token, -1) > match.start():
                span = token
        if not comment:
            visible.append(line[start:])
        text = "".join(visible)
        # Text left after a comment closes on this line follows the same rule.
        if text.startswith(("    ", "\t")):
            continue
        text = text.strip()
        if text.startswith("Learning:"):
            yield text


def learning_error(body: str, changes: list[dict]) -> str:
    """Validate the PR's decision against file metadata and the trusted checkout."""
    lines = list(decision_lines(body))
    if len(lines) != 1:
        return "Include exactly one Learning: line in PR body (LESSONS.md)"
    field, sep, reason = lines[0].partition(" | ")
    parts = field.split()
    if len(parts) < 2 or parts[0] != "Learning:" or not sep or not re.search(r"\w", reason):
        return "Use Learning: <decision> | <reason> (LESSONS.md)"
    kind, *refs = parts[1:]
    added = {f["filename"] for f in changes if f.get("status") in ("added", "renamed", "copied")
             and re.fullmatch(r"lessons/entries/[^/]+\.json", f["filename"])}
    if kind == "new" or added:
        if (kind != "new" or not refs or not all(LESSON_ID.fullmatch(r) for r in refs)
                or added != {f"lessons/entries/{r}.json" for r in refs}):
            return "Use Learning: new with all and only the added lesson IDs"
    elif kind == "existing":
        root = Path(__file__).resolve().parents[1] / "lessons" / "entries"
        if not refs or not all(len(r) <= 240 and LESSON_ID.fullmatch(r) and (root / f"{r}.json").is_file()
                               for r in refs):
            return "Cite existing lesson IDs from main"
    elif kind == "prevented":
        retained = {f["filename"] for f in changes if f.get("status") != "removed"}
        if not refs or not set(refs) <= retained:
            return "Cite changed, retained files for structural prevention"
    elif kind == "deferred":
        if len(refs) != 1 or not re.fullmatch(r"#[1-9][0-9]*", refs[0]):
            return "Cite a tracking issue number for deferred learning"
    elif kind != "none" or refs:
        return "Unknown learning decision or unexpected references (LESSONS.md)"
    return ""


def evaluate(gh: GitHub, repo: str, number: int) -> dict:
    pr = gh.request("GET", f"/repos/{repo}/pulls/{number}")
    head = pr["head"]["sha"]
    labels = {lab["name"] for lab in pr.get("labels", [])}
    # A rename counts as touching both its old and its new path.
    changes = list(gh.pages(f"/repos/{repo}/pulls/{number}/files"))
    files = [path for f in changes
             for path in (f["filename"], f.get("previous_filename")) if path]
    commits = gh.pages(f"/repos/{repo}/pulls/{number}/commits")
    # GitHub lists at most 3,000 files and 250 commits, and a file or a disclosure after that is not seen.
    cut_short = len(changes) < pr.get("changed_files", 0) or len(commits) < pr.get("commits", 0)

    in_category = CATEGORY_LABEL in labels or any(matches(f, CATEGORY_GLOBS) for f in files)
    touches_g1 = any(matches(f, G1_GLOBS) for f in files)
    needs_maintainer = touches_g1 or any(matches(f, MAINTAINER_PASS_GLOBS) for f in files)

    authors = {pr["user"]["login"].lower()}
    authoring_text = pr.get("body") or ""
    for c in commits:
        for role in ("author", "committer"):
            if c.get(role) and c[role].get("login"):
                authors.add(c[role]["login"].lower())
        authoring_text += "\n\n" + c["commit"]["message"]  # apart, or a subject would continue a trailer
    # Human co-authors: GitHub noreply addresses name the login; otherwise the
    # whole trailer is kept so a handle appearing in it is excluded too.
    co_author_lines, unknown_co_authors = co_authors(authoring_text)
    for line in co_author_lines:
        authors |= {login.lower() for login in NOREPLY_LOGIN.findall(line)}
    authors -= NON_AUTHOR_ACCOUNTS
    authoring_families, ambiguous_disclosures = scan_disclosures(authoring_text)

    raw = []
    for r in gh.pages(f"/repos/{repo}/pulls/{number}/reviews"):
        if r.get("user"):
            raw.append((r.get("body") or "", r["html_url"], r["user"]["login"], r.get("submitted_at") or "",
                        r.get("state") == "DISMISSED"))
    bot_passes = []
    codex_security_blocks: set[str] = set()
    for c in gh.pages(f"/repos/{repo}/issues/{number}/comments"):
        if not c.get("user"):
            continue
        if c["user"]["login"] == CODEX_BOT and c["user"].get("type") == "Bot":
            bp, sec_block = parse_codex_state(c.get("body") or "", c["html_url"],
                                              c.get("updated_at") or c.get("created_at") or "")
            if sec_block:
                codex_security_blocks.add(sec_block)
            if bp:
                bot_passes.append(bp)
            continue
        raw.append((c.get("body") or "", c["html_url"], c["user"]["login"], c.get("created_at") or "", False))

    passes = []
    for body, url, poster, at, dismissed in raw:
        p = parse_pass(body, url, poster, at)
        if p:
            p.dismissed = dismissed
            passes.append(p)
    passes += bot_passes

    perm_cache: dict[str, bool] = {}

    def is_maintainer(login: str) -> bool:
        if login not in perm_cache:
            try:
                perm = gh.request("GET", f"/repos/{repo}/collaborators/{login}/permission")
                perm_cache[login] = perm.get("role_name") in ("admin", "maintain")
            except urllib.error.HTTPError:
                perm_cache[login] = False
        return perm_cache[login]

    def family_helped(p: Pass) -> str:
        return f"{p.family} models helped write this change (Assisted-by / Co-Authored-By)"

    for p in passes:
        if p.sha != head:
            p.problems.append("Commit Reviewed is not the current head" if p.sha else "no Commit Reviewed SHA")
    # The checks below read text that the author can edit after the review, so they decide only whether a pass
    # counts or lifts an earlier objection. An objection blocks without them.
    on_head = [p for p in passes if not p.problems]
    for p in passes:
        if p.kind == "human" and (p.handle.lower() in authors or any(
                re.search(rf"(?<![\w-]){re.escape(p.handle.lower())}(?![\w-])", ln.lower()) for ln in co_author_lines)):
            p.problems.append("a PR author cannot give a human pass on their own change")
        if p.kind == "human" and unknown_co_authors:
            p.problems.append(f"a co-author has no GitHub noreply address ({unknown_co_authors[0][:60]!r}), so nobody "
                              "can tell that the reviewer is somebody else")
        if p.kind == "ai":
            if ambiguous_disclosures:
                p.problems.append(f"Assisted-by names no model family ({ambiguous_disclosures[0][:60]!r}); "
                                  "name the model so AI passes can be checked")
            if p.family and p.family in authoring_families:
                p.problems.append(family_helped(p))
            if p.session and p.session.lower() in authoring_text.lower():
                p.problems.append("session id appears in the PR body or commits, so it is an authoring session")
            if p.poster.lower() in authors and not is_maintainer(p.poster):
                p.problems.append("only maintainers may post AI passes on their own PRs")

    # A poster's later pass supersedes only that poster's earlier pass for the same
    # family (or their own human pass); nobody can overwrite someone else's verdict.
    def may_lift(p: Pass) -> bool:
        """Whether p withdraws an earlier objection of its account. It must be one that could count, except that
        a person may always withdraw their own, and that its family may have helped to write the change."""
        return not p.dismissed and (p.kind == "human" or not p.problems or p.problems == [family_helped(p)])

    latest: dict[str, Pass] = {}
    objections: dict[str, Pass] = {}
    for p in sorted(on_head, key=lambda p: p.at):
        key = f"ai:{p.family}:{p.poster.lower()}" if p.kind == "ai" else f"human:{p.handle.lower()}"
        if not p.problems:
            latest[key] = p
        if p.verdict not in ("APPROVE", "COMMENT"):
            objections[key] = p
        elif may_lift(p):
            objections.pop(key, None)
    standing = sorted(latest.values(), key=lambda p: p.at)

    # Every standing blocking verdict holds, whichever family or account gave it.
    # A dismissed GitHub review still blocks; it never counts as a positive pass.
    # A pass whose verdict cannot be read blocks too: it may be an objection.
    blocking = sorted(objections.values(), key=lambda p: p.at)
    unreadable = [p for p in blocking if not p.verdict]
    for p in unreadable:
        p.problems.append("no readable Verdict line, so it blocks until its account corrects it or posts a new pass")
    if (head in codex_security_blocks
            and not any(p.poster == CODEX_BOT for p in blocking)):
        blocking.append(Pass("", CODEX_BOT, "", "ai", CODEX_BOT, model="Codex security review",
                             family="openai", sha=head, verdict="REQUEST CHANGES"))
    for p in standing:
        if p.dismissed and p.verdict in ("APPROVE", "COMMENT"):
            p.problems.append("GitHub review was dismissed")
    # Whatever blocks is decided above, an objection is never one of the passes that count.
    standing = [p for p in standing if p.verdict in ("APPROVE", "COMMENT") and not p.dismissed]

    def names_required_model(p: Pass) -> bool:
        # The name found must be of the family that the authoring check used (GPT review of #684).
        m = REQUIRED_MODEL.match(p.model)
        return bool(m) and p.family in REQUIRED_FAMILIES and families_in(m[0]) == {p.family}

    # Counting: one pass per model family, review session and posting account (AI),
    # one per account (human); a human pass does not add to an AI pass from the same account.
    # A maintainer's pass is preferred as its family's representative.
    def select(first: Pass | None) -> tuple[list[Pass], list[tuple[Pass, str]]]:
        chosen: list[Pass] = []
        not_independent: list[tuple[Pass, str]] = []
        for p in sorted(standing, key=lambda p: (p is not first, needs_maintainer and not is_maintainer(p.poster),
                                                 not names_required_model(p), p.at)):
            if p.kind != "ai" or p.family in {c.family for c in chosen}:
                continue
            if p.poster.lower() in {c.poster.lower() for c in chosen}:
                not_independent.append((p, "same posting account as another counted pass"))
                continue
            if p.session.lower() in {c.session.lower() for c in chosen}:
                not_independent.append((p, "same session as another counted pass"))
                continue
            chosen.append(p)
        ai_handles = {p.handle.lower() for p in chosen}
        for p in standing:
            if p.kind == "human" and p.handle.lower() in ai_handles:
                not_independent.append((p, "same posting account as another counted pass"))
            elif p.kind == "human":
                chosen.append(p)
        return chosen, not_independent

    def rules_met(chosen: list[Pass]) -> tuple[bool, bool, bool]:
        """In the order in which the status names the first rule that is not met."""
        return (len(chosen) >= 2, not needs_maintainer or any(is_maintainer(p.poster) for p in chosen),
                any(map(names_required_model, chosen)))

    # Try each pass as its family's representative, so that none hides a valid choice (reviews of #678 and
    # #871). If no choice meets all rules, the status names what the best one lacks.
    options = [select(first) for first in (None, *standing)]
    counted, not_independent = max(options, key=lambda o: (all(rules_met(o[0])), rules_met(o[0])))
    for p, problem in not_independent:
        p.problems.append(problem)

    maintainers = {p.poster for p in counted if needs_maintainer and is_maintainer(p.poster)}

    if not in_category:
        state, desc = "success", "Not a §1.7 multi-pass PR"
    elif blocking:
        state, desc = "failure", f"{len(blocking)} pass(es) on head request changes"
        if unreadable:
            desc += f" or have no readable Verdict line ({len(unreadable)})"
    elif len(counted) < 2:
        state, desc = "failure", f"{len(counted)}/2 independent passes on head {head[:7]}"
    elif needs_maintainer and not maintainers:
        where = "G1-locked paths" if touches_g1 else "maintainer-reviewed gate files"
        state, desc = "failure", f"{where}: no counted pass from a maintainer"
    elif not any(map(names_required_model, counted)):
        state = "failure"
        if REQUIRED_FAMILIES <= authoring_families:
            desc = "OpenAI and Google models both helped write this; the owner decides"
        else:
            desc = f"No counted Codex or Gemini pass on head {head[:7]}"
    else:
        state, desc = "success", f"{len(counted)} independent passes on head {head[:7]}"

    if cut_short:
        state, desc = "failure", "GitHub does not list all files or commits of this PR, so nobody can count its passes"

    problem = learning_error(pr.get("body") or "", changes)
    if problem:
        state = "failure"
        desc = f"{desc}; {problem}"[:140] if in_category else problem

    return {
        "learning_error": problem,
        "pr": number, "head": head, "in_category": in_category, "touches_g1": touches_g1, "needs_maintainer": needs_maintainer,
        "authors": sorted(authors), "authoring_families": sorted(authoring_families),
        "counted": [p.__dict__ for p in counted],
        "not_counted": [p.__dict__ for p in passes if p.problems],
        "state": state, "description": desc,
    }


def open_prs_on(gh, repo: str, sha: str) -> list[int]:
    return sorted(p["number"] for p in gh.pages(f"/repos/{repo}/pulls?state=open")
                  if p["head"]["sha"].lower() == sha)


def count_on_commit(gh, repo: str, pr: int | None, head_sha: str | None) -> dict | None:
    """Count the one open PR on a commit, pinned to that commit.

    The status lives on the commit, not the PR, so a result is returned only for
    the one open PR still on the target commit after its count: a PR can close or
    move while it runs. With --pr the target is that PR's head when first read;
    with --head-sha it is that commit, and a PR that moves off it is never followed
    to its new head. Another open PR on the same commit fails it closed, since one
    PR's result would overwrite the other's. None means no open PR is left on it.
    """
    target = head_sha
    number = pr
    if number is None:
        on = open_prs_on(gh, repo, target)
        if not on:
            print(f"No open PR has head {target}; nothing to do.")
            return None
        number = on[0]
    for _ in range(3):
        result = evaluate(gh, repo, number)
        if target is None:
            target = result["head"]
        sharing = open_prs_on(gh, repo, target)
        if result["head"] == target and sharing == [number]:
            return result
        if len(sharing) > 1:
            result["head"] = target
            result["state"] = "failure"
            result["description"] = (f"Head shared by PRs {', '.join(f'#{n}' for n in sharing)}; "
                                     "close the duplicate to get a status")
            return result
        if not sharing:
            print(f"No open PR has head {target} any more; nothing to post.")
            return None
        number = sharing[0]  # the counted PR left the commit; count the one still on it
    result["head"] = target
    result["state"] = "failure"
    result["description"] = "PRs on this head kept changing during the count; push or re-run to recount"
    return result


def status_matches(gh, repo: str, result: dict) -> bool:
    """Avoid exhausting GitHub's per-commit status limit on periodic recounts."""
    path = f"/repos/{repo}/commits/{result['head']}/status?per_page=100"
    return any(s["context"] == STATUS_CONTEXT and s["state"] == result["state"]
               and s.get("description") == result["description"][:140]
               for s in gh.request("GET", path)["statuses"])


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", required=True)
    target = ap.add_mutually_exclusive_group(required=True)
    target.add_argument("--pr", type=int)
    target.add_argument("--head-sha", help="find the open PR whose head is this commit")
    ap.add_argument("--post-status", action="store_true")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()

    gh = GitHub(os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN"))
    result = count_on_commit(gh, args.repo, args.pr, args.head_sha.lower() if args.head_sha else None)
    if result is None:
        return 0

    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"PR #{result['pr']} head {result['head']}: {result['state'].upper()}: {result['description']}")
        print(f"  authors: {', '.join(result['authors'])}; authoring families: "
              f"{', '.join(result['authoring_families']) or 'none disclosed'}")
        for p in result["counted"]:
            who = f"{p['family']} ({p['model']})" if p["kind"] == "ai" else "human"
            print(f"  counted: @{p['handle']} {who} {p['verdict']} {p['url']}")
        for p in result["not_counted"]:
            print(f"  not counted: @{p['poster']} {p['url']}: {'; '.join(p['problems'])}")

    if args.post_status:
        # Always evaluate live metadata first, even if the head hasn't changed.
        if os.environ.get("GITHUB_EVENT_NAME") == "schedule" and status_matches(gh, args.repo, result):
            print("Current review status is unchanged.")
            return 0
        try:
            gh.request("POST", f"/repos/{args.repo}/statuses/{result['head']}", {
                "state": result["state"], "context": STATUS_CONTEXT,
                "description": result["description"][:140],
            })
            return 0
        except urllib.error.HTTPError as e:  # e.g. read-only token on a fork PR review event
            if os.environ.get("GITHUB_EVENT_NAME") == "schedule":
                raise
            print(f"::warning::could not post commit status ({e.code}); using the job result instead")
    return 0 if result["state"] == "success" else 1


if __name__ == "__main__":
    sys.exit(main())
