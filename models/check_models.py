#!/usr/bin/env python3
"""Checks the Veil models in this folder (README.md).

    check_models.py sections [--bless]    has a section that a model describes changed? (needs only Python)
    check_models.py solver <Veil checkout> is the downloaded solver the one that models.json names? (x86-64 Linux)
    check_models.py run <Veil checkout>   run every model, then each of its planted mistakes
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CONFIG = HERE / "models.json"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROOF, RUN = "#check_invariants\n", "#model_check interpreted "

# Added to each proof, so that a model cannot leave it out.
LIST_AXIOMS = """
#gen_theorems

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n := 0
  let mut ax : NameSet := {}
  for (c, i) in env.constants.map₂.toList do
    if i matches .thmInfo _ then
      n := n + 1
      for a in (← liftCoreM (collectAxioms c)) do ax := ax.insert a
  logInfo m!"CHECKED {n} theorems, axioms: {ax.toList}"
"""


def section(text: str, heading: str) -> str:
    """The text under `heading`, up to the next heading of any level."""
    found, inside, fenced = [], False, False
    for line in text.splitlines():
        if line.startswith("```"):
            fenced = not fenced
        elif not fenced and re.match(r"#{1,6} ", line):
            inside = line == heading
            if inside and found:
                raise ValueError(f"heading {heading!r} is there twice")
        if inside:
            found.append(line)
    if not found:
        raise ValueError(f"heading {heading!r} is gone")
    return "\n".join(found).rstrip() + "\n"


def changed_sections(config: dict, root: Path, bless: bool = False) -> list[str]:
    problems = []
    for model, entry in config["models"].items():
        for place, old in entry["sections"].items():
            doc, heading = place.split(" ", 1)
            try:
                new = hashlib.sha256(section((root / doc).read_text("utf-8"), heading).encode()).hexdigest()
            except (OSError, ValueError) as error:
                problems.append(f"{model}: {doc}: {error}")
                continue
            if bless:
                entry["sections"][place] = new
            elif new != old:
                problems.append(f"{model} describes {doc}, {heading!r}, which has changed")
    return problems


def with_axiom_list(source: str) -> str:
    head, end, name = source.rpartition("\nend ")
    return head.replace("public import Veil\n", "public import Veil\nimport Lean\n", 1) + "\n" + LIST_AXIOMS + end + name


def with_mistake(source: str, flag: str) -> str:
    """The model with one mistake planted and without its proof."""
    source = re.sub(r"(?m)^assumption \[no_mistake\].*\n", "", source).replace(PROOF, "")
    source, count = re.subn(rf"(?m)^({re.escape(RUN)}.*\b{flag} := )false\b", r"\1true", source)
    if not count or count != source.count(RUN):
        raise ValueError(f"{flag} := false is not in every line that starts with {RUN!r}")
    return source


def with_proof(source: str, proof: str) -> str:
    """Keep the searched model through its safety claims. Only the proof gets the extra assumptions."""
    body, marker, searches = source.partition("\n#gen_spec\n")
    searches, end, module = searches.rpartition("\nend ")
    if (not marker or not end or RUN not in searches or RUN in body or PROOF in source or
            any(line.strip() and not line.startswith((RUN, "--")) for line in searches.splitlines())):
        raise ValueError("a separate proof needs a search model ending with #gen_spec, searches and end")
    if (proof.splitlines().count("#gen_spec") != 1 or not proof.endswith("\n" + PROOF) or
            proof.count(PROOF.strip()) != 1 or RUN in proof):
        raise ValueError("each separate proof needs #gen_spec, a final #check_invariants and no searches")
    return with_axiom_list(body + "\n" + proof + end + module)


def jobs(name: str, source: str, entry: dict) -> list[tuple[str, str, str | None]]:
    """(label, file to run, clause that must fail)"""
    proofs, runs = len(re.findall(rf"(?m)^{PROOF}", source)), len(re.findall(rf"(?m)^{re.escape(RUN)}", source))
    if not proofs + runs or proofs != source.count(PROOF.strip()) or runs != source.count(RUN.split()[0]):
        raise ValueError(f"{name}: write {PROOF.strip()!r} alone on a line, or a line that starts with {RUN!r}, "
                         "and name neither anywhere else")
    mistakes, claims = entry["mistakes"], entry["claims"]
    missing = set(claims) - set(re.findall(r"(?m)^safety \[(\w+)\]", source))
    if missing or not claims:
        raise ValueError(f"{name}: the claims in models.json must be there: {sorted(missing)}")
    flags = set(re.findall(r"(?m)^immutable individual (\w+) : Bool", source))
    if flags != set(mistakes) or not set(mistakes.values()) <= set(claims):
        raise ValueError(f"{name}: models.json must name each mistake in the file {sorted(flags)} and the claim it breaks")
    extra = []
    for stem in entry.get("proofs", []):
        if not stem.isidentifier():
            raise ValueError(f"{name}: invalid proof name {stem!r}")
        proof = (HERE / "proofs" / f"{stem}.lean").read_text("utf-8")
        extra.append((f"{name} proof {stem}", with_proof(source, proof), None))
    return [(name, with_axiom_list(source) if PROOF in source else source, None), *extra,
            *((f"{name} with {flag}", with_mistake(source, flag), clause) for flag, clause in mistakes.items())]


def problem(source: str, clause: str | None, code: int, output: str) -> str | None:
    """Why this is not the result that we expect, or None."""
    if clause is not None:
        # Lake also fails for a typing mistake. The named clause must be what fails.
        # With several searches, one that finds the mistake is enough.
        broken = re.findall(r"Violation: safety_failure \(violates: (.*?)\)", output)
        return None if code and any(clause in found.split(", ") for found in broken) else f"{clause} should fail"
    if code or "error:" in output or "sorry" in output:
        return "failed"
    if len(re.findall(r"No violation \(explored [1-9]", output)) != source.count(RUN):
        return "a search of all cases did not finish"
    if PROOF in source:
        for name in re.findall(r"(?m)^safety \[(\w+)\]", source):
            if not re.search(rf"(?m)^\s+{name} \.\.\. ✅", output):
                return f"{name} was not proved"
        listed = re.search(r"CHECKED ([1-9]\d*) theorems, axioms: \[(.*?)\]", output, re.S)
        if not listed:
            return "no list of axioms"
        if extra := set(filter(None, re.split(r",\s*", listed[2]))) - STANDARD_AXIOMS:
            return f"depends on {sorted(extra)}"
    return None


def solver(config: dict, veil: Path) -> list[str]:
    folder = veil / config["solver"]["folder"]
    files = sorted("./" + file.relative_to(folder).as_posix() for file in folder.rglob("*") if file.is_file())
    listed = "".join(f"{hashlib.sha256((folder / file).read_bytes()).hexdigest()}  {file}\n" for file in files)
    found = hashlib.sha256(listed.encode()).hexdigest()
    return [] if found == config["solver"]["sha256"] else [f"the solver in {folder} is another one: {found}. Do not build Veil with it."]


def run(config: dict, veil: Path) -> list[str]:
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=veil, capture_output=True, text=True, check=True).stdout.strip()
    if head != config["veil"]:
        return [f"{veil} is at {head}, but models.json names {config['veil']}"]
    work = veil / "Examples" / "ContinuonModels"
    work.mkdir(exist_ok=True)
    todo = [job for name, entry in config["models"].items()
            for job in jobs(name, (HERE / name).read_text("utf-8"), entry)]

    def one(number: int) -> tuple[str, str | None, str]:
        label, source, clause = todo[number]
        file = work / f"Job{number}.lean"
        file.write_text(source, encoding="utf-8")
        done = subprocess.run(["lake", "lean", str(file.relative_to(veil))], cwd=veil, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return label, problem(source, clause, done.returncode, done.stdout), done.stdout

    failed = []
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        for label, wrong, output in pool.map(one, range(len(todo))):
            print(f"{'FAILED' if wrong else 'ok'}: {label}", flush=True)
            if wrong:
                print(output[-6000:])
                failed.append(f"{label}: {wrong}")
            else:
                print(*re.findall(r"No violation \(explored .*?\)|CHECKED [^\n]*", output), sep="\n")
    return failed


def main(args: list[str]) -> int:
    config = json.loads(CONFIG.read_text("utf-8"))
    if args in (["sections"], ["sections", "--bless"]):
        problems = changed_sections(config, ROOT, bless=len(args) == 2)
        if problems:
            problems.append("Read the model against the new text and correct it if needed. Then run: "
                            "python3 models/check_models.py sections --bless")
        elif len(args) == 2:
            CONFIG.write_text(json.dumps(config, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    elif len(args) == 2 and args[0] == "run":
        problems = run(config, Path(args[1]).resolve())
    elif len(args) == 2 and args[0] == "solver":
        problems = solver(config, Path(args[1]).resolve())
    else:
        print(__doc__, file=sys.stderr)
        return 2
    for text in problems:
        print(f"::error::{text}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
