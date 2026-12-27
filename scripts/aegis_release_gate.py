#!/usr/bin/env python3
"""Judge the scanners of the Aegis release gate and write its report.

    aegis_release_gate.py osv OSV.json DATABASES_DIR CRATES.txt SHIPPED.txt SBOM.json OUT.json
    aegis_release_gate.py mobsf MOBSF.json APK OUT.json
    aegis_release_gate.py codeql SARIF_DIR OUT.json
    aegis_release_gate.py sources LIBRARY.d
    aegis_release_gate.py report RESULTS_DIR JOBS.json APK UNSIGNED_SHA256 COMMIT GIT_REF OUT_DIR

The first three turn one scanner's output into a result: every finding that
counts must be named, with a reason, in aegis/android/accepted-findings.json,
or the check fails. An entry with an `until` date stops counting on that day.
A scanner that stopped part-way finds nothing and looks clean, so each must
also show that it looked: both flaw databases, MobSF's own log without an
error and a decompiled file for each of the app's classes, and CodeQL's list of
the files it read. `osv` also refuses a bill of materials (aegis_sbom.py) that
lists other parts of the app than the scanner was asked about.

`report` writes report.md and report.json for one APK. It passes only if every
check in CHECKS has a result, each passed, and each that looked at an APK
looked at this one. Only a run on main can say "Ready to install": anywhere
else the checks themselves may have been changed. What only a public release
needs is listed as done or not, and never changes that answer. Standard library
only.
"""
from __future__ import annotations

import datetime
import functools
import hashlib
import json
import os
import posixpath
import re
import sys
import tomllib
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.append(str(ROOT / "scripts"))  # python3 -I leaves it out; last, so that no file there replaces one of Python's
import aegis_apk_surface  # noqa: E402
import aegis_sbom  # noqa: E402

ACCEPTED = ROOT / "aegis" / "android" / "accepted-findings.json"
REVIEW = ROOT / "aegis" / "android" / "security-review.json"
EVIDENCE = ROOT / "aegis" / "android" / "release-evidence.json"

# Every check the report needs: (what it shows, whether it examines the APK).
CHECKS = {
    "build": ("Two builds on two systems give the same unsigned APK, and this APK is that build plus a signature", True),
    "surface": ("Permissions, entry points, Android features and native functions are exactly the reviewed list", True),
    "network": ("In a recorded run the app contacted only the Electrum server its owner set", True),
    "osv": ("No unexplained known flaw in a library inside the app (OSV-Scanner)", False),
    "mobsf": ("No unexplained serious finding from MobSF", True),
    "codeql": ("No unexplained finding from CodeQL in the app's Rust and Kotlin code", False),
}


class Bad(Exception):
    pass


def result(name: str, findings: dict[str, str], accepted: dict, today: datetime.date, **more) -> dict:
    """Sort findings (id -> description) into accepted and open."""
    ok, open_, notes = {}, {}, []
    for key, what in sorted(findings.items()):
        entry = accepted.get(key)
        if entry is None:
            open_[key] = what
        elif "until" in entry and today >= datetime.date.fromisoformat(entry["until"]):
            open_[key] = f"{what} (was accepted until {entry['until']}: {entry['reason']})"
        else:
            ok[key] = f"{what}. Accepted: {entry['reason']}"
    for key in sorted(set(accepted) - set(findings)):
        notes.append(f"No longer found, so its entry can go: {key}")
    return {"check": name, "passed": not open_, "open": open_, "accepted": ok, "notes": notes, **more}


def accepted(tool: str, path: Path | None = None) -> dict:
    table = json.loads((path or ACCEPTED).read_text())[tool]
    for key, entry in table.items():
        if not entry.get("reason") or set(entry) - {"reason", "until"}:
            raise Bad(f"{tool} entry {key}: needs a reason, and may have an until date, nothing else")
        if tool == "osv" and "until" not in entry:
            raise Bad(f"osv entry {key}: needs an until date, so that someone looks again")
    return table


# Both databases list thousands of flaws. Fewer than this is a broken download.
FEWEST_FLAWS = 500


def databases(folder: Path) -> None:
    """OSV-Scanner goes on without a database that it could not load, and exits as if it had found flaws elsewhere."""
    for name in ("crates.io", "Maven"):
        path = folder / "osv-scalibr" / name / "all.zip"
        if not zipfile.is_zipfile(path) or not zipfile.ZipFile(path).namelist():
            raise Bad(f"OSV-Scanner had no {name} database")
        if (count := sum(n.endswith(".json") for n in zipfile.ZipFile(path).namelist())) < FEWEST_FLAWS:
            raise Bad(f"OSV-Scanner's {name} database has only {count} entries")


def osv(scan: dict, crates: set[str], shipped: set[str]) -> tuple[dict[str, str], dict[str, str], list[str], int]:
    """(findings in the app, findings in its build tools, notes, packages scanned).
    Packages are name@version for crates and group:name:version for Maven."""
    findings: dict[str, str] = {}
    tools: dict[str, str] = {}
    other: dict[str, int] = {}
    seen: set[str] = set()
    for source in scan["results"]:
        for p in source["packages"]:
            eco, name, version = (p["package"][k] for k in ("ecosystem", "name", "version"))
            key = f"{name}@{version}" if eco == "crates.io" else f"{name}:{version}"
            seen.add(key)
            for v in p.get("vulnerabilities", []):
                bad = v["id"].startswith("MAL-") or any(a.startswith("MAL-") for a in v.get("aliases") or [])
                if key in crates or key in shipped or bad:
                    findings[f"{v['id']} {key}"] = f"{key}: {v.get('summary') or v['id']}"
                elif eco == "Maven":  # Aegis alone uses this file; Cargo.lock is the whole repository's
                    tools[f"{v['id']} {key}"] = v.get("summary") or v["id"]
                else:
                    other[key] = other.get(key, 0) + 1
    # A scan that never saw a shipped library proves nothing about it.
    if lost := (crates | shipped) - seen:
        raise Bad(f"OSV-Scanner did not report on: {', '.join(sorted(lost))}")
    notes = [f"Not in the app: {len(tools)} known flaws in build tools: {', '.join(sorted({k.split(' ')[1] for k in tools}))}"] if tools else []
    notes += [f"Not in Aegis: {sum(other.values())} known flaws in other parts of the repository: {', '.join(sorted(other))}"] if other else []
    return findings, tools, notes, len(seen)


def mobsf(scan: dict, sha256: str, libraries: set[str], classes: set[str]) -> dict[str, str]:
    """Serious findings. `libraries` are the native libraries in the APK and `classes` the
    app's own classes, each of which MobSF must have read."""
    if scan.get("sha256") != sha256:
        raise Bad("the MobSF report is not about this APK")
    out: dict[str, str] = {}
    places: dict[str, list[str]] = {}

    def add(key: str, what: str) -> None:
        places.setdefault(key, []).append(what)

    # Any other word counts, so that a new one is not overlooked.
    harmless = {"info", "secure", "good", "suppressed"}
    for f in scan["manifest_analysis"]["manifest_findings"]:
        if f["severity"] not in harmless:
            add(f"manifest {f['rule']}", re.sub(r"<[^>]+>", " ", f["title"]))
    for sev, text, title in scan["certificate_analysis"]["certificate_findings"]:
        if sev not in harmless:
            add(f"certificate {title}", text)
    for f in scan["network_security"]["network_findings"]:
        if f["severity"] not in harmless:
            add(f"network {f['description']}", str(f["scope"]))
    # The number is in the name, so an acceptance of one covers no second one.
    out |= {key + (f" x{len(what)}" if len(what) > 1 else ""): "; ".join(what) for key, what in places.items()}
    # A step that timed out says so only here; what it found until then looks like a whole scan.
    logs = scan.get("logs")
    if not logs or (bad := [x["status"] for x in logs if x["exception"]]):
        raise Bad(f"MobSF did not finish: {', '.join(bad) if logs else 'it kept no log'}")
    # All stay empty when the decompiler reads nothing. The app opens its one connection in Kotlin.
    tcp = scan.get("android_api", {}).get("api_tcp", {}).get("files", {})
    if not scan["code_analysis"].get("summary") or not any(f.lstrip("/").startswith("org/continuon/aegis/") for f in tcp):
        raise Bad(f"MobSF did not read the app's code: it found connections only in {sorted(tcp)}")
    # A decompiler that crashed leaves no entry in the log, only fewer files (mobsf.sh lists them).
    # `classes` comes from the APK's own bytecode, not from MobSF, so a class that was never reached is missed here.
    if not classes or (missed := sorted(classes - set(scan["java_files"]))):
        raise Bad(f"MobSF did not decompile {', '.join(missed) if classes else 'the app: it has no classes'}")
    for rule, f in scan["code_analysis"]["findings"].items():
        if f["metadata"]["severity"] not in harmless:
            if not f["files"]:
                out[f"code {rule} (no file)"] = f["metadata"]["description"]
            for file, at in f["files"].items():
                out[f"code {rule} {file} x{len(at.split(','))}"] = f"{f['metadata']['description']} (line {at})"
    if not libraries or libraries != {lib["name"] for lib in scan["binary_analysis"]}:
        raise Bad("MobSF did not read the native libraries")
    for lib in scan["binary_analysis"]:
        for name, f in lib.items():
            if isinstance(f, dict) and f["severity"] not in harmless:
                out[f"binary {name} {lib['name']}"] = f["description"]
    for t in scan["trackers"]["trackers"]:
        out[f"tracker {t['name']}"] = "a known tracking library"
    for d in scan["domains"]:
        out[f"domain {d}"] = "an internet address in the app"
    for u in scan["firebase_urls"]:
        out[f"firebase {u}"] = "a cloud database"
    # "GitHub token: ghp_..." is of a known kind, and a text resource is listed as "name" : "value". An entry without a
    # name only looks random: MobSF finds those in the names that the compiler glues together, others after each change.
    for x in scan["secrets"]:
        if ": " in x:
            out[f"secret {x}"] = "looks like a password or key in the app"
    for x in scan.get("browsable_activities") or {}:
        out[f"browsable {x}"] = "a web page can open this screen"
    if scan["exported_count"] != {k: 0 for k in ("exported_activities", "exported_services", "exported_receivers", "exported_providers")}:
        out["exported"] = f"entry points besides the main screen: {scan['exported_count']}"
    return out


# CodeQL reads the whole repository; only the app's own code counts here.
def own_crates(top: str = "crates/aegis-jni") -> set[str]:
    """The folders of the repository's own crates that go into the native library."""
    root = tomllib.loads((ROOT / "Cargo.toml").read_text())
    if "patch" in root or "replace" in root:
        raise Bad("Cargo.toml replaces a crate, so code from elsewhere may be in the app, which this does not read")
    out, todo = set(), [ROOT / top]
    while todo:
        folder = todo.pop().resolve()
        if not folder.is_relative_to(ROOT) or not (folder / "Cargo.toml").is_file():
            raise Bad(f"{folder} is not a crate in this repository")
        if (name := folder.relative_to(ROOT).as_posix()) in out:
            continue
        out.add(name)
        manifest = tomllib.loads((folder / "Cargo.toml").read_text())
        if "project" in manifest:
            raise Bad(f"{name} calls its [package] table [project], which cargo reads and this does not")
        # Anywhere else, in_app could take the code for a test or for another crate's.
        library, script = manifest.get("lib", {}).get("path", "src/lib.rs"), manifest.get("package", {}).get("build", "build.rs")
        if not re.fullmatch(r"src/(?!.*\.\.).+\.rs", library) or script not in ("build.rs", True, False):
            raise Bad(f"{name} keeps its code outside src/ and build.rs, where this may not see it")
        lib = manifest.get("lib", {})
        macro = any(lib.get(k) for k in ("proc-macro", "proc_macro")) or "proc-macro" in (*lib.get("crate-type", ()), *lib.get("crate_type", ()))
        if macro or script and (folder / "build.rs").exists():
            raise Bad(f"{name} runs code while the app is compiled, which can bring in files that cargo does not list")
        for part in (manifest, *manifest.get("target", {}).values()):
            if "build_dependencies" in part:
                raise Bad(f"{name} writes build-dependencies with an underscore, which cargo reads and this does not")
            for entry in (*part.get("dependencies", {}).values(), *part.get("build-dependencies", {}).values()):
                if isinstance(entry, dict) and entry.get("workspace"):
                    raise Bad(f"{name} takes a dependency from the workspace table, which this does not read")
                if isinstance(entry, dict) and "path" in entry:
                    todo.append(folder / entry["path"])
    return out


@functools.cache
def app_code() -> re.Pattern:
    crates = "|".join(map(re.escape, sorted(own_crates())))
    # Debug and test code is not in the release.
    return re.compile(rf"aegis/android/app/src/(?!debug/|test/|androidTest/)[^/]+/.*|({crates})/(?!tests/|benches/|examples/).*")


def in_app(uri: str) -> bool:
    return bool(app_code().fullmatch(uri))


def app_sources() -> set[str]:
    files = [p for top in ("aegis/android/app/src", *own_crates()) for p in (ROOT / top).rglob("*")]
    if links := [p.relative_to(ROOT).as_posix() for p in files if p.is_symlink()]:
        raise Bad(f"{links[0]} is a link, and what is behind it would not be counted as the app's")
    out = {p.relative_to(ROOT).as_posix() for p in files if p.suffix in (".kt", ".java", ".rs")}
    out = {u for u in out if in_app(u)}
    for u in sorted(out):
        # Cargo does not list the files that assembly reads (`.include`, `.incbin`), nor a library behind `#[link(name = "..")]`.
        if u.endswith(".rs") and (found := re.search(r"\b((global_|naked_)?asm\b|link\s*[(/])", (ROOT / u).read_text())):
            raise Bad(f"{u} can take code from files that cargo does not list: it has {found[0]!r}")
    return out


def compiled_elsewhere(listed: str) -> list[str]:
    """Files that cargo read for the library (its .d file) but that are not among the app's sources, which
    CodeQL must have read. `#[path]` and `include!` have too many spellings to look for in the text."""
    names = listed.split(": ", 1)[1].replace("\\ ", "\0").split()
    files = [Path(os.path.normpath(n.replace("\0", " "))) for n in names]
    if not files:
        raise Bad("cargo names no source file")
    ours = {ROOT / u for u in app_sources() if u.endswith(".rs")}  # this also refuses links and assembly
    return sorted(str(f) for f in files if f not in ours)


def source_line(uri: str, line: int) -> str:
    """The text of the line, and which one it is if the file has the same line more than once."""
    try:
        lines = [" ".join(x.split()) for x in (ROOT / uri).read_text().splitlines()]
    except OSError:
        lines = []
    if not 1 <= line <= len(lines):
        raise Bad(f"CodeQL names line {line} of {uri}, which is not there")
    code = lines[line - 1]
    same = lines.count(code)
    return code + (f" ({lines[:line].count(code)} of {same})" if same > 1 else "")


def codeql(files: dict[str, dict], sources: set[str]) -> tuple[dict[str, str], list[str]]:
    """Findings in the app. `sources` are the app's files, each of which CodeQL must say it read."""
    read: set[str] = set()
    partly: set[str] = set()
    places: dict[str, list[str]] = {}
    other = 0
    tools = set()
    for name, sarif in files.items():
        for run in sarif["runs"]:
            tools.add(name)
            for n in (n for i in run.get("invocations", []) for n in i.get("toolExecutionNotifications", [])):
                kind = n.get("descriptor", {}).get("id", "").split("/")[-1]
                at = {posixpath.normpath(loc["physicalLocation"]["artifactLocation"]["uri"]) for loc in n.get("locations", []) if "physicalLocation" in loc}
                if kind == "successfully-extracted-files":
                    read |= at
                elif kind in ("extraction-errors", "extraction-warnings"):
                    partly |= at
                    if not at and kind == "extraction-errors":
                        raise Bad(f"CodeQL could not read a file and does not say which: {n.get('message', {}).get('text', '')}")
            for r in run["results"]:
                uri = posixpath.normpath(r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"])
                line = r["locations"][0]["physicalLocation"].get("region", {}).get("startLine", 0)
                if in_app(uri):
                    message = r["message"]["text"].splitlines()[0]
                    places.setdefault((f"{r['ruleId']} {uri}", source_line(uri, line) if line else "(no line)"), []).append(f"{message} (line {line})")
                else:
                    other += 1
    for want in ("java", "rust"):
        if not any(want in t for t in tools):
            raise Bad(f"no CodeQL result for {want}")
    if missed := sorted(sources - read | sources & partly):
        raise Bad(f"CodeQL did not fully read {len(missed)} of the app's {len(sources)} files: {', '.join(missed[:10])}")
    # The name holds the line of code and how often it was found, so an acceptance covers no other place in the file.
    findings = {f"{key} x{len(at)}: {code}": "; ".join(at) for (key, code), at in places.items()}
    return findings, [f"{other} result(s) outside the app's code, not counted here."] if other else []


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def review(unsigned: str, record: dict | None) -> dict:
    """Whether the recorded security review covers this very build."""
    if not record:
        return {"covers": False, "text": "No security review is recorded for this app yet."}
    where = f"{record['date']}, {record['reviewer']}, {record['url']}"
    if record["unsigned_sha256"] != unsigned:
        return {"covers": False, "text": f"The last security review ({where}) was of another build, {record['unsigned_sha256']}."}
    if type(record["open_serious"]) is not int or record["open_serious"] < 0:
        raise Bad("open_serious in security-review.json must be a number")
    if record["open_serious"]:
        return {"covers": False, "text": f"The security review of this build ({where}) has {record['open_serious']} open serious finding(s)."}
    return {"covers": True, "text": f"The security review of this build ({where}) has no open serious finding."}


def evidence(unsigned: str, table: dict) -> dict:
    """What people outside this run did with the release made from this build (release-evidence.json)."""
    for r in table["releases"]:
        if set(r) != {"unsigned_sha256", "apk_sha256", "device_tests", "rebuilds", "virustotal"} or not all(
                re.fullmatch(r"[0-9a-f]{64}", r[k]) for k in ("unsigned_sha256", "apk_sha256")):
            raise Bad("a release in release-evidence.json needs two hashes, device_tests, rebuilds and virustotal, nothing else")
        for key, fields in (("device_tests", {"date", "by", "phone", "android", "url"}), ("rebuilds", {"date", "by", "url"})):
            if any(set(x) != fields or not all(x.values()) for x in r[key]):
                raise Bad(f"each entry of {key} in release-evidence.json needs {', '.join(sorted(fields))}")
        # The address of a VirusTotal report holds the hash of the file it is about.
        if r["virustotal"] not in (None, f"https://www.virustotal.com/gui/file/{r['apk_sha256']}"):
            raise Bad("the VirusTotal link in release-evidence.json is not about that release's APK")
    found = [r for r in table["releases"] if r["unsigned_sha256"] == unsigned]
    if len(found) > 1:
        raise Bad("release-evidence.json has this build twice")
    return found[0] if found else {"unsigned_sha256": unsigned, "apk_sha256": None, "device_tests": [], "rebuilds": [], "virustotal": None}


def public_release(found: dict, tools: dict | None) -> tuple[dict, list[str]]:
    """What a public release needs beyond the checks, and the report's lines about it."""
    undecided = None if tools is None else sorted(tools["open"])
    count = lambda n, one: f"{n} {one}{'' if n == 1 else 's'}"
    people = lambda key: "; ".join(f"{x['date']}, {x['by']}{', ' + x['phone'] + ' with Android ' + x['android'] if 'phone' in x else ''}, {x['url']}" for x in found[key])
    rows = [
        ("A written decision about each known flaw in a build tool", undecided == [],
         "the scan has no result" if undecided is None else f"{count(len(undecided), 'flaw')} without one" if undecided else count(len(tools["accepted"]), "decision")),
        ("The signed APK tested on a real phone, which runs the arm64 library", bool(found["device_tests"]), people("device_tests") or "no test recorded"),
        ("The same build made by someone outside the project", bool(found["rebuilds"]), people("rebuilds") or "no rebuild recorded"),
        ("VirusTotal's report on the signed APK, once it is public", bool(found["virustotal"]), found["virustotal"] or "no report recorded"),
    ]
    data = {k: found[k] for k in ("apk_sha256", "device_tests", "rebuilds", "virustotal")}
    data |= {"undecided_build_tool_flaws": undecided, "missing": [what for what, done, _ in rows if not done]}
    return data, [f"| {what} | {'Done' if done else '**Not yet**'}: {text} |" for what, done, text in rows]


def of_this_attempt(results: dict[str, dict], jobs: dict[str, dict], today: datetime.date) -> dict[str, dict]:
    """A repeated run still has the files of its earlier attempts, so a pass counts only if its job
    succeeded this time. `jobs` is GitHub's `needs`, where a job that was not repeated keeps its success, for up to
    30 days. New flaws are published in that time, so the flaw scan also needs a recent date."""
    out = {}
    for name, r in results.items():
        state = jobs.get({"build": "candidate", "surface": "candidate"}.get(name, name), {}).get("result")
        stale = r.get("passed") is True and state != "success"
        why = f"its job ended with {state!r}, so this pass is from an earlier attempt"
        if name == "osv" and r.get("passed") is True and not stale:
            days = (today - datetime.date.fromisoformat(r["scanned"])).days
            stale, why = days > 1, f"the scan is {days} days old, and new flaws may be known; run the whole workflow again"
        out[name] = r | {"passed": False, "open": {"job": why}} if stale else r
    return out


def report(results: dict[str, dict], apk: str, unsigned: str, commit: str, ref: str, now: str, record: dict | None,
           recorded: dict | None = None) -> tuple[dict, str]:
    rows, problems = [], []
    for name, (what, about_apk) in CHECKS.items():
        r = results.get(name)
        why = ""
        if r is None:
            why = "no result"
        elif r.get("check") != name:
            why = f"the result is for {r.get('check')!r}"
        elif about_apk and r.get("apk_sha256") != apk:
            why = f"it examined another APK, {r.get('apk_sha256')}"
        elif r.get("passed") is not True or r.get("open"):
            why = "; ".join(f"{k}: {v}" for k, v in r.get("open", {}).items()) or "it did not pass"
        if name == "build" and not why and r.get("unsigned_sha256") != unsigned:
            why = "it was about another unsigned build"
        rows.append((name, what, why))
        if why:
            problems.append(f"{name}: {why}")
    covered = review(unsigned, record)
    data = {"apk_sha256": apk, "unsigned_sha256": unsigned, "commit": commit, "ref": ref, "made": now, "passed": not problems,
            "problems": problems, "security_review": covered, "certificate_sha256": (results.get("build") or {}).get("certificate_sha256"),
            "checks": {n: results.get(n) for n in CHECKS}}
    data["public_release"], public = public_release(evidence(unsigned, recorded or {"releases": []}), (results.get("osv") or {}).get("build_tools"))
    # Only a review of this very build can lift the limit.
    real = covered["covers"] and record.get("cleared_for_real_funds") is True
    data["funds"] = "real funds" if real else "test networks only"
    merged = ref == "refs/heads/main"
    data["ready"] = not problems and covered["covers"] and merged
    md = [
        "# Aegis safety report", "",
        "**Ready to install for testing.**" if data["ready"] else
        "**The automatic checks pass. Do not install yet: this build has no finished security review.**" if not problems and not covered["covers"] else
        "**The automatic checks pass. Do not install this copy: it comes from code that is not merged.**" if not problems else
        "**Do not install this build. At least one check failed.**", "",
        *([] if merged else [f"This run was of `{ref}`, not of `main`. That code may also have changed the checks, the lists and "
                             "the review record that this report rests on.", ""]),
        "This report is about one file only. Check that your copy has this SHA-256 before you install it:", "",
        "```", apk, "```", "",
        f"- Source commit: `{commit}`",
        f"- Unsigned build: `{unsigned}`",
        f"- Signing certificate (SHA-256): `{data['certificate_sha256']}`",
        f"- Made for: **{data['funds']}**",
        f"- Made: {now}", "",
        "| Check | Result |", "| --- | --- |",
    ]
    cell = lambda s: s.replace("|", "\\|").replace("\n", " ")
    md += [f"| {cell(what)} | {'Pass' if not why else '**FAIL**: ' + cell(why)} |" for _, what, why in rows]
    md += [f"| Security review against OWASP MASVS | {'Pass' if covered['covers'] else '**Not done**'}. {cell(covered['text'])} |", ""]
    md += ["## Before a public release", "", "These don't change the answer above.", "", "| Needed | State |", "| --- | --- |", *public, ""]
    for title, key in (("Accepted findings", "accepted"),):
        lines = [f"- `{k}` ({n}): {v}" for n in CHECKS for k, v in (results.get(n) or {}).get(key, {}).items()]
        md += [f"## {title}", "", *(lines or ["None."]), ""]
    notes = [f"- {n}: {x}" for n in CHECKS for x in (results.get(n) or {}).get("notes", [])]
    md += ["## Notes", "", *(notes or ["None."]), "",
           "## What this does not show", "",
           "No scanner can certify that an app is safe. The network run covers the screens it opened and the time it ran, "
           "and it runs the app's native library for x86_64, not the arm64 one that phones use. "
           "The compilers are the same in both builds, so a match does not show that they are honest. "
           + ("" if real else "The app works on test networks only: do not use it for real funds."), ""]
    return data, "\n".join(md)


def main(argv: list[str]) -> int:
    today = datetime.datetime.now(datetime.timezone.utc)
    lines = lambda p: {x.strip() for x in Path(p).read_text().splitlines() if x.strip()}
    try:
        match argv:
            case ["osv", scan, dbs, crates, shipped, sbom, out]:
                databases(Path(dbs))
                if aegis_sbom.in_app(json.loads(Path(sbom).read_text())) != (lines(crates), lines(shipped)):
                    raise Bad("the bill of materials lists other parts of the app than this scan was asked about")
                found, tools, notes, count = osv(json.loads(Path(scan).read_text()), lines(crates), lines(shipped))
                decided = result("osv", tools, accepted("build_tools"), today.date())
                r = result("osv", found, accepted("osv"), today.date(), packages=count, scanned=today.date().isoformat(),
                           build_tools={k: decided[k] for k in ("open", "accepted")})
                r["notes"] += notes + decided["notes"]
            case ["mobsf", scan, apk, out]:
                sha = sha256(Path(apk))
                files = zipfile.ZipFile(apk)
                native = {n for n in files.namelist() if n.endswith(".so")}
                classes = aegis_apk_surface.app_classes(files)
                data = json.loads(Path(scan).read_text())
                r = result("mobsf", mobsf(data, sha, native, classes), accepted("mobsf"), today.date(), apk_sha256=sha)
                if guesses := [x[:70] for x in data["secrets"] if ": " not in x]:
                    r["notes"].append(f"MobSF found {len(guesses)} texts that only look random, which don't count as passwords or keys: {', '.join(guesses)}")
            case ["codeql", folder, out]:
                files = {str(p.relative_to(folder)): json.loads(p.read_text()) for p in Path(folder).rglob("*.sarif")}
                found, notes = codeql(files, app_sources())
                r = result("codeql", found, accepted("codeql"), today.date())
                r["notes"] += notes
            case ["sources", listed]:
                if other := compiled_elsewhere(Path(listed).read_text()):
                    raise Bad(f"the native library has code from {', '.join(other)}, which is not counted as the app's")
                return 0
            case ["report", folder, jobs, apk, unsigned, commit, ref, out]:
                if not re.fullmatch(r"[0-9a-f]{64}", unsigned) or not re.fullmatch(r"[0-9a-f]{40}", commit):
                    raise Bad("bad unsigned digest or commit")
                results = {p.stem: json.loads(p.read_text()) for p in Path(folder).glob("*.json")}
                results = of_this_attempt(results, json.loads(Path(jobs).read_text()), today.date())
                record = json.loads(REVIEW.read_text()) if REVIEW.exists() else None
                data, md = report(results, sha256(Path(apk)), unsigned, commit, ref, today.strftime("%Y-%m-%d %H:%M UTC"), record,
                                  json.loads(EVIDENCE.read_text()))
                Path(out).mkdir(parents=True, exist_ok=True)
                (Path(out) / "report.json").write_text(json.dumps(data, indent=2) + "\n")
                (Path(out) / "report.md").write_text(md)
                print(md)
                return 0 if data["passed"] else 1
            case _:
                print(__doc__, file=sys.stderr)
                return 2
    except Bad as e:
        print(f"REFUSED: {e}")
        return 1
    Path(out).parent.mkdir(parents=True, exist_ok=True)
    Path(out).write_text(json.dumps(r, indent=2) + "\n")
    for k, v in r["accepted"].items():
        print(f"accepted  {k}: {v}")
    for k, v in r["open"].items():
        print(f"OPEN      {k}: {v}")
    for k, v in r.get("build_tools", {}).get("open", {}).items():
        print(f"undecided {k}: {v}")
    print("\n".join(r["notes"]))
    print("passed" if r["passed"] else "FAILED")
    return 0 if r["passed"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
