"""Command line of the `continuon` package. It runs the claim checker on the files that came with it."""

from __future__ import annotations

import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
USAGE = "usage: continuon claims [name] [--json] | continuon mcp | continuon --version"


def main() -> int:
    built = json.loads((HERE / "built.json").read_text(encoding="utf-8"))
    source = f"continuon {built['version']}, files of commit {built['commit']}"
    command, *rest = sys.argv[1:] or ["--help"]
    # The checker finds its sources from its own place, so the files keep their repository layout.
    sys.path.insert(0, str(HERE / "repo/tools/claim-check"))
    # The checker's other options are for a copy of the repository.
    if command == "claims" and not any(word.startswith("-") and word != "--json" for word in rest):
        import claim_check
        code = claim_check.main(rest)
        print(f"Source: {source}", file=sys.stderr)
        return code
    if command == "mcp" and not rest:
        import mcp_server
        # An agent sees this text without the repository around it, so it must name the project.
        text = mcp_server.TOOL["description"].replace("this project", "Continuon")
        text = text.replace("files in this repository only", "files that came with this package only")
        mcp_server.TOOL["description"] = f"{text} Source: {source}."
        mcp_server.main()
        return 0
    if {"--help", "-h"} & {command, *rest} or command == "--version" and not rest:
        print(source if command == "--version" else USAGE)
        return 0
    print(USAGE, file=sys.stderr)
    return 2
