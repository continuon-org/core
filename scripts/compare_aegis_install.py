#!/usr/bin/env python3
"""Offline comparison only. Requires a trusted main safety report and device copy.

    python3 scripts/compare_aegis_install.py report.json OWN-unsigned.apk INSTALLED.apk

Does not authenticate the report, the device, or the signer. See aegis/android/README.md.
"""
import hashlib
import json
import sys
from pathlib import Path

from verify_aegis_apk import Mismatch, compare


def check(report: dict, own: bytes, installed: bytes) -> None:
    review = report.get("security_review") if isinstance(report, dict) else None
    if not isinstance(review, dict) or review.get("covers") is not True:
        raise Mismatch("no covering review")
    if report.get("ref") != "refs/heads/main" or report.get("ready") is not True or report.get("passed") is not True:
        raise Mismatch("not a passing main test candidate")
    if report.get("unsigned_sha256") != hashlib.sha256(own).hexdigest():
        raise Mismatch("another unsigned build")
    if report.get("apk_sha256") != hashlib.sha256(installed).hexdigest():
        raise Mismatch("another installed APK")
    compare(installed, own)


def main(args: list[str]) -> int:
    if len(args) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    report, own, installed = map(Path, args)
    try:
        check(json.loads(report.read_bytes()), own.read_bytes(), installed.read_bytes())
    except (Mismatch, OSError, ValueError, RecursionError):
        print("NOT CONFIRMED: check the report, unsigned build and installed APK.", file=sys.stderr)
        return 1
    print("MATCH: supplied files match the test report. This does not verify signer identity or authorize real funds.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
