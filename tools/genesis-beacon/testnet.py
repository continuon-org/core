#!/usr/bin/env python3
"""Makes the file that defines a public test network, or a rehearsal of one.

  testnet.py --name testnet-1 --opens 2027-01-20T16:00:00Z --hashrate 3400000000 \\
      --spec-manifest SPEC-MANIFEST.sha256 > testnet-1.json

It chooses the first difficulty with the formula of `rfcs/specs/wave2-tier1-consensus.md` §6.2 and
derives the genesis ID with the encoder of `launch.py`. `continuon-node` derives the same block with
its own code and refuses the file if the IDs differ. `docs/testnet.md` explains the choices.

  testnet.py verify testnet-1.json SPEC-MANIFEST.sha256 <independently obtained genesis ID>

Offline: it opens no network connection and needs only the Python standard library.
"""

from __future__ import annotations

import argparse
from datetime import date, datetime, timezone
import hashlib
import ipaddress
import json
from pathlib import Path
import re
import sys
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

import launch  # noqa: E402

BLOCK_SECS = 120  # wave 2 §3.3.1
NAME = re.compile(r"testnet-[a-z0-9-]{1,24}")
OPERATOR = re.compile(r"[a-z0-9-]{1,32}")
MAX_SAFETY = 1_000_000
# The block rules that the network runs, the same number as in `crates/node-cli/src/testnet.rs`.
RULES = 1


def compress(target: int) -> int:
    """`compress` of wave 2 §3.3: a target as `n_bits`, rounded down."""
    size = (target.bit_length() + 7) // 8
    mantissa = target << 8 * (3 - size) if size <= 3 else target >> 8 * (size - 3)
    if mantissa >= 1 << 23:
        size, mantissa = size + 1, mantissa >> 8
    return size << 24 | mantissa


def first_n_bits(hashrate: int, safety: int) -> int:
    """`GENESIS_NBITS` for this many hashes a second, `safety` times too hard (wave 2 §6.2)."""
    if hashrate < 1 or not 1 <= safety <= MAX_SAFETY:
        raise launch.LaunchError(f"--hashrate must be at least 1, and --safety from 1 to {MAX_SAFETY}")
    target = 2**256 // (hashrate * safety * BLOCK_SECS) - 1
    return compress(min(max(target, 1), launch.MAX_TARGET))


def manifest_digest(path: Path) -> bytes:
    """Check the envelope, not membership. Run scripts/spec_manifest.py verify before release."""
    try:
        raw = path.read_bytes()
    except OSError as exc:
        raise launch.LaunchError(f"cannot read --spec-manifest: {exc.strerror}") from None
    paths: list[bytes] = []
    for line in raw.split(b"\n")[:-1]:
        if not re.fullmatch(rb"[0-9a-f]{64}  [^\x00-\x1f\x7f]+", line):
            raise launch.LaunchError("invalid --spec-manifest line")
        paths.append(line[66:])
    required = {b"CONSTITUTION.md", b"rfcs/specs/wave2-tier1-consensus.md", b"lean/consensus-registry.yaml"}
    if not raw.endswith(b"\n") or paths != sorted(set(paths)) or not required.issubset(paths):
        raise launch.LaunchError("invalid --spec-manifest order, line ending or missing fixed files")
    return hashlib.sha256(raw).digest()


def first_text(name: str, digest: bytes | None = None) -> bytes:
    """The `miner_tag` of the genesis block."""
    if not NAME.fullmatch(name):
        raise launch.LaunchError(
            f"{name!r} is no name: it must be testnet- and then up to 24 of a-z, 0-9 and -"
        )
    if digest is None and name.removeprefix("testnet-").isdigit():
        raise launch.LaunchError("a numbered test network needs --spec-manifest")
    if digest is not None and len(digest) != 32:
        raise launch.LaunchError("wrong --spec-manifest digest length")
    return f"Continuon {name}: test coins without value".encode("ascii") + (digest or b"")


def seed(text: str) -> dict[str, Any]:
    """Reads <address:port>=<operator>=<network number>."""
    try:
        at, operator, asn = text.split("=")
        host, port = at.rsplit(":", 1)
        is_v6 = host.startswith("[") and host.endswith("]")
        ip = ipaddress.IPv6Address(host[1:-1]) if is_v6 else ipaddress.IPv4Address(host)
        if not OPERATOR.fullmatch(operator) or not re.fullmatch("[0-9]{1,5}", port) or not 0 < int(port) < 65536:
            raise ValueError
        if not re.fullmatch("[0-9]{1,10}", asn) or not 0 < int(asn) < 2**32:
            raise ValueError
    except ValueError:
        raise launch.LaunchError(
            f"{text!r} is no seed: it must be <address:port>=<operator>=<network number>, "
            "and the operator up to 32 of a-z, 0-9 and -"
        ) from None
    host = f"[{ip}]" if is_v6 else str(ip)
    return {"address": f"{host}:{int(port)}", "operator": operator, "asn": int(asn)}


def make(
    name: str, opens: int, hashrate: int, safety: int, seeds: list[dict[str, Any]], seeds_as_of: str | None,
    digest: bytes | None = None,
) -> dict[str, Any]:
    """The network file."""
    if not 0 <= opens <= launch.MAX_CONSENSUS_TIMESTAMP:
        raise launch.LaunchError(f"the opening time {opens} is not from 0 to 2^40")
    if bool(seeds) != (seeds_as_of is not None):
        raise launch.LaunchError("--seed and --seeds-as-of belong together")
    addresses = [entry["address"] for entry in seeds]
    if len(set(addresses)) != len(addresses):
        raise launch.LaunchError("a seed is there twice")
    n_bits = first_n_bits(hashrate, safety)
    launch._check_genesis_n_bits(n_bits)
    block = launch.build_genesis_block(opens, n_bits, first_text(name, digest))
    return {
        "rules": RULES,
        "name": name,
        "genesis_time": opens,
        "hashrate": hashrate,
        "safety": safety,
        "genesis_n_bits": n_bits,
        "genesis_id": launch.expected_genesis_id(block),
        **({} if digest is None else {"spec_manifest_sha256": digest.hex()}),
        "seeds_as_of": seeds_as_of,
        "seeds": seeds,
    }


def _time(text: str) -> int:
    try:
        at = datetime.strptime(text, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
    except ValueError:
        raise launch.LaunchError(f"--opens {text!r} is no time such as 2027-01-20T16:00:00Z") from None
    return int(at.timestamp())


def _date(text: str) -> str:
    try:
        if date.fromisoformat(text).isoformat() == text:
            return text
    except ValueError:
        pass
    raise launch.LaunchError(f"--seeds-as-of {text!r} is no date such as 2027-01-13")


def _unique(items: list[tuple[str, Any]]) -> dict[str, Any]:
    if len(dict(items)) != len(items):
        raise launch.LaunchError("repeated field in network file")
    return dict(items)


def verify(network: Path, manifest: Path, pinned_id: str) -> None:
    """Check only the commitment; the node checks the rest of the network file."""
    digest = manifest_digest(manifest)
    try:
        data = json.loads(network.read_bytes().decode("utf-8"), object_pairs_hook=_unique)
        name, opens, bits = data["name"], data["genesis_time"], data["genesis_n_bits"]
    except (OSError, ValueError, TypeError, KeyError, RecursionError):
        raise launch.LaunchError("cannot read network file") from None
    if data.get("spec_manifest_sha256") != digest.hex():
        raise launch.LaunchError("manifest does not match network file")
    if not (isinstance(name, str) and type(opens) is int and 0 <= opens <= launch.MAX_CONSENSUS_TIMESTAMP
            and type(bits) is int and 0 <= bits < 2**32):
        raise launch.LaunchError("invalid genesis inputs")
    launch._check_genesis_n_bits(bits)
    block = launch.build_genesis_block(opens, bits, first_text(name, digest))
    if launch.expected_genesis_id(block) != pinned_id or data.get("genesis_id") != pinned_id:
        raise launch.LaunchError("genesis does not match pinned ID")


def main(argv: list[str] | None = None) -> int:
    parser = launch._CleanArgumentParser(prog="testnet.py", description=(__doc__ or "").splitlines()[0])
    args_in = sys.argv[1:] if argv is None else argv
    if args_in[:1] == ["verify"]:
        try:
            if len(args_in) != 4:
                raise launch.LaunchError("usage: testnet.py verify NETWORK MANIFEST PINNED_GENESIS_ID")
            verify(Path(args_in[1]), Path(args_in[2]), args_in[3])
        except launch.LaunchError as exc:
            print(f"Error: {exc}", file=sys.stderr)
            return 1
        print("Manifest digest matches the pinned genesis ID.")
        return 0
    parser.add_argument("--name", required=True, help="testnet-1, or testnet-rehearsal-1")
    parser.add_argument("--opens", required=True, help="time of the genesis block, UTC")
    parser.add_argument("--hashrate", required=True, help="hashes a second that will surely mine")
    parser.add_argument("--safety", default="10", help="how many times too hard to start (default 10)")
    parser.add_argument("--spec-manifest", type=Path, help="verified SPEC-MANIFEST.sha256 for this round")
    parser.add_argument("--seed", action="append", default=[], help="<address:port>=<operator>=<ASN>")
    parser.add_argument("--seeds-as-of", help="the date of the seed list")
    try:
        args = parser.parse_args(argv)
        hashrate = launch._parse_cli_nonneg_int(args.hashrate, "--hashrate", launch.MAX_UINT64)
        safety = launch._parse_cli_nonneg_int(args.safety, "--safety", MAX_SAFETY)
        network = make(
            args.name,
            _time(args.opens),
            hashrate,
            safety,
            [seed(text) for text in args.seed],
            None if args.seeds_as_of is None else _date(args.seeds_as_of),
            None if args.spec_manifest is None else manifest_digest(args.spec_manifest),
        )
    except launch.LaunchError as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(network, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
