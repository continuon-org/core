"""Standalone, read-only monetary subset checker for Continuon Testnet v0."""
import argparse
import json
import re
import sys
from pathlib import Path

CAP = 21_000_000 * 10**8
K = 2_629_800
MAX_HEIGHT = 2**64 - 1
MAX_FIXTURE_BLOCK = 8_500_000

class Invalid(ValueError):
    pass

class Unsupported(ValueError):
    pass

def require(condition, reason):
    if not condition:
        raise Invalid(reason)

def supply(height):
    require(type(height) is int and 0 <= height <= MAX_HEIGHT, "height outside u64")
    # floor(C*h/(h+K)) == C - ceil(C*K/(h+K)).
    # Compute as remaining supply, avoiding the implementation's direct product C*h.
    remaining = -(-CAP * K // (height + K))
    return CAP - remaining

def subsidy(height):
    return supply(height) - (supply(height - 1) if height else 0)

def decimal(text):
    require(isinstance(text, str) and re.fullmatch(r"0|[1-9][0-9]*", text), "not canonical decimal string")
    return int(text)

def check_vectors(doc):
    require(doc["schema"] == "emission_vectors/v1", "unknown vector schema")
    require(decimal(doc["max_supply_cap"]) == CAP, "cap mismatch")
    require(decimal(doc["frontier_period_blocks"]) == K, "period mismatch")
    rows = doc["emission"]
    require(isinstance(rows, list) and len(rows) > 0, "no emission cases")
    seen = set()
    for row in rows:
        h = decimal(row["h"])
        require(h not in seen, "duplicate height")
        seen.add(h)
        require(supply(h) == decimal(row["scheduledSupplyAfter"]), f"height {h}: supply mismatch")
        require(subsidy(h) == decimal(row["subsidyAtHeight"]), f"height {h}: subsidy mismatch")
    return {"status": "MATCHED_EMISSION_ROWS_ONLY", "rows": len(rows)}

def decode_fixture(text):
    # Vector display encoding, NOT the protocol: dots delimit segments;
    # hh*N is N copies of byte hh. Plain block hex also works.
    require(isinstance(text, str), "hex must be text")
    data = bytearray()
    for segment in text.split("."):
        match = re.fullmatch(r"([0-9a-fA-F]{2})\*([1-9][0-9]*)", segment)
        if match:
            n = int(match[2])
            require(len(data) + n <= MAX_FIXTURE_BLOCK, "fixture too large")
            data.extend(bytes.fromhex(match[1]) * n)
        else:
            require(re.fullmatch(r"(?:[0-9a-fA-F]{2})+", segment), "invalid hex")
            require(len(data) + len(segment)//2 <= MAX_FIXTURE_BLOCK, "fixture too large")
            data.extend(bytes.fromhex(segment))
    return bytes(data)

class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        require(0 <= n <= len(self.data) - self.pos, "truncated block")
        result = self.data[self.pos:self.pos + n]
        self.pos += n
        return result

    def number(self, n):
        return int.from_bytes(self.take(n), "little")

    def count(self, bound):
        tag = self.number(1)
        if tag < 253:
            n = tag
        else:
            n = self.number({253: 2, 254: 4, 255: 8}[tag])
            require(n >= {253: 253, 254: 2**16, 255: 2**32}[tag], "noncanonical CompactSize")
        require(n <= bound, "count outside bounds")
        return n

def coinbase_only(data, height):
    r = Reader(data)
    r.take(144)                   # The header's validity is NOT checked.
    count = r.count(4096)
    require(count >= 1, "no coinbase")
    if count != 1:
        raise Unsupported("multiple transactions; remainder not checked; spend accounting outside v0 audit")
    require(r.number(1) == 0, "not a coinbase")
    require(r.number(8) == height, "coinbase height does not match sequence")
    r.take(r.count(100))
    outputs = r.count(1024)
    minted = 0
    for _ in range(outputs):
        require(r.number(1) == 0, "coinbase output not spendable")
        amount = r.number(8)
        require(1000 <= amount <= CAP, "coinbase amount outside bounds")
        r.take(32)
        minted += amount
    require(r.count(1024) == 0, "coinbase witness is not empty")
    require(r.pos == len(data), "trailing bytes")
    require(height != 0 or outputs == 0, "genesis creates outputs")
    require(minted <= subsidy(height), "coinbase claim exceeds subsidy")
    return minted

def check_blocks(doc):
    require(isinstance(doc, list) and doc, "expected nonempty sequence of encoded blocks")
    total = 0
    for height, encoded in enumerate(doc):
        try:
            total += coinbase_only(decode_fixture(encoded), height)
        except Invalid as exc:
            raise Invalid(f"height {height}: {exc}") from exc
        except Unsupported as exc:
            raise Unsupported(f"height {height}: {exc}") from exc
        require(total <= supply(height), "cumulative claims exceed schedule")
    cap = supply(len(doc)-1)
    return {"status": "MATCHED_COINBASE_ACCOUNTING_ONLY", "blocks": len(doc),
            "tip_height": len(doc)-1, "coinbase_claimed_atoms": total,
            "scheduled_atoms": cap, "unclaimed_atoms": cap-total,
            "NOT_CHECKED": ["chain identity, links and header validity", "merkle roots, proof of work and time",
                            "spends, fees, UTXO identity, signatures and weight",
                            "actual network membership, storage integrity and canonical chain selection"]}

def node_fixture_prefix(text):
    """Select the known coinbase-only prefix of the rule_chain fixture."""
    blocks = []
    for line in text.splitlines():
        fields = line.split()
        if fields and fields[0] == "genesis":
            require(len(fields) == 3 and not blocks, "unexpected genesis row")
            blocks.append(fields[-1])
        elif fields[:2] in (["active", "first-block"], ["active", "short-chain"]):
            require(len(fields) == 6 and blocks, "unexpected prefix row")
            blocks.append(fields[-1])
    require(blocks, "no selected fixture blocks")
    result = check_blocks(blocks)
    result["fixture_selection"] = "genesis, active first-block, active short-chain rows only"
    return result

def named_chain(doc, name):
    require(doc["schema"] == "valid_block_vectors/v1", "unknown chain fixture schema")
    cases = [case for case in doc["valid_chains"] if case["name"] == name]
    require(len(cases) == 1, "case name absent or ambiguous")
    # Never use 'valid' to decide a check; it is the external test oracle.
    result = check_blocks(cases[0]["blocks"])
    result["fixture_case"] = name
    return result

def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="mode", required=True)
    for mode in ("emission", "coinbase-sequence", "node-fixture-prefix"):
        sub.add_parser(mode).add_argument("path", type=Path)
    fixture = sub.add_parser("chain-vector")
    fixture.add_argument("path", type=Path)
    fixture.add_argument("case")
    args = p.parse_args()
    try:
        raw = args.path.read_text(encoding="utf-8")
        if args.mode == "node-fixture-prefix":
            result = node_fixture_prefix(raw)
        else:
            doc = json.loads(raw)
            if args.mode == "emission":
                result = check_vectors(doc)
            elif args.mode == "chain-vector":
                result = named_chain(doc, args.case)
            else:
                result = check_blocks(doc)
        print(json.dumps(result, indent=2))
        return 0
    except Unsupported as exc:
        print(json.dumps({"status": "UNSUPPORTED", "reason": str(exc)}))
        return 2
    except (ValueError, TypeError, KeyError, OSError) as exc:
        print(json.dumps({"status": "REJECTED_INPUT", "reason": str(exc)}))
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
