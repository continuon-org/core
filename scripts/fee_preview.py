#!/usr/bin/env python3
"""Compare local Testnet v0 fee estimates without opening a wallet or sending money.

Run python3 scripts/fee_preview.py --cap-atoms 12000 against your own running
node. Each row is a separate getfeerate sample for one ordinary payment
(one confirmed input, recipient and change, no replacement). See docs/mempool.md
and docs/node-rpc.md. This neither predicts future demand nor enforces a cap on
a subsequent send. Check the actual wallet quote before signing.
"""
import argparse
import http.client
import json

# docs/mempool.md: 16 base + 7930 input + 2 * 512 spendable outputs.
PAYMENT_WEIGHT = 8970
# crates/wallet-online/src/lib.rs: rates above this require an explicit fee.
AUTO_LIMIT = 100_000


def quotes(targets, replies, cap):
    """A batch can return in any order; never print a partial comparison."""
    if not isinstance(replies, list):
        raise ValueError("expected a batch response")
    rates = {}
    for reply in replies:
        if not isinstance(reply, dict) or reply.get("jsonrpc") != "2.0":
            raise ValueError("invalid RPC envelope")
        target = reply.get("id")
        if type(target) is not int or target not in targets or target in rates:
            raise ValueError("unexpected or repeated response ID")
        result = reply.get("result")
        if "error" in reply or not isinstance(result, dict):
            raise ValueError(f"getfeerate failed for {target} blocks")
        rate = result.get("rate")
        if type(rate) is not int or not 1000 <= rate < 2**64:
            raise ValueError("invalid rate for Testnet v0")
        rates[target] = rate
    if len(rates) != len(targets):
        raise ValueError("missing estimate")
    rows = []
    for target in targets:
        rate = rates[target]
        fee = (rate * PAYMENT_WEIGHT + 999) // 1000
        row = dict(blocks=target, atoms_per_1000_weight=rate,
                   estimated_fee_atoms=fee, above_wallet_auto_limit=rate > AUTO_LIMIT)
        if cap is not None:
            row["estimate_within_cap"] = fee <= cap
        rows.append(row)
    return rows


def preview(port, targets, cap):
    requests = [dict(jsonrpc="2.0", method="getfeerate", id=n, params={"blocks": n})
                for n in targets]
    node = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
    try:
        node.request("POST", "/", json.dumps(requests), {"Content-Type": "application/json"})
        response = node.getresponse()
        if response.status != 200:
            raise ValueError(f"node returned HTTP {response.status}")
        data = response.read(65537)
        if len(data) > 65536:
            raise ValueError("oversized response")
        return quotes(targets, json.loads(data), cap)
    finally:
        node.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=19332, help="local node on 127.0.0.1")
    parser.add_argument("--blocks", nargs="+", type=int, default=[1, 3, 6])
    parser.add_argument("--cap-atoms", type=int, help="compare only; does not constrain a send")
    args = parser.parse_args()
    if not 1 <= args.port <= 65535:
        parser.error("invalid port")
    if args.cap_atoms is not None and args.cap_atoms < 0:
        parser.error("cap cannot be negative")
    if (len(args.blocks) > 16 or len(set(args.blocks)) != len(args.blocks)
            or not all(1 <= n < 2**32 for n in args.blocks)):
        parser.error("pass up to 16 distinct block targets between 1 and 4294967295")
    try:
        rows = preview(args.port, args.blocks, args.cap_atoms)
    except (OSError, http.client.HTTPException, ValueError, RecursionError) as exc:
        parser.error(f"cannot compare fees: {exc}")
    print(json.dumps({
        "scope": "Local Testnet v0 estimates only: one confirmed input, two outputs, no replacement. "
                 "No confirmation guarantee. Check actual fee before signing; cap not enforced.",
        "weight": PAYMENT_WEIGHT, "cap_atoms": args.cap_atoms, "estimates": rows,
    }, indent=2))


if __name__ == "__main__":
    main()
