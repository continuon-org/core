"""Optional read-only Continuon regtest context. This does not publish a receipt."""

import hashlib
from http.client import HTTPConnection, HTTPException
import json
import re

GENESIS = '1ce1c3569331b2e18dc02c15bc65163edba6048f3d095e7894cf938d50560ad3'
MAX_BODY = 262144


def _unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON field")
    return obj


def _rpc(port, method, params):
    if type(port) is not int or not 1 <= port <= 65535:
        raise ValueError("invalid local RPC port")
    msg = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
    conn = HTTPConnection("127.0.0.1", port, timeout=3)
    try:
        conn.request("POST", "/", json.dumps(msg), {"Content-Type": "application/json"})
        with conn.getresponse() as response:
            size = response.length
            if response.status != 200 or size is None or not 0 < size <= MAX_BODY:
                raise ValueError("invalid local RPC HTTP response")
            data = json.loads(response.read().decode("utf8"), object_pairs_hook=_unique)
    except (OSError, HTTPException, RecursionError) as exc:
        raise ValueError(f"local RPC unavailable on port {port}") from exc
    finally:
        conn.close()
    if (not isinstance(data, dict) or set(data) != {"jsonrpc", "id", "result"}
            or data["jsonrpc"] != "2.0" or type(data["id"]) is not int or data["id"] != 1
            or not isinstance(data["result"], dict)):
        raise ValueError(f"invalid or missing {method} result")
    return data["result"]


def _digest(report, context):
    # Normalize JSON object keys before sorting; match run.py receipt round-trips.
    pair = json.loads(json.dumps([report, context], allow_nan=False), object_pairs_hook=_unique)
    payload = json.dumps(pair, sort_keys=True, separators=(',', ':')).encode('ascii')
    return hashlib.sha256(b"continuon-lab/regtest/v1\0" + payload).hexdigest()


def _check(context):
    if context.get("network") != "regtest" or context.get("genesis_id") != GENESIS:
        raise ValueError("expected Continuon local regtest genesis")
    tip, height = context.get("tip"), context.get("height")
    if (not isinstance(tip, str) or not re.fullmatch("[0-9a-f]{64}", tip)
            or type(height) is not int or not 0 <= height < 2**64
            or (height == 0) != (tip == GENESIS)):
        raise ValueError("inconsistent local node tip")


def attach(report, port):
    if "node" in report or report.get("ok") is not True:
        raise ValueError("expected a successful report without node metadata")
    spec = _rpc(port, "getchainspec", {})
    if spec.get("network") != "regtest" or spec.get("genesis_id") != GENESIS:
        raise ValueError("expected Continuon local regtest genesis")
    info = _rpc(port, "getchaininfo", {})
    context = {"network": spec["network"], "genesis_id": info.get("genesis_id"),
               "height": info.get("height"), "tip": info.get("tip")}
    _check(context)
    active = _rpc(port, "getworkabove", {"block_id": context["tip"]})
    if type(active.get("blocks")) is not int or active["blocks"] != 1:
        raise ValueError("local node tip changed; retry the run")
    return {**context, "binding_sha256": _digest(report, context)}


def verify(receipt):
    """Check internal consistency offline, not the origin of the observation."""
    if not isinstance(receipt, dict) or receipt.get("ok") is not True:
        return False
    report = receipt.copy()
    node = report.pop("node", None)
    if not isinstance(node, dict) or set(node) != {
            "network", "genesis_id", "height", "tip", "binding_sha256"}:
        return False
    context = node.copy()
    expected = context.pop("binding_sha256")
    try:
        _check(context)
        return _digest(report, context) == expected
    except (TypeError, ValueError):
        return False
