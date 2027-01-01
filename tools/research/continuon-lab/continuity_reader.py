"""Successor-only client. No dependency on the founder or on a receipt registry."""
import hashlib
import json
import sqlite3
from contextlib import closing
from pathlib import Path


def recover(paths, checkpoint):
    """Evaluate the degree <6 interpolation at 0..5, one column per byte."""
    rows = {}
    for path in paths:
        piece = json.loads(Path(path).read_bytes())
        x, data = piece["x"], piece["data"]
        if (piece["snapshot"] != checkpoint["sha256"] or type(x) is not int
                or not 6 <= x <= 17 or x in rows or len(data) != (checkpoint["size"]+5)//6
                or any(type(y) is not int or not 0 <= y < 257 for y in data)):
            raise ValueError("inconsistent archive")
        rows[x] = data
    if len(rows) < 6:
        raise ValueError("fewer than six distinct pieces")
    basis = sorted(rows)[:6]

    def evaluate(at):
        weights = []
        for x in basis:
            w = 1
            for z in basis:
                if x != z:
                    w = w * (at-z) * pow(x-z, -1, 257) % 257
            weights.append(w)
        return [sum(w*y for w, y in zip(weights, col)) % 257
                for col in zip(*(rows[x] for x in basis))]

    if any(evaluate(x) != rows[x] for x in rows if x not in basis):
        raise ValueError("conflicting archive")
    raw = b"".join(bytes(evaluate(i)) for i in range(6))[:checkpoint["size"]]
    if hashlib.sha256(raw).hexdigest() != checkpoint["sha256"]:
        raise ValueError("snapshot mismatch")
    return raw


def restore(db, paths, checkpoint):
    """Only for provisioning a new local authority. Never overwrite a ledger."""
    state = json.loads(recover(paths, checkpoint))
    if state["schema"] != "continuity/1":
        raise ValueError("unknown schema")
    with closing(sqlite3.connect(db)) as conn, conn:
        conn.execute("BEGIN IMMEDIATE")
        conn.execute("""CREATE TABLE rights (
            id TEXT PRIMARY KEY, owner TEXT NOT NULL, version INTEGER NOT NULL,
            destination TEXT CHECK(destination IN ('local','successor','spent')))""")
        conn.executemany("INSERT INTO rights VALUES (?,?,?,?)", state["rights"])


def exercise(db, receipt, owner, destination):
    """One conditional write. The caller supplies a simulated authenticated owner."""
    if destination not in ("local", "successor"):
        raise ValueError("unknown destination")
    r = json.loads(receipt)
    if r["schema"] != "receipt/1" or type(r["version"]) is not int:
        raise ValueError("invalid receipt")
    with closing(sqlite3.connect(Path(db).resolve().as_uri()+"?mode=rw", uri=True)) as c, c:
        return c.execute("""UPDATE rights SET destination=?
            WHERE id=? AND owner=? AND version=? AND destination IS NULL""",
            (destination, r["id"], owner, r["version"])).rowcount == 1
