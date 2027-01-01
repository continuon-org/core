"""Opt-in, local Continuon archive turnover drill. No network or money."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import continuity_reader as successor


def pack(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def found(root):
    (root/"owners").mkdir()
    rights = []
    for i in range(7):
        rights.append([f"right{i}", f"owner{i}", 1, "spent" if i == 6 else None])
        (root/"owners"/str(i)).write_bytes(pack({
            "schema": "receipt/1", "id": f"right{i}", "version": 1}))
    raw = pack({"schema": "continuity/1", "rights": rights})
    checkpoint = {"sha256": sha256(raw).hexdigest(), "size": len(raw)}
    for i, name in enumerate("ABCD"):
        (root/name).mkdir()
        for x in range(6+i*3, 9+i*3):
            write_piece(root/name, raw, x, checkpoint)
    return checkpoint


def write_piece(host, raw, x, checkpoint):
    # Forward differences of the six successive source values modulo 257.
    from math import comb
    width = (len(raw)+5)//6
    padded = raw.ljust(width*6, b'\0')
    data = []
    for i in range(width):
        delta = list(padded[i::width])
        y = 0
        for order in range(6):
            y += comb(x, order)*delta[0]
            delta = [b-a for a, b in zip(delta, delta[1:])]
        data.append(y % 257)
    (host/f"{x}.json").write_bytes(pack({
        "snapshot": checkpoint["sha256"], "x": x, "data": data}))


def pieces(hosts):
    return sorted(path for host in hosts for path in host.glob("*.json"))


def turnover(root, budgets=(3, 6)):
    checkpoint = found(root)
    hosts = [root/name for name in "ABCD"]
    trace = []
    for replacements, budget in zip(("EF", "G", "HI", "J"), budgets*2, strict=True):
        for name in replacements:
            lost = min(hosts, key=lambda h: (-len(pieces([h])), h.name))
            shutil.rmtree(lost)
            hosts.remove(lost)
            new = root/name
            new.mkdir()
            hosts.append(new)
        surviving = pieces(hosts)
        step = {"surviving": len(surviving), "budget": budget}
        trace.append(step)
        if len(surviving) < 6:
            return checkpoint, surviving, trace
        raw = successor.recover(surviving, checkpoint)
        available = sorted(set(range(6, 18)) - {int(p.stem) for p in surviving})
        for x in available[:budget]:
            target = min(hosts, key=lambda host: (len(pieces([host])), host.name))
            write_piece(target, raw, x, checkpoint)
        del raw
        step["after"] = {h.name: len(pieces([h])) for h in hosts}
    return checkpoint, pieces(hosts), trace


def demo():
    with TemporaryDirectory() as work:
        root = Path(work)
        negative = root/"negative"
        negative.mkdir()
        cp, paths, failure = turnover(negative, (2, 7))
        if len(paths) != 5:
            raise RuntimeError("unexpected timing control")
        try:
            successor.recover(paths, cp)
        except ValueError as e:
            if str(e) != "fewer than six distinct pieces":
                raise
        else:
            raise RuntimeError("underfull archive restored")

        cp, paths, trace = turnover(root)
        if len(paths) != 12 or any((root/n).exists() for n in "ABCD"):
            raise RuntimeError("incomplete turnover")
        receipts = [(root/"owners"/str(i)).read_bytes() for i in range(7)]
        profiles = 0
        for choices in product(("local", "successor"), repeat=6):
            # Independent alternate histories, not concurrent authorities.
            db = root/f"history{profiles}.db"
            successor.restore(db, paths, cp)
            if successor.exercise(db, receipts[6], "owner6", "local"):
                raise RuntimeError("spent receipt accepted")
            for i, choice in enumerate(choices):
                other = "successor" if choice == "local" else "local"
                if not successor.exercise(db, receipts[i], f"owner{i}", choice):
                    raise RuntimeError("original receipt refused")
                if successor.exercise(db, receipts[i], f"owner{i}", other):
                    raise RuntimeError("receipt used twice")
            profiles += 1
        return {"profiles": profiles, "founder_hosts_remaining": 0,
                "repairs_3_6": trace, "failed_2_7": failure,
                "spent_refusals": profiles, "repeat_refusals": profiles*6}


if __name__ == "__main__":
    print(json.dumps(demo(), indent=2))
