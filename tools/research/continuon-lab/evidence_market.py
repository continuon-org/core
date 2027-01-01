"""Synthetic evidence bounties. The operator supplies the gate and observations, never the bidder."""
from copy import deepcopy
import json
from pathlib import Path
import sqlite3
from contextlib import closing
from tempfile import TemporaryDirectory

FUND, PLAN, CHALLENGE = 12, 10, 4
CASES = [(x, f) for x in range(16) for f in range(-1, 3)]


def require(ok):
    if not ok:
        raise ValueError("invalid evidence")


def level(x):
    return type(x) is int and 0 <= x < 16


def policy():
    return json.loads(Path(__file__).with_name("strategy.json").read_text())


def verify(tree):
    """Enumerate all persistent fault identities, branching again on each faulty reply."""
    def walk(node, worlds, depth):
        require(type(node) is dict and all(type(k) is str for k in node))
        if node.keys() == {"pay"}:
            require(level(node["pay"]) and worlds and all(x == node["pay"] for x, _ in worlds))
            return len(worlds), depth
        if node.keys() == {"stop"}:
            require(not worlds and node["stop"] == "contradiction")
            return 0, depth
        require(depth < 8 and worlds and node.keys() == {"source", "threshold", "yes", "no"})
        i, t = node["source"], node["threshold"]
        require(type(i) is int and 0 <= i <= 2 and level(t) and t > 0)
        counts = []
        for answer in ("yes", "no"):
            remaining = [(x, f) for x, f in worlds if f == i or (x < t) == (answer == "yes")]
            counts.append(walk(node[answer], remaining, depth + 1))
        return sum(n for n, _ in counts), max(d for _, d in counts)
    n, d = walk(tree, CASES, 0)
    return {"cases": len(CASES), "terminal_runs": n, "worst_questions": d}


def measure(tree, ask):
    """ask is a local operator callback returning an actual bool, not a bidder claim."""
    tree = deepcopy(tree)
    verify(tree)
    for depth in range(9):
        if "pay" in tree:
            return tree["pay"], depth
        require("stop" not in tree)
        answer = ask(tree["source"], tree["threshold"])
        require(type(answer) is bool)
        tree = tree["yes" if answer else "no"]
    raise ValueError("question budget")


def witness():
    # Index i is the hypothetical singleton. No actual pair is named by the gate.
    return [[3, 11, [3 if i == j else 11 for j in range(3)]] for i in range(3)]


def verify_impossible(cert):
    """Prove indistinguishability regardless of which pair shares an upstream."""
    require(type(cert) is list and len(cert) == 3)
    for singleton, row in enumerate(cert):
        require(type(row) is list and len(row) == 3)
        x, y, reports = row
        require(level(x) and level(y) and x != y)
        require(type(reports) is list and len(reports) == 3 and all(map(level, reports)))
        for source, report in enumerate(reports):
            # At x, pair can fail; at y, singleton can fail.
            honest_value = x if source == singleton else y
            for t in range(1, 16):
                require((report < t) == (honest_value < t))
    return True


def open_market(path, rows):
    """One sponsor-owned database per problem. Freeze the private classification once."""
    import private_gate
    try:
        bit = private_gate.evaluate(rows)
    except Exception:
        bit = None  # Never interpret a gate failure as a shared dependency.
    with closing(sqlite3.connect(path)) as conn, conn:
        conn.execute("BEGIN IMMEDIATE")
        conn.execute("""CREATE TABLE escrow (
            id INTEGER PRIMARY KEY CHECK(id=1), independent INTEGER,
            status TEXT NOT NULL, held INTEGER NOT NULL, reward INTEGER NOT NULL,
            refund INTEGER NOT NULL, decision INTEGER, questions INTEGER,
            CHECK(held+reward+refund=12 AND min(held,reward,refund)>=0))""")
        conn.execute("INSERT INTO escrow VALUES(1,?,'held',?,0,0,NULL,NULL)",
                     (bit if type(bit) is bool else None, FUND))
    return bit if type(bit) is bool else None


def balance(path):
    with closing(sqlite3.connect(path)) as conn:
        conn.row_factory = sqlite3.Row
        return dict(conn.execute("SELECT status, held, reward, refund, decision, questions FROM escrow").fetchone())


def submit(path, *, plan=None, challenge=None, ask=None):
    """Atomic local settlement. True only for the call that changed the ledger."""
    with closing(sqlite3.connect(path)) as conn, conn:
        conn.execute("BEGIN IMMEDIATE")
        gate, status = conn.execute("SELECT independent,status FROM escrow WHERE id=1").fetchone()
        if gate is None or status != "held":
            return False
        try:
            if gate == 1 and challenge is None:
                decision, questions = measure(plan, ask)
                role, reward = "planner", PLAN
            elif gate == 0 and plan is None:
                verify_impossible(challenge)
                decision, questions = None, 0
                role, reward = "challenger", CHALLENGE
            else:
                return False
        except Exception:
            return False
        cursor = conn.execute("""UPDATE escrow SET status=?,held=0,reward=?,refund=?,decision=?,questions=?
            WHERE id=1 AND status='held'""", (role, reward, FUND - reward, decision, questions))
        return cursor.rowcount == 1


def demo():
    separate = [[1,0,0,0], [0,1,0,0], [0,0,1,0]]
    shared = [[1,0,0,0], [1,1,0,0], [0,0,1,0]]
    result = {"policy": verify(policy())}
    with TemporaryDirectory() as directory:
        for name, rows in (("separate", separate), ("shared", shared)):
            path = Path(directory) / name
            if open_market(path, rows) is None:
                raise RuntimeError("loopback MPC unavailable; balance held")
            # Source 1 always inverts the honest answer.
            offer = (dict(plan=policy(), ask=lambda i,t: (9 < t) != (i == 1))
                     if name == "separate" else dict(challenge=witness()))
            require(not submit(path, challenge=[]))
            require(submit(path, **offer))
            require(not submit(path, **offer))
            result[name] = balance(path)
    return result


if __name__ == "__main__":
    print(json.dumps(demo(), indent=2))
