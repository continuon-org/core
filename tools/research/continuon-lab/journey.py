"""One opt-in owner journey through the three local experimental components."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import evidence_market

SCENARIOS = ("happy", "conflict", "short-repair", "stale-agent")
MAPPING = {"left": "owner0", "right": "owner1", "root": "owner2"}


def ensure(value, message):
    if not value:
        raise RuntimeError(message)


def demo(scenario="happy"):
    import continuity
    import continuity_reader
    import delegation

    if scenario not in SCENARIOS:
        raise ValueError("unknown scenario")
    report = {"scenario": scenario, "synthetic": True, "stages": [],
              "market": None, "owner_reward": 0}
    stages = report["stages"]
    with TemporaryDirectory() as work:
        root = Path(work)
        cp, paths, trace = continuity.turnover(root, (2, 7) if scenario == "short-repair" else (3, 6))
        try:
            continuity_reader.restore(root/"rights.db", paths, cp)
        except ValueError as exc:
            ensure(scenario == "short-repair" and len(paths) == 5
                   and str(exc) == "fewer than six distinct pieces", "unexpected recovery failure")
            stages.append({"stage": "recovery", "status": "blocked", "remaining_pieces": len(paths)})
            return report
        ensure(scenario != "short-repair", "short repair unexpectedly worked")
        for role, owner in MAPPING.items():
            receipt = (root/"owners"/owner.removeprefix("owner")).read_bytes()
            ensure(continuity_reader.exercise(root/"rights.db", receipt, owner, "successor"),
                   "original receipt refused")
        stages.append({"stage": "recovery", "status": "successor", "schedule": trace,
                       "mapped_accounts": MAPPING.copy()})

        # Fixture mapping is enacted only after recovery; the sponsor provisions
        # a fresh isolated trial, not an import into a live delegation ledger.
        ledger = delegation.Ledger(root/"delegation.db")
        ledger.create()
        ledger.submit(0, "left-old", "work", "left", 0, 0, "A")
        ledger.submit(1, "left", "replace", "next")
        ledger.submit(2, "left", "exercise", "AB")
        ledger.submit(3, "right", "exercise", "CD")
        ledger.submit(4, "root", "exercise", "BC")
        if scenario == "stale-agent":
            before = ledger.read()
            try:
                ledger.submit(5, "left-old", "work", "left", 0, 1, "D")
            except delegation.Denied as exc:
                ensure(str(exc) == "stale mandate" and ledger.read() == before,
                       "unexpected stale mandate behavior")
                stages.append({"stage": "delegation", "status": "blocked", "reason": str(exc)})
                return report
            raise RuntimeError("accepted stale mandate")
        ledger.submit(5, "next", "work", "left", 1, 1, "D")
        state = ledger.submit(6, "trial", "loss", "B")
        ensure(state["tasks"]["left"]["step"] == 2
               and state["held"]["left"] == ["AB", "A"], "delegation did not complete")
        stages.append({"stage": "delegation", "status": "complete",
                       "task": state["tasks"]["left"], "held": state["held"]})

        ask = lambda i, t: (9 < t) != (i == 1)  # One faulty source in fixed test fixture.
        rows = [[1,0,0,1],[0,1,0,0],[0,0,1,int(scenario == "conflict")]]
        market = root/"market.db"
        evidence_market.open_market(market, rows)
        offer = {"plan": evidence_market.policy(), "ask": ask}
        accepted = evidence_market.submit(market, **offer)
        if scenario == "conflict":
            ensure(not accepted, "conflicting reports accepted as separate")
            # Independent impossibility evidence must qualify; a backend failure
            # qualifies neither payout. No reward to the original planner.
            ensure(evidence_market.submit(market, challenge=evidence_market.witness()),
                   "conflict unclassified or challenger refused")
            stages.append({"stage": "evidence", "status": "planner-blocked",
                           "reward_role": "independent challenger"})
        else:
            ensure(accepted, "eligible planner not paid; verify backend")
            stages.append({"stage": "evidence", "status": "planner-complete",
                           "reward_role": MAPPING["left"]})
        ensure(not evidence_market.submit(market, **offer), "planner replay")
        ensure(not evidence_market.submit(market, challenge=evidence_market.witness()), "challenge replay")
        report["market"] = evidence_market.balance(market)
        if scenario == "happy":
            ensure(report["market"]["decision"] == 9 and report["market"]["status"] == "planner",
                   "incorrect evidence decision")
            report["owner_reward"] = report["market"]["reward"]
        else:
            ensure(report["market"]["status"] == "challenger", "incorrect conflict settlement")
        return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario", nargs="?", default="happy", choices=SCENARIOS)
    args = parser.parse_args(argv)
    print(json.dumps(demo(args.scenario), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
