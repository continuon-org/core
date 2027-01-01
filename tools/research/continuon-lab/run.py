"""Run opt-in Continuon experiments with synthetic inputs only."""
import argparse
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
MODULES = {"delegation": "delegation", "continuity": "continuity",
           "evidence": "evidence_market"}
MODES = {"all": tuple(MODULES), "offline": ("delegation", "continuity"),
         **{key: (key,) for key in MODULES}}


def run_trial(name):
    """Keep each optional trial lazy and its imports statically inspectable."""
    if not (HERE / (MODULES[name] + ".py")).is_file():
        raise RuntimeError(f"{name} trial files missing; install the companion experiment")
    if name == "delegation":
        from delegation import demo
    elif name == "continuity":
        from continuity import demo
    elif name == "evidence":
        from evidence_market import demo
    else:
        raise ValueError(f"unsupported trial: {name}")
    return demo()


def collect(mode, node_port=None):
    report = {"schema": "continuon-lab/1", "synthetic": True, "mode": mode,
              "results": {}, "ok": True}
    for name in MODES[mode]:
        try:
            data = run_trial(name)
            if not isinstance(data, dict) or not data:
                raise ValueError("expected a nonempty result")
            json.dumps(data, allow_nan=False)
            result = {"ok": True, "data": data}
        except Exception as exc:
            report["ok"] = False
            result = {"ok": False, "error": f"{type(exc).__name__}: {exc}"}
            if name == "evidence":
                result["hint"] = ("Check requirements.txt in this interpreter and "
                                  "local loopback permissions. No plaintext fallback.")
        report["results"][name] = result
    if node_port is not None:
        if not report["ok"]:
            report["node_error"] = "Skipped because a trial failed"
        else:
            try:
                import node_bridge
                report["node"] = node_bridge.attach(report, node_port)
            except Exception as exc:
                report["ok"] = False
                report["node_error"] = f"{type(exc).__name__}: {exc}"
    return report


def display(report):
    print("Continuon lab | synthetic trials only | no funds moved")
    for name, result in report["results"].items():
        if not result["ok"]:
            print(f"FAIL  {name}: {result['error']}")
            if "hint" in result:
                print("      " + result["hint"])
            continue
        d = result["data"]
        if name == "delegation":
            summary = (f"revision {d['revision']}; refused {', '.join(d['rejected'])}; "
                       f"{d['completed']['step']} steps completed across mandates")
        elif name == "continuity":
            summary = (f"{d['profiles']} histories, {d['founder_hosts_remaining']} founder hosts; "
                       f"{d['repeat_refusals']} repeat choices refused")
        else:
            summary = (f"loopback MPC; separate: planner found {d['separate']['decision']} "
                       f"in {d['separate']['questions']} questions; shared: "
                       f"{d['shared']['status']} rewarded {d['shared']['reward']} trial units")
        print(f"PASS  {name}: {summary}")
    if report["mode"] == "offline":
        print("SKIP  evidence: not requested in offline mode")
    if "node" in report:
        print("READ  node context:", json.dumps(report["node"], sort_keys=True))
    if "node_error" in report:
        print("FAIL  node context:", report["node_error"])


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", default="all", choices=[*MODES, "test"],
                        help="default: all. offline omits evidence; test runs the full suite")
    parser.add_argument("--json", action="store_true", help="print the complete receipt")
    parser.add_argument("--receipt", type=Path, help="save JSON to a new file (no overwrite)")
    parser.add_argument("--node-port", type=int, help="read local node context on this port")
    args = parser.parse_args(argv)
    if args.mode == "test":
        if args.json or args.receipt or args.node_port is not None:
            parser.error("test takes no receipt or node options")
        suite = unittest.defaultTestLoader.discover(str(HERE))
        return int(not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful())
    if args.node_port is not None and (args.mode == "offline" or not 1 <= args.node_port <= 65535):
        parser.error("--node-port requires port 1..65535 and a mode other than offline")
    report = collect(args.mode, args.node_port)
    raw = json.dumps(report, indent=2, allow_nan=False, sort_keys=True) + "\n"
    if args.json:
        sys.stdout.write(raw)
    else:
        display(report)
    if args.receipt:
        try:
            with args.receipt.open("x", encoding="utf-8") as out:
                out.write(raw)
        except OSError as exc:
            print(f"Receipt not saved: {exc}", file=sys.stderr)
            return 1
    return int(not report["ok"])


if __name__ == "__main__":
    sys.exit(main())
