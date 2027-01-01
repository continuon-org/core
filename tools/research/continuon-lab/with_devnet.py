"""Run all trials against a fresh Continuon local node, then remove its temporary data."""

import argparse
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time

import node_bridge


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path, help="trusted Continuon core checkout")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    core = args.core.resolve()
    if not (core / "crates/devnet/Cargo.toml").is_file():
        parser.error("expected the root of a Continuon core checkout")
    exe = core / "target/release/continuon-devnet"
    if not exe.is_file():
        subprocess.run(["cargo", "build", "--locked", "--offline", "--release",
                        "-p", "devnet"], cwd=core, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        proc = subprocess.Popen([str(exe), "run", str(Path(tmp) / "data"), str(port)],
                                stdout=sys.stderr)
        try:
            deadline = time.monotonic() + 30
            while proc.poll() is None and time.monotonic() < deadline:
                try:
                    snapshot = node_bridge.attach({"ok": True}, port)
                except ValueError:
                    time.sleep(.15)
                    continue
                if snapshot["height"] != 0:
                    raise SystemExit("Expected a fresh genesis-only node")
                break
            else:
                raise SystemExit("Devnet failed to start or RPC does not match NODE.md")
            cmd = [sys.executable, str(Path(__file__).with_name("run.py")),
                   "all", "--node-port", str(port)]
            if args.receipt:
                cmd.extend(["--receipt", str(args.receipt)])
            rc = subprocess.run(cmd).returncode
            return 1 if proc.poll() is not None else rc
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


if __name__ == "__main__":
    sys.exit(main())
