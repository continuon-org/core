"""Synthetic local-only entry point for a single independent MPC participant."""
import argparse
from pathlib import Path
import os
import socket
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--party", type=int, choices=range(3), required=True)
    parser.add_argument("--base-port", type=int, required=True,
                        help="three consecutive loopback port numbers")
    args = parser.parse_args()
    if not 1024 <= args.base_port <= 65533:
        parser.error("base port must be between 1024 and 65533")
    fd = -1
    if args.party:
        listener = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        listener.bind(("127.0.0.1", args.base_port + args.party))
        fd = listener.fileno()
        os.set_inheritable(fd, True)
    argv = [sys.executable, "-I", str(Path(__file__).with_name("party.py")),
            "--no-log", "-I", str(args.party)]
    for i in range(3):
        argv += ["-P", f"127.0.0.1:{args.base_port + i}"]
    # Replace this process. Worker consumes the caller's own stdin directly.
    os.execv(sys.executable, argv + [str(fd)])


if __name__ == "__main__":
    main()
