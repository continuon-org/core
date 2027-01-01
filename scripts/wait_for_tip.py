"""Wait for a local Continuon node's tip. See docs/wait-for-tip.md."""

import argparse
import json
import re
import subprocess
import sys
import time


def block_id(value):
    if not isinstance(value, str) or not re.fullmatch(r"[a-fA-F0-9]{64}", value):
        raise ValueError("expected a 64-digit hexadecimal block ID")
    return value.lower()


def observe(client, port, genesis, remaining):
    command = [client, "call", "getchaininfo", "{}", str(port)]
    response = subprocess.run(command, capture_output=True, timeout=remaining, check=True)
    info = json.loads(response.stdout)
    if not isinstance(info, dict) or block_id(info.get("genesis_id")) != genesis:
        raise ValueError("unexpected chain; check the genesis ID and RPC port")
    height = info.get("height")
    if type(height) is not int or not 0 <= height < 2**64:
        raise ValueError("invalid height")
    return {"genesis_id": genesis, "height": height, "tip": block_id(info.get("tip"))}


def wait(args):
    deadline = time.monotonic() + args.timeout
    while True:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError
        sample = observe(args.client, args.port, args.genesis, remaining)
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError
        if args.height is not None:
            if sample["height"] >= args.height:
                return sample
        elif sample["tip"] != args.after:
            return sample
        time.sleep(min(1, remaining))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--client", default="target/release/continuon-devnet")
    parser.add_argument("--port", type=int, default=19332)
    parser.add_argument("--genesis", required=True, type=block_id)
    parser.add_argument("--timeout", type=int, default=60, help="seconds (1 to 86400)")
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--height", type=int, help="minimum tip height")
    target.add_argument("--after", type=block_id, help="return when tip differs from this ID")
    args = parser.parse_args(argv)
    if not 1 <= args.port <= 65535 or not 1 <= args.timeout <= 86400:
        parser.error("expected port 1..65535 and timeout 1..86400")
    if args.height is not None and not 0 <= args.height < 2**64:
        parser.error("height must be an unsigned 64-bit number")
    try:
        print(json.dumps(wait(args)))
    except (TimeoutError, subprocess.TimeoutExpired):
        print("no matching tip observed before timeout", file=sys.stderr)
        return 1
    except subprocess.CalledProcessError as exc:
        print(f"getchaininfo failed (client exit {exc.returncode})", file=sys.stderr)
        return 2
    except (OSError, ValueError, RecursionError) as exc:
        print(f"cannot read local tip: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
