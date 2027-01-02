"""Create or inspect a test-coin payment request. Never signs or sends money."""

import argparse
import json
from pathlib import Path
import re
import sys

# Use the existing test-only wallet encoder on public data only.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "crates/wallet/scripts"))
import wallet_reference as wallet

# docs/wallet-format.md §§3 and 6; wave 2 §6.
MIN_ATOMS = 7_930
MAX_ATOMS = 2_100_000_000_000_000
UNIT = 100_000_000


def checked_address(network, text):
    if len(text) != 64 or not text.isascii() or text not in (text.lower(), text.upper()):
        raise ValueError("expected one test address, all upper or all lower case")
    # Decode the 53 data symbols. Re-encoding the low 32 bytes after
    # removing the padding checks prefix, version, padding and checksum.
    value = 0
    for symbol in text.lower()[5:58]:
        digit = wallet.ALPHABET.find(symbol)
        if digit < 0:
            raise ValueError("invalid address symbol")
        value = (value << 5) | digit
    digest = (value >> 1).to_bytes(33, "big")[1:]
    address = wallet.address(network, digest)
    if address != text.lower():
        raise ValueError("invalid address or wrong network")
    return address


def amount_atoms(text):
    if not re.fullmatch(r"(?:0|[1-9][0-9]{0,7})(?:\.[0-9]{1,8})?", text):
        raise ValueError("expected a CTN amount with up to eight decimal places")
    whole, _, fraction = text.partition(".")
    atoms = int(whole) * UNIT + int(fraction.ljust(8, "0"))
    if not MIN_ATOMS <= atoms <= MAX_ATOMS:
        raise ValueError("amount outside 0.00007930 to 21000000 CTN")
    return atoms


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--network", choices=sorted(wallet.NETWORKS), required=True)
    parser.add_argument("--genesis", required=True, help="expected 64-digit hex genesis ID")
    modes = parser.add_subparsers(dest="mode", required=True)
    create = modes.add_parser("create")
    create.add_argument("address")
    create.add_argument("amount", help="CTN, not atoms")
    modes.add_parser("read").add_argument("request", help="quoted continuon: link")
    args = parser.parse_args()
    if not re.fullmatch("[0-9a-fA-F]{64}", args.genesis):
        parser.error("expected 64 hex digits for genesis")
    genesis = args.genesis.lower()
    try:
        if args.mode == "read":
            match = re.fullmatch(
                r"continuon:([a-z0-9]{64})\?amount=([0-9]{1,8}\.[0-9]{8})&genesis=([0-9a-f]{64})",
                args.request,
            )
            if not match:
                raise ValueError("expected a canonical test payment request")
            destination, amount, requested_genesis = match.groups()
            if requested_genesis != genesis:
                raise ValueError("different genesis ID; check the network round")
        else:
            destination, amount = args.address, args.amount
        address = checked_address(args.network, destination)
        atoms = amount_atoms(amount)
    except ValueError as error:
        parser.error(str(error))
    ctn = f"{atoms // UNIT}.{atoms % UNIT:08d}"
    if args.mode == "create":
        print(f"continuon:{address}?amount={ctn}&genesis={genesis}")
    else:
        print(json.dumps(dict(network=args.network, genesis=genesis, address=address,
                              amount_ctn=ctn, atoms=atoms), indent=2))


if __name__ == "__main__":
    main()
