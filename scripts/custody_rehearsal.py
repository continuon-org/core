#!/usr/bin/env python3
"""Offline, public-data-only rehearsal of RFC-003 draft §4.2.

Run python3 scripts/custody_rehearsal.py. Testnet v0 does NOT admit these
outputs; this does not construct a transaction, signature, or wallet.
"""
import hashlib
import itertools
import json

# Deliberately reverse the device registration order relative to the key
# order. These are filler bytes, not usable signing keys.
DEVICES = {
    "desk": bytes.fromhex("02" + "10" * 32),
    "travel": bytes.fromhex("01" + "30" * 32),
    "backup": bytes.fromhex("01" + "20" * 32),
}
SALT = bytes.fromhex("5a" * 32)


def encode_params(salt, keys):
    keys = sorted(keys)
    data = salt + b"\x03" + b"".join(keys) + bytes.fromhex("01070200000000")
    if len(salt) != 32 or tuple(keys) != decode_params(data):
        raise ValueError("invalid rehearsal inputs")
    return data


def decode_params(data):
    """Accept only the rehearsal's one immediate 2-of-3 branch."""
    if not isinstance(data, bytes) or len(data) != 139:
        raise ValueError("wrong parameter length")
    if data[32] != 3 or data[132:] != bytes.fromhex("01070200000000"):
        raise ValueError("not an immediate 2-of-3 policy")
    keys = tuple(data[i:i + 33] for i in (33, 66, 99))
    if not all(k[0] in (1, 2) for k in keys) or not keys[0] < keys[1] < keys[2]:
        raise ValueError("noncanonical keys")
    return keys


def select_signers(params, devices, available):
    keys = decode_params(params)
    if len(devices) != 3 or set(devices.values()) != set(keys):
        raise ValueError("device mapping differs from public parameters")
    available = tuple(available)
    if len(available) != 2 or len(set(available)) != 2 or any(d not in devices for d in available):
        raise ValueError("exactly two different known devices are needed")
    positions = sorted(keys.index(devices[d]) for d in available)
    return sum(1 << i for i in positions), tuple(keys[i] for i in positions)


def rehearsal():
    params = encode_params(SALT, DEVICES.values())
    pairs = {}
    for pair in itertools.combinations(DEVICES, 2):
        mask, ordered = select_signers(params, DEVICES, pair)
        pairs["+".join(pair)] = {"mask": f"{mask:02x}", "ordered_keys": [k.hex() for k in ordered]}
    single_rejections = []
    for device in DEVICES:
        try:
            select_signers(params, DEVICES, [device])
        except ValueError:
            single_rejections.append(device)
    witness_bytes = 1 + len(params) + 2 + 2 * 7856
    weight = witness_bytes + 568  # RFC §4.5: one input, one Spendable output.
    return {
        "mode": "synthetic draft layout rehearsal; not active on Testnet v0",
        "params": params.hex(),
        "locking_digest": hashlib.sha3_256(b"\x30\x01" + params).hexdigest(),
        "pairs": pairs,
        "single_device_rejections": single_rejections,
        "witness_bytes": witness_bytes,
        "weight": weight,
        "illustrative_fee": {"atoms_per_weight": 2, "atoms": 2 * weight},
    }


if __name__ == "__main__":
    print(json.dumps(rehearsal(), indent=2, sort_keys=True))
