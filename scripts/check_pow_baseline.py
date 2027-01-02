"""Replay selected public Core fixtures from the repository root (stdlib only).

Independent arithmetic from wave2-tier1-consensus.md §§1–4. Not a node,
a full transaction codec, a signature verifier, or a timing benchmark.
"""
import json
import struct
from itertools import accumulate
from pathlib import Path

CAP = 1 << 252
TIME_MAX = 1 << 40


def equal(got, expected):
    if got != expected:
        raise ValueError(f"{got!r} != expected {expected!r}")


def shift(x, n):
    return x << n if n >= 0 else x >> -n


def expand(bits):
    return shift(bits & 0x7fffff, 8 * ((bits >> 24) - 3))


def compress(target):
    size = (target.bit_length() + 7) // 8
    mantissa = shift(target, 8 * (3 - size))
    if mantissa >= 1 << 23:
        size += 1
        mantissa >>= 8
    return size << 24 | mantissa


def canonical(bits):
    target = expand(bits)
    return 1 <= target <= CAP and compress(target) == bits


def asert(anchor, height, seconds):
    q, r = divmod(seconds - 120 * height, 172800)
    f = r * 65536 // 172800
    cubic = f * (195766423245049 + f * (971821376 + f * 5127))
    poly = 65536 + ((cubic + (1 << 47)) >> 48)
    scaled = anchor * poly // 65536
    # For positive anchors, shifting by 252 or more already reaches the cap.
    return min(CAP, max(1, shift(scaled, min(q, 252))))


def median(history):
    tail = history[-11:]
    return tail[len(tail) // 2] if tail else 0


def progress(history, timestamp):
    return bool(history) and history[-1] <= timestamp <= TIME_MAX and timestamp > median(history)


def work(target):
    return (1 << 256) // (target + 1)


def totals(bits):
    # The genesis entry contributes zero.
    return list(accumulate([0] + [work(expand(b)) for b in bits[1:]]))


def meets(digest, bits):
    return canonical(bits) and int(digest, 16) <= expand(bits)


def compact(n):
    if n < 253:
        return bytes([n])
    width = 2 if n < 65536 else 4 if n < 1 << 32 else 8
    return bytes([{2: 253, 4: 254, 8: 255}[width]]) + n.to_bytes(width, 'little')


def size(n):
    return len(compact(n))


def block_stats(row):
    count = sum(t['count'] for t in row['txs'])
    wire = 144 + size(count)
    inputs = outputs = surcharge = 0
    a, b = row['extra_sig_weight']
    for tx in row['txs']:
        copies, coins = tx['count'], tx['spendable']
        outputs += copies * coins
        wire += copies * 41 * coins
        if tx['kind'] == 'coinbase':
            tag = tx['miner_tag']
            wire += copies * (9 + size(tag) + tag + size(coins) + 1)
        else:
            equal(tx['kind'], 'spend')
            x, y = tx['sha2_inputs'], tx['shake_inputs']
            n = x + y
            inputs += copies * n
            surcharge += copies * (x * a + y * b)
            burns, payload = tx['burns'], tx['burn_payload']
            wire += copies * (13 + 2 * size(n) + n * (40 + 7890)
                              + size(coins + burns) + burns * (9 + size(payload) + payload))
    weight = wire + surcharge + 471 * outputs
    return count, wire, weight, inputs, outputs, weight <= 2097152


def raw(s):
    result = bytearray()
    for part in s.split('.'):
        chunk, _, count = part.partition('*')
        result.extend(bytes.fromhex(chunk) * int(count or 1))
    return bytes(result)


def encode(header):
    fields = ('nonce', 'prev_hash', 'tx_merkle_root', 'witness_commitment_root')
    prefix = b''.join(raw(header[k]) for k in fields)
    return prefix + struct.pack('<QII', int(header['timestamp']), int(header['n_bits']), 1)


def accepts(data):
    if len(data) != 144:
        return False
    timestamp, bits, version = struct.unpack_from('<QII', data, 128)
    return version == 1 and timestamp <= TIME_MAX and canonical(bits)


def main():
    def load(group):
        return json.loads(Path(f'vectors/{group}_vectors.json').read_text(encoding='utf-8'))

    a, c, w, codec = map(load, ('asert', 'chain', 'weight', 'codec'))
    for r in a['asert']:
        equal(asert(int(r['anchor'], 16), r['height_delta'], r['time_delta']), int(r['expected'], 16))
    for r in a['nbits']:
        equal(canonical(r['n_bits']), r['canonical'])
        equal(expand(r['n_bits']), int(r['expand'], 16))
    for r in a['compress']:
        equal(compress(int(r['target'], 16)), r['n_bits'])
        equal(expand(r['n_bits']), int(r['expand'], 16))
    for r in a['timestamps']:
        equal(median(r['ancestors']), r['mtp11'])
        equal(progress(r['ancestors'], r['candidate']), r['valid'])
    for r in a['histories']:
        h = r['history']
        equal(bool(h) and h[0] <= TIME_MAX and all(progress(h[:i], h[i]) for i in range(1, len(h))), r['valid'])
    for r in a['header_nbits']:
        t = asert(expand(r['genesis_n_bits']), r['height'] - 1, r['parent_timestamp'] - r['genesis_timestamp'])
        equal(compress(t) == r['n_bits'], r['valid'])

    for r in c['block_work']:
        equal(work(int(r['target'], 16)), int(r['work'], 16))
    for r in c['pow']:
        equal(meets(r['digest'], r['n_bits']), r['valid'])
    for r in c['pow_chains']:
        bits, digests = r['n_bits'], r['digests']
        equal(len(bits), len(digests))
        equal(bool(bits) and all(meets(digests[i], bits[i]) for i in range(1, len(bits))), r['valid'])
    for r in c['chains']:
        equal(totals(r['n_bits']), [int(x, 16) for x in r['chain_work']])
    for r in c['forks']:
        scores = [totals(bits)[-1] for bits in r['candidates']]
        equal([s == max(scores) for s in scores], r['allowed'])

    for r in w['compact_size']:
        equal(size(r['n']), r['bytes'])
    for r in w['block_weights']:
        equal(block_stats(r), tuple(r[k] for k in ('tx_count', 'wire_bytes', 'weight', 'inputs', 'new_utxos', 'valid')))
    for r in codec['compact_size']:
        equal(compact(int(r['value'])), raw(r['bytes']))
    headers = {}
    for r in codec['valid']:
        if r['kind'] == 'header':
            data = encode(r['value'])
            equal(data, raw(r['bytes']))
            equal(accepts(data), True)
            headers[r['name']] = data
    boundaries = 0
    for r in codec['boundary']:
        if r['kind'] not in ('header', 'compact_size'):
            continue
        data = raw(r['bytes'])
        if r['kind'] == 'header':
            ok = accepts(data)
        else:
            body = data[1:] if data and data[0] >= 253 else data
            ok = data == compact(int.from_bytes(body, 'little'))
        equal(ok, r['accept'])
        boundaries += 1
    positions = set()
    for r in codec['byte_sweep']:
        if r['kind'] != 'header':
            continue
        data = headers[r['name']]
        for i in range(int(r['first']), int(r['last']) + 1):
            positions.add(i)
            mask = sum(1 << j for j in range(256) if accepts(data[:i] + bytes([j]) + data[i+1:]))
            equal(mask.to_bytes(32, 'little'), raw(r['accepts']))
    equal(positions, set(range(144)))
    # Pin the exercised groups so truncating one cannot silently pass.
    for group, keys, counts in [
        (a, 'asert nbits compress timestamps histories header_nbits', [564, 24, 22, 15, 15, 13]),
        (c, 'block_work pow pow_chains chains forks', [34, 99, 5, 8, 12]),
        (w, 'compact_size block_weights', [8, 28]),
    ]:
        equal([len(group[k]) for k in keys.split()], counts)
    equal((len(codec['compact_size']), len(headers), boundaries), (12, 2, 24))
    print('PASS: 653 ASERT/target/time, 158 work/PoW/fork, 36 weight/size, '
          '38 codec examples and 36,864 single-byte header trials')


if __name__ == '__main__':
    main()
