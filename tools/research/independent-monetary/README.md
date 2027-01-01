# Independent monetary accounting (research slice)

A step toward the independent replacement-client drill in [#190](https://github.com/continuon-org/core/issues/190). This is a local Testnet v0 fixture audit, **not a consensus validator**, protocol change, release witness or launch requirement.

The checker is implemented from [the Wave 2 specification](../../../rfcs/specs/wave2-tier1-consensus.md) (§§3.1, 4.1–4.3, 5), using independent Python integer arithmetic and parsing, without importing any Rust, Lean or other Continuon implementation. It depends only on Python 3's standard library. The published vectors and node fixture provide independent expected values; no fixtures are copied into this directory.

## Run from the repository root

```sh
python3 -B tools/research/independent-monetary/audit.py emission vectors/emission_vectors.json
python3 -B tools/research/independent-monetary/audit.py node-fixture-prefix crates/node/tests/fixtures/rule_chain.txt
python3 -B tools/research/independent-monetary/audit.py chain-vector vectors/valid_block_vectors.json '12 blocks'
python3 -B tools/research/independent-monetary/test_cli.py
```

Expected on the development base `a9ad3e0f1092e7d7f0b94bfbaf17a3014bf62138`:

- [tested] All 21 issuance fixture rows match. The calculation uses the alternative identity `C - ceil(C*K/(h+K))` for scheduled issuance.
- [tested] The node fixture's first 13 blocks (genesis, active first-block and active short-chain rows only) claim 12,000 atoms of 9,582,434,029 scheduled atoms.
- [tested] The named toy fixture '12 blocks' reports 12 blocks, no claimed atoms, 8,783,901,200 scheduled atoms. The fixture contains zero-output coinbases.
- [tested] Nine CLI test methods pass; they include all eight published coinbase-chain examples, numeric representation checks, malformed inputs and a real published spend-bearing vector classified as unsupported.

These are tests of the supplied fixture data, not measurements of a running network or proofs. The node fixture includes intentional underclaims. Named chain-vector checks never consult the fixture's expected validity field when making a decision; only the separate tests use that field as an oracle. Those eight particular chain examples agree with the monetary subset; other consensus failures can go undetected.

## Own data inputs

```sh
python3 -B tools/research/independent-monetary/audit.py coinbase-sequence /path/to/blocks.json
```

Supply an ordered JSON array of raw block hex strings, beginning at declared height zero. The checker also accepts the published tools' textual fixture representation (hex segments separated by dots, repeated bytes such as `00*64`). It checks the coinbase envelope, stated heights, canonical counts, framing, coinbase output amounts, genesis underclaim and per-height and cumulative scheduled ceilings. Header bytes are skipped. The sequence's actual provenance and ordering are assumed, not established. It neither mines nor writes any chain data.

Exit code 0 means only the reported checks matched (`MATCHED_EMISSION_ROWS_ONLY` or `MATCHED_COINBASE_ACCOUNTING_ONLY`), 1 means malformed input or a checked condition failed, and 2 (`UNSUPPORTED`) means that the next block declares multiple transactions, so the checker stops without validating its remainder. It never treats an unexamined spend as zero fees.

## What remains unknown

This tool does **not** establish chain identity, header links, expected genesis ID, proof of work, time, roots, weight, fees, spending authority, UTXO identity or completeness, canonical chain selection, database decoding, or the live network's supply. A valid result does not establish a valid chain. There has been no independent human or model-family review of this slice yet; independence here refers only to implementation separation.

Next, develop a stable export for full-node block bytes and independently replay spend and fee accounting with an independently validated UTXO construction. Run the same job from a second implementation and without access to the incumbent maintainer; specify and test each additional claim separately. Do not turn this into a mandatory CI or release gate before independent review and the existing governance process.
