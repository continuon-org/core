# Can a returning wallet skip local history without losing a spend?

Research companion to #180. The owner has already recovered and validated the
history. A local process has indexed it once. Can a subsequent rescan for a
different set of addresses read fewer segments? Building the index reads
everything. No first-download saving, remote proof or change to Core is implied.

Run from the repository root with Python 3.11 or later, no dependencies:

```sh
python3 tools/research/wallet-rescan/rescan.py
python3 -m unittest discover -s tools/research/wallet-rescan -v
```

## What the model counts

Each immutable segment holds ordered events: spendable outputs keyed by locking
digest and spends keyed by previous outpoint. Both are synthetic integers.
Compare [the wallet's history scan](../../../crates/wallet/src/history.rs) and
[the saved scan rules](../../../docs/wallet-format.md#8-the-saved-scan).
The comparison retains creation height, owner and first spend height, including
spent coins. It does not model address derivation, amounts, maturity, pending
transactions, block validation or the wallet file format.

A local index keeps two sets of low bits per segment. Skip only when neither
a watched digest nor a still-live owned outpoint matches its respective set.
Otherwise replay the whole segment in order. If an owned receipt and spend
both fall inside one segment, the receipt alone triggers replay. If the first
relevant event is a spend of an earlier receipt, its outpoint is still live
on entry. Thus a skipped segment cannot change this model's result. Collisions
can only trigger extra reads. This assumes valid transactions and unique outpoints.

Each call starts at the beginning with a fixed watch set. If discovery widens
that set, restart, including previously skipped segments, until the wallet's
own discovery rule is satisfied. A replacement segment is a new object even
at the same height. Unknown objects always get full replay. No persisted or
peer-provided summary is accepted. A future integration must discard stale,
incomplete, corrupt or unverified summaries and fall back to the normal scan.
A filter does not establish which chain is current or that an archive is complete.

## Reproducible example

Seed 180, 180 segments with 128 unrelated outputs apiece, one watched receipt
and its spend in two different segments. Entries are segments replayed, including
the two required ones. Every cell is checked against a full scan.

| Tag bits | 1 watched | 20 watched | 1,000 watched |
| ---: | ---: | ---: | ---: |
| 12 | 7 | 80 | 180 |
| 16 | 2 | 7 | 159 |
| 20 | 2 | 2 | 21 |
| 24 | 2 | 2 | 4 |

This counts replay decisions, not bytes, RAM or latency. Python sets are not a
packed index. Narrow tags can lose all benefit as the watch set grows. Before
considering integration, compare complete wallet histories against the Rust
scanner over real testnet fixtures, including deep reorganizations and branch
discovery. Measure index construction, lookup CPU, live outpoint probes, disk
bytes (including index reads), repeated passes and end-to-end latency against
both the existing saved scan and a cold scan. Reject the optimization on any
history mismatch or if the measured costs exceed the avoided work.
