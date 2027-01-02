# When can a returning wallet say its scan is complete?

Research exercise for #165 and #180. This is a synthetic history check,
not a change to the node, wallet, saved scan, network or consensus rules.

An owner finds a payment in block 1. Block 3 spends it but pays nothing
back to the owner. A service returns the payment and no spend. Even a
valid inclusion proof for the payment cannot tell the owner that the
coin is still unspent. If block 3 is unavailable and nothing independently
accounts for it, the answer is **unknown**, not an available balance.

## Reproduce

From the repository root with Python 3.10 or later:

```sh
python3 tools/research/recovery_coverage.py -v
```

The five-block fixture has a payment, an unrelated block, a spend, a
payment to a key added later and a payment spent with change in the same
block. The tests compare against hand-written outpoints and creation and
spend heights, not just the net balance. They try all 1,024 combinations
of peer hits and local summary availability. Without local summaries a
silent peer still requires all five bodies. With complete local summaries
and the original watch set it takes three; adding the later key takes
four. These are fixture counts, not bandwidth estimates. Building the
summaries already required reading the complete blocks.

## What counts as evidence

Pin the network, canonical chain through a chosen tip and watch set
independently of the service. The model assumes chain selection, parent
links, complete block validation, unique outpoints and a trusted mapping
from identifiers to contents. It checks contiguous heights from 1, not
chain validity. Its local summaries are immutable projections produced in
memory during an earlier full validation. Never deserialize a peer reply
as a local summary. A checksum alone does not establish its origin or
completeness. Missing, untrusted or damaged summaries mean no summary.

For each block in order:

1. Check an independently derived local summary for that exact network,
   height and block ID. An unmatched reference cannot justify a skip.
2. A block can be skipped only when no spendable output matches a watched
   locking digest **and** no input spends a tracked outpoint. Peer hits
   can request extra inspection but cannot override local evidence.
3. Otherwise obtain the complete validated block and apply transactions
   in order. If unavailable, stop at the first unresolved block. Do not
   publish partial history as a balance or advance a durable checkpoint.

Why this works for the modeled history: start with no tracked coins.
For a skipped block the first condition rules out any new tracked coin,
including one spent later in that block. The second rules out changes to
existing coins. Its effect is therefore the identity. Every other block
is replayed in full. Induction gives the same history as full replay for
that fixed snapshot and key set, or an explicit gap.

A real wallet also has key discovery, used branches, maturity, saved
state and pending transactions. None is certified here. Compare
[the scan rules](wallet-format.md) and
[transaction processing](../crates/wallet/src/history.rs). Restart on
watch expansion or canonical path change in this experiment. Before any
integration compare the full wallet state to fresh scans on reorgs and
key discovery, and recheck the snapshot before publishing results.

## What would let a fresh wallet skip a remote range?

For a range of the independently selected chain, an independent verifier
would have to establish that **every** relevant output digest and spent
prevout in every canonical block is represented. Bind the evidence to
the network, exact interval, ordered block IDs, extraction rules and
version. Check coverage from the first required block through the tip
without gaps. If the evidence is query-specific, bind it to the watch
set and incoming tracked outpoints too. Only then can a negative for
both sets justify a skip. Positive ranges still need exact replay here.

A provider's own index root, a list of matching transactions or agreement
among providers does not establish that condition. This exercise supplies
no such remote proof. A fresh wallet without local evidence must obtain
all required validated bodies or report incomplete recovery. No watch
keys or real owner records are sent anywhere.
