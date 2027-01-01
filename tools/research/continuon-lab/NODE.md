# Observe a local Continuon node

The trials are off-chain. This optional adapter adds the local chain tip observed
**after** successful trials to a JSON receipt. It never gives the node the
report, requests a wallet, mines, broadcasts, or changes consensus.

## One-command smoke test

From this directory, using the Python environment in README.md and a trusted
Continuon core checkout on Linux or macOS:

```sh
python with_devnet.py /path/to/core --receipt fresh-run.json
```

The helper uses the checkout's existing `target/release/continuon-devnet`
(or tries `cargo build --locked --offline --release -p devnet` if absent;
the Rust toolchain and dependencies must already be cached). Ensure the
binary matches the checkout first. It starts the unpeered local node on
an ephemeral IPv4 loopback port with temporary storage, requires height zero,
runs all three trials, then stops that process and removes its temporary data.
Use a new filename. For an already running `continuon-devnet run` or
`continuon-node run … --local`, use its RPC port instead:

```sh
python run.py all --node-port 19332 --receipt existing-run.json
```

A successful run prints READ node context. To check the saved binding offline:

```sh
python -c 'import json,node_bridge,sys; sys.exit(0 if node_bridge.verify(json.load(open(sys.argv[1]))) else 1)' fresh-run.json
```

## What is checked

The adapter sends JSON-RPC 2.0 POSTs to 127.0.0.1 only. It matches
`getchainspec` and `getchaininfo` against the pinned local regtest genesis,
checks height and tip format, and requires `getworkabove` for that tip to
report exactly one block including itself. A moving tip can require a retry.
The binding is SHA-256 over the version prefix in node_bridge.py and compact,
key-sorted JSON of the report without node metadata paired with the observed
context. This detects accidental changes, **not** fabrication: anyone can
recompute it. A trusted local process is assumed. The check neither validates
headers independently nor proves inclusion, timing, finality, or transaction
execution. It refuses launch rehearsals, public networks and other genesis IDs.

Contract checked against core [RPC](https://github.com/continuon-org/core/blob/a9ad3e0f1092e7d7f0b94bfbaf17a3014bf62138/docs/node-rpc.md),
[service](https://github.com/continuon-org/core/blob/a9ad3e0f1092e7d7f0b94bfbaf17a3014bf62138/crates/node-rpc/src/service.rs)
and [G-0 genesis](https://github.com/continuon-org/core/blob/a9ad3e0f1092e7d7f0b94bfbaf17a3014bf62138/crates/devnet/src/genesis.rs).
At this revision public Testnet v0 is not open. Automated tests use an
HTTP fixture, not a Rust node; real-node interoperability remains unverified.
