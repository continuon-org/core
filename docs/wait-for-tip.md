# Wait for a local test chain

For test coins only. Build the client with `cargo build --release -p devnet`.
Start a [local node](node-rpc.md#1-requests). From the repository root, wait for
height 720 or above on regtest, for up to five minutes:

```sh
genesis=1ce1c3569331b2e18dc02c15bc65163edba6048f3d095e7894cf938d50560ad3
python3 scripts/wait_for_tip.py --genesis "$genesis" --height 720 --timeout 300
```

To watch for a change, replace `--height 720` with `--after "$tip"`, where
`tip` is the last observed 64-digit block ID in node byte order. A replacement
at the **same or lower height** counts. An already different tip returns
immediately. Use the expected genesis ID of your chain, not the current tip.
To choose a different local RPC port or built client use `--port 19332` or
`--client /path/to/continuon-devnet`.

- Exit 0: one JSON line with `genesis_id`, `height` and `tip` from the same
  matching reply. The ID is the observed tip, not necessarily the block at
  the requested height.
- Exit 1: deadline reached, including time waiting for the client (default
  60 seconds, range 1 to 86400). Exit 2: argument, chain, client or reply
  error. Neither prints a result on stdout.

This runs the existing local `call getchaininfo` client immediately and
waits a second between unsuccessful observations. It holds no RPC slot
between samples. It trusts the local node, can miss intervening changes and
does not prove a payment confirmed. Recheck the payment against the active
chain after waking. No new node method, network subscription or wallet needed.
