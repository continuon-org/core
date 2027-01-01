# Share a payment request for test coins

The recipient sends **one address and one amount** as text. The payer can
check them without opening a wallet. This experimental helper is not a
Bitcoin link, a registered URI scheme, a signing request or proof of payment.
It never contacts a node, signs, sends or asks for recovery text.

From the repository root, start with your own network and its genesis ID.
For a testnet rehearsal, get that ID from `continuon-node network rehearsal.json`
and check it independently (see [testnet rounds](testnet.md)). The same
address prefix can appear on two rounds. For a local network, use
`--network regtest` and its ID instead.

Set `GENESIS` to the 64 hex digits and `ADDRESS` to a fresh receive address
from your wallet. Never pass a seed. The recipient runs:

```sh
python3 -I scripts/payment_request.py --network testnet --genesis "$GENESIS" create "$ADDRESS" 2.5
```

The payer uses their **own** genesis ID, not one copied from the request.
Paste the link at the prompt, not as a shell command:

```sh
IFS= read -r REQUEST
python3 -I scripts/payment_request.py --network testnet --genesis "$GENESIS" read "$REQUEST"
```

This prints JSON with the network, genesis, full address, amount in CTN
(`"2.50000000"`) and atoms (`250000000`). Confirm the address and amount
with the recipient independently. A replacement link can have a perfectly
valid checksum. If you choose to pay, use the [wallet](wallet-format.md#7-a-wallet-with-a-node)
separately, checking the destination, amount and fee before signing.

## Exact format

`continuon:ADDRESS?amount=CTN&genesis=ID`

The link uses the lower-case [§3 address](wallet-format.md#3-text),
decimal CTN with exactly eight fractional digits and no redundant leading
zeros, and the lower-case genesis ID. No other fields, alternate ordering,
escaping or whitespace. Creation also accepts upper-case addresses and
amounts with fewer decimals. Both commands check the wallet minimum of
7,930 atoms and the total supply cap of 21 million CTN, not actual funds,
fees, network availability or whether an address is fresh. The script
uses the Python test reference's address encoder on public data only.
