# Test & Finish on regtest

## Order of decisions

Two native wallets use separate files on one trusted host with a private regtest node.
Use disposable coins only. The sender reviews the test amount, destination, change,
total and fees before making a test payment. Save its signed bytes before submitting.
Keep one plan per new directory. Preserve that directory even if the node gives no reply.

Once the test appears in a block, the sender creates a challenge for that exact test,
block, network and plan, with a fresh nonce. The receiver checks that the payment
belongs to this wallet and is included there. Only after the receiver agrees may it
sign a domain-separated receipt. The signature establishes control of a key at that
point. It says nothing about identity, backups or finality.

The sender verifies the receipt and inclusion before showing the remainder for
separate approval. Check the same block again after approval. A change or missing
answer stops the operation. The finish must spend only the test's own change, with
a relative age of at least one block. A chain switch after the check may remove both
payments. The same parent can return elsewhere and make a signed child spendable.

Reserve the attempt exclusively before signing. If interrupted before saving the
signed finish, leave the reservation in place and stop. Never treat a timeout as a
refusal. After saving, only submit the saved bytes, including after a lost reply.
A new attempt or a new plan is unsafe while the result is unknown.

## Scope and history

An exploratory prototype preceded its model. That prototype stays separate.
This design starts again from main, checks the ordered decisions in Veil first,
then implements them independently. It assumes truthful local node responses,
preserved local state, one active operator and ordinary process interruptions.
Power loss, concurrent operators, hostile files, other devices, public networks
and recovery of a lost session are outside this exercise.

## Try the two wallets

The executable regression starts a private node and makes disposable wallets.
It runs the online binary in separate processes, checks wrong or missing proof,
withholds a block after the approval prompt and simulates a lost acknowledgment.
Run from the repository root with the pinned Rust toolchain.

```sh
cargo test --locked --release -p wallet-online --test restore test_and_finish_lost_reply
```

For a manual run use two terminals on the same host, in a private working
directory with two **new regtest wallets** called `sender` and `receiver`.
Use an existing local regtest node with the matching genesis and set `PORT`
in both terminals. The sender needs one mature coin covering 1 CTN and two
0.0002 CTN fees, with any leftover large enough for change. Use a fresh
directory name in place of `run1` each time you start an unrelated experiment.

1. In the receiver terminal run `continuon-wallet-online receive receiver --port "$PORT"`.
   Check the address out of band and set `DEST` in the sender terminal to that address.
2. Run `continuon-wallet-online test-start sender "$DEST" 1 0.1 0.0002 run1 --port "$PORT"`.
   Read the test, fee and change. Enter `yes` only to approve that transaction.
3. After inclusion run `continuon-wallet-online test-challenge sender run1 --port "$PORT"`.
4. In the receiver terminal run `continuon-wallet-online test-prove receiver run1/challenge run1/receipt --port "$PORT"`.
   Check the test and proposed remainder before entering `PROVE`.
5. In the sender terminal run `continuon-wallet-online test-finish sender run1 --port "$PORT"`.
   Read the full destination, change and fee. Enter `FINISH 0.90000000 CTN` only to approve.
6. After inclusion run `continuon-wallet-online balance receiver --port "$PORT"`.
   Expect 1 CTN in two outputs. Both use the same address, which links them publicly.

Only the challenge and receipt should cross between the two roles. Never move a
seed or share the sender directory with another operator. These terminals are
not independent security boundaries. Keep every file. If submission is uncertain,
retry only the original saved payment, for example
`continuon-wallet-online submit run1/finish.tx --port "$PORT"`.
Do not use replacement advice for this exercise. If `reserved` exists without a
complete signed file, stop. A new signature could duplicate the payment.
