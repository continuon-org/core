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
