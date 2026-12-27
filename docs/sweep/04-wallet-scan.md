# Claims under review: wallet scan

This document states what existing code on main is meant to guarantee. It changes no code. It is only right if every claim below holds, so a claim that the code breaks is a defect of the change, and its anchor is the line of code that breaks it.

This is a temporary work list and will not be merged. The claims are guesses to test against main at 8b16c3c. Missing citations, missing files in the list below, and wording that is broader than the documentation promises are expected in it. What matters is only code that behaves wrongly: against its own comments, its documentation or its tests, or with harm to a user.

**Question:** Can the wallet show a wrong balance or miss its own coin while its node is honest?

## Claims

1. A scan that goes on from the saved file always finds the same as one from the first block, for every order of new blocks, reorganizations, gaps and key uses.
2. A coin that a block spends is never offered again, and a coin whose spend was reorganized away is offered again.
3. Coins from mining are offered at exactly the height at which consensus lets them be spent, not one block early or late.
4. A damaged, old or foreign scan file never changes what a command says.
5. The wallet never gives out an address that a later recovery with the default gap would not search, apart from the two documented cases.

## Code that has to keep them

- `crates/wallet/src/scan.rs`
- `crates/wallet/src/history.rs`
- `crates/wallet-online/src/saved.rs`
- `crates/wallet-online/src/lib.rs`
- `crates/core-types/src/spend.rs`
- `crates/wallet/tests/scan.rs`
- `crates/wallet-online/tests/restore.rs`

## Already known

These limits are documented and are no exception to report again: docs/wallet-format.md sections 5 and 8 (the two cases that the gap of 20 does not cover).
