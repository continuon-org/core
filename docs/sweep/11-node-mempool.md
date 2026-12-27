# Claims under review: node mempool

This document states what existing code on main is meant to guarantee. It changes no code. It is only right if every claim below holds, so a claim that the code breaks is a defect of the change, and its anchor is the line of code that breaks it.

This is a temporary work list and will not be merged. The claims are guesses to test against main at 8b16c3c. Missing citations, missing files in the list below, and wording that is broader than the documentation promises are expected in it. What matters is only code that behaves wrongly: against its own comments, its documentation or its tests, or with harm to a user.

**Question:** Can waiting transactions and the chain get out of step?

## Claims

1. After any order of additions, replacements, blocks, reorganizations and storage failures, every transaction in the pool is valid on the active chain or waits aside for a named reason.
2. No two transactions in the pool spend the same coin, and none has a missing parent.
3. A replacement always pays at least what it takes out plus the lowest rate, with exact arithmetic at the largest possible fees and weights.
4. The counted memory never drifts from the memory in use, and the pool never passes its limit.
5. The file of waiting transactions loses nothing but damaged records, and never brings back an invalid transaction or stops the node from starting.

## Code that has to keep them

- `crates/node/src/mempool.rs`
- `crates/node/src/pool.rs`
- `crates/node/src/saved.rs`
- `crates/node/src/spending.rs`
- `crates/node/tests/pool.rs`
- `crates/node/tests/saved.rs`
- `crates/devnet/tests/mempool.rs`
- `docs/mempool.md`

## Already known

These limits are documented and are no exception to report again: docs/mempool.md sections 8 and 9.
