# Claims under review: node accepts invalid

This document states what existing code on main is meant to guarantee. It changes no code. It is only right if every claim below holds, so a claim that the code breaks is a defect of the change, and its anchor is the line of code that breaks it.

**Question:** Can the node accept an invalid block, or refuse a valid one, although the rules in core-types are right?

## Claims

1. The node passes the right hash function, signature function, chain, height, timestamps and coins to every rule in core-types.
2. Every block that joins the active chain has passed every rule, on each path: live, after a restart, in a reorganization, and when the index is rebuilt.
3. Connecting a block and taking it back leaves the set of unspent coins exactly as it was, including coins made and spent in one block.
4. A failure of the disk or a lack of memory is never remembered as the block being invalid.
5. A block body that was altered on the way never makes the node refuse the honest block with the same header.

## Code that has to keep them

- `crates/node/src/rules.rs`
- `crates/node/src/spending.rs`
- `crates/node/src/chain.rs`
- `crates/node/src/header_rules.rs`
- `crates/core-types/src/chain_rules.rs`
- `crates/core-types/src/spend.rs`
- `crates/core-types/src/block.rs`
- `crates/node/tests/rules.rs`
- `crates/node/tests/chain.rs`

## Already known

These limits are documented and are no exception to report again: the status notes at the top of the files (prototype, not yet admitted under ARCHITECTURE.md section 8).
