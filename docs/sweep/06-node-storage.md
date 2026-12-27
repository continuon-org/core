# Claims under review: node storage

This document states what existing code on main is meant to guarantee. It changes no code. It is only right if every claim below holds, so a claim that the code breaks is a defect of the change, and its anchor is the line of code that breaks it.

This is a temporary work list and will not be merged. The claims are guesses to test against main at 8b16c3c. Missing citations, missing files in the list below, and wording that is broader than the documentation promises are expected in it. What matters is only code that behaves wrongly: against its own comments, its documentation or its tests, or with harm to a user.

**Question:** Can a crash or a disk fault leave the node with a wrong chain that it does not notice?

## Claims

1. After a power cut between any two disk operations, opening the store gives the state after some block that was fully accepted, and nothing that was acknowledged is lost.
2. The index is never ahead of the archive, and an index that belongs to another archive is refused.
3. A damaged record in the middle of the archive is reported and never skipped or cut off as if it were an unfinished end.
4. Two processes cannot open one directory for writing.
5. Segment and position arithmetic cannot overflow or point into another record, for any file contents.

## Code that has to keep them

- `crates/node/src/archive.rs`
- `crates/node/src/chain.rs`
- `crates/node/src/fs.rs`
- `crates/node/src/redb_index.rs`
- `crates/node/src/index.rs`
- `crates/node/src/crc32c.rs`
- `crates/node/tests/archive.rs`
- `crates/node/tests/chain.rs`

## Already known

These limits are documented and are no exception to report again: side branches are not loaded at start, and there is no pruning.
