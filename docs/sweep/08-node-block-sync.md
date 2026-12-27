# Claims under review: node block sync

This document states what existing code on main is meant to guarantee. It changes no code. It is only right if every claim below holds, so a claim that the code breaks is a defect of the change, and its anchor is the line of code that breaks it.

This is a temporary work list and will not be merged. The claims are guesses to test against main at 8b16c3c. Missing citations, missing files in the list below, and wording that is broader than the documentation promises are expected in it. What matters is only code that behaves wrongly: against its own comments, its documentation or its tests, or with harm to a user.

**Question:** Can a few hostile peers keep a node from getting an honest block that another peer offers?

## Claims

1. While one honest outbound peer has a block of the best chain, the node connects that block within the times in the peer protocol document, whatever the other peers send or hold back.
2. A wrong compact block, wrong transactions for it, or a short ID collision never makes the node give up on the honest block.
3. Every request slot, waiting body and rebuild entry is freed when its peer leaves, its block connects, or its branch loses.
4. A block counts as invalid only if its own header or transactions break a rule, and never because of what a peer did.
5. Blocks that wait for their parent stay within the documented count and disk size, also after a failed write.

## Code that has to keep them

- `crates/node/src/p2p/blocks.rs`
- `crates/node/src/p2p/compact.rs`
- `crates/node/src/p2p/storage.rs`
- `crates/node/src/p2p/sync.rs`

## Already known

These limits are documented and are no exception to report again: delays under 2 minutes, a node whose peers and seeds are all hostile, and false chains while the least chain work is 0.
