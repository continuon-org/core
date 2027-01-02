# What the block rules guarantee to a holder

These statements are proved in Lean from the [locked block rules](../lean/consensus-rules/ConsensusRules/ValidBlockSpec.lean) of Testnet v0. The proofs are in [`Promises.lean`](../lean/consensus-rules/ConsensusRules/Promises.lean). They add no rule, and the statements themselves are not locked. AI agents wrote and checked them; no person has reviewed them yet.

| Guarantee | Theorem | In plain words |
| --- | --- | --- |
| Nobody can take, freeze or expire a coin | `no_seizure`, `moves_needs_key` | An unspent coin keeps its amount, lock and age through any number of later blocks. That ends only when a payment shows its key and a signature that verifies over the whole payment |
| No coin gets stuck | `no_trap` | Whoever can sign for a mature coin can move it to any address. A block with that payment exists on top of every valid chain, and it needs only proof of work |
| The rules leave no gap | `block_rule_unique`, `genesis_rule_unique` | Any block rule that meets the locked statements is the same rule |

## Where the guarantees stop

- **One chain.** A branch with more work can drop the block that created a coin.
- **Miners choose.** A miner can leave a payment out of a block, and an empty block is valid.
- **Cryptography is assumed.** A forged signature would count as the owner's. The theorems name a hash collision as the one other way out.
- **Coins that nobody can open.** A mistyped address or a lost key is outside these proofs.
- **One lock type.** They cover `SingleSig`, the only coin type in the rules today. A new type needs its own proof.
- **An end far away.** No block may carry a time after second 2⁴⁰, about the year 36,800. So every valid chain is finite (`chain_ends`), and `no_trap` holds before that second.
- **The rules, not the program.** [Which Rust code is proved](./rust-rule-coverage.md) is listed separately.

## The limit that the proofs led to

A network can charge extra block weight for each signature of a scheme (`extra_sig_weight`). Testnet v0 charges 0, and the Mainnet values are open ([#65](https://github.com/continuon-org/core/issues/65)). If a network charged more than a whole block, no block could hold such a signature, and every coin of that scheme would be stuck while all other locked statements still held (`heavy_scheme_traps`).

A locked statement now limits the value to 2,088,537. That is the block limit of 2,097,152 minus the 8,615 that a block needs to move one coin to one new output. The [specification](../rfcs/specs/wave2-tier1-consensus.md) has the limit in §4.5. The Mainnet values need the same statement when they are chosen.
