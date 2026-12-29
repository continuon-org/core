# Which rule code is proved

A node decides which blocks are valid with the Rust code behind the four methods of `ChainRules` in [`crates/node/src/chain.rs`](../crates/node/src/chain.rs). [`ARCHITECTURE.md` §8](../ARCHITECTURE.md#proof-of-the-rust-rule-code-before-mainnet) requires a proof, for every input, that this code follows the locked Lean rules. This page lists what is proved and what is not (#735). The rules cannot be frozen while a cell below has a dash or [`rule-functions.txt`](../verification/rule-functions.txt) has an unproved function. Three more methods of `ChainRules` take a block back that this node accepted before and whose signatures it has [dropped](./node-storage.md). [They are listed below](#between-the-node-and-the-rule-code), and so are [the store's decisions](#the-stores-decisions) about which blocks to ask about and which chain to follow.

**All four methods are proved, and no rule function is left without a proof.** The proof of a method covers every function that it calls, so [`rule-functions.txt`](../verification/rule-functions.txt) has only the four. `whole_block_matches` joins them: a block passes `link`, `chain_work` and `connect` exactly when the locked definition of a valid block accepts it, and the new chain, its work and its coins are those of that definition. The proofs rest on the [assumptions](#assumptions) below, and they do not cover [the code in the node](#between-the-node-and-the-rule-code) that calls these methods.

This page covers the Rust code. [`valid-block-coverage.md`](./valid-block-coverage.md) lists the Lean definition of each rule. Vectors, random blocks and Kani also test this code, but they do not try every input, so they are not counted here.

## The four methods

| Method | Function | Proved by | Assumptions |
| --- | --- | --- | --- |
| `link` | `chain_rules::link` | `link_matches` | A1 to A6, A8 |
| `chain_work` | `chain_rules::chain_work` | `chain_work_matches` | A1 to A8 |
| `connect` | `chain_rules::connect` | `connect_matches` | A1 to A8 |
| `outworks` | `chain_rules::outworks` | `outworks_matches` | A1 to A5, A7, A8 |

The assumptions are those that a node needs, so there can be more of them than for the statement about the function alone.

## Statements

Each statement is in [`RustSpec.lean`](../verification/rules-aeneas/RulesAeneas/RustSpec.lean), which is locked, and says that the function always returns and gives the result of the Lean definition.

| Theorem | Function | Lean definition | File | Conditions on the input | Assumptions | CI job |
| --- | --- | --- | --- | --- | --- | --- |
| `scheduled_supply_matches` | `emission::scheduled_supply_after` | `scheduledSupplyAfter` | EmissionSpec | None | A1 to A5 | Rule Code Proofs |
| `subsidy_matches` | `emission::subsidy_at_height` | `subsidyAtHeight` | EmissionSpec | None | A1 to A5 | Rule Code Proofs |
| `timestamp_valid_matches` | `timestamps::timestamp_valid` | `timestampValid` | AsertSpec | None | A1 to A5 | Rule Code Proofs |
| `template_timestamp_matches` | `timestamps::template_timestamp` | `templateTimestamp` | AsertSpec | None | A1 to A5 | Rule Code Proofs |
| `div_rem_matches` | `u256::{U256}::div_rem` | Division of natural numbers | RustSpec | None | A1 to A5 | Rule Code Proofs |
| `mul_wide_matches` | `u256::{U256}::mul_wide` | Multiplication of natural numbers | RustSpec | None | A1 to A5 | Rule Code Proofs |
| `next_target_matches` | `asert::asert_next_target` | `asertNextTarget` | AsertSpec | None | A1 to A5 | Rule Code Proofs |
| `compress_matches` | `asert::compress` | `compress` | CodecSpec | None | A1 to A5 | Rule Code Proofs |
| `expand_matches` | `asert::expand` | `expand`, `canonicalNBits` | CodecSpec | None | A1 to A5 | Rule Code Proofs |
| `block_work_matches` | `chainwork::block_work` | `blockWork` | ChainSpec | None | A1 to A5 | Rule Code Proofs |
| `add_work_matches` | `chainwork::{ChainWork}::checked_add` | Addition of natural numbers | RustSpec | None | A1 to A5 | Rule Code Proofs |
| `compare_work_matches` | `chainwork::{impl Ord for ChainWork}::cmp` | Order of natural numbers | RustSpec | None | A1 to A5 | Rule Code Proofs |
| `partial_compare_work_matches` | `chainwork::{impl PartialOrd<ChainWork> for ChainWork}::partial_cmp` | Order of natural numbers | RustSpec | None | A1 to A5 | Rule Code Proofs |
| `header_read_matches` | `codec::{impl Wire for BlockHeader}::read` | `headerCodec` | CodecSpec | None | A1 to A5 | Rule Code Proofs |
| `merkle_root_matches` | `merkle::domain_merkle_root` | `root` | DomainMerkleSpec | The hash and the leaf encoding always return, and give the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `verify_proof_matches` | `merkle::verify_domain_merkle_proof` | `verify` | DomainMerkleSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `read_block_matches` | `block::read_block` | `blockCodec`, `Block.rootsMatch` | CodecSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `write_block_matches` | `codec::{impl Wire for Block}::write` | `blockCodec` | CodecSpec | The bytes fit in the address space | A1 to A5 | Rule Code Proofs |
| `block_id_matches` | `codec::block_id` | `blockId` | CodecSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `pow_hash_matches` | `block::pow_hash` | `powHash` | CodecSpec | Both hashes always return, and give the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `txid_matches` | `codec::txid` | `txid` | CodecSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `wtxid_matches` | `codec::wtxid` | `wtxid` | CodecSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `tx_root_matches` | `codec::tx_merkle_root` | `txMerkleRoot` | CodecSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `witness_root_matches` | `codec::witness_commitment_root` | `witnessCommitmentRoot` | CodecSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `locking_digest_matches` | `codec::single_sig_locking_digest` | `singleSigLockingDigest` | CodecSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `spend_digests_matches` | `codec::{SpendDigests}::compute` | `spendDigests` | CodecSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `sighash_matches` | `codec::{SighashPreimage}::message` | `hashInput` | CodecSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `check_unmined_matches` | `block::check_unmined_header` | `brokenBeforeMining` | RustSpec | None | A1 to A5 | Rule Code Proofs |
| `check_header_matches` | `block::check_header` | `headerVerdict` | RustSpec | Both hashes always return, and give the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `genesis_header_matches` | `block::genesis_header_valid` | The header rules in `validGenesis` | ValidBlockSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `genesis_body_matches` | `block::genesis_body_valid` | `genesisBody` | ValidBlockSpec | None | A1 to A5 | Rule Code Proofs |
| `body_weight_matches` | `block::body_weight_valid` | `weightValid` | WeightSpec | None | A1 to A5 | Rule Code Proofs |
| `apply_spend_matches` | `spend::apply_spend` | `applySpend` | SpendSpec | The hash and the signature check always return, and give the same answer for the same input. The set of coins does what `IsCoins` in RustSpec says, or gives an error | A1 to A7 | Rule Code Proofs |
| `connect_block_matches` | `spend::connect_block` | `connectBlock` | SpendSpec | The hash and the signature check always return, and give the same answer for the same input. The set of coins does what `IsCoins` in RustSpec says, or gives an error. At most 4,096 transactions | A1 to A7 | Rule Code Proofs |
| `link_matches` | `chain_rules::link` | `blockCodec`, `Block.rootsMatch`, `blockId` | CodecSpec | The hash always returns, and gives the same answer for the same input | A1 to A6 | Rule Code Proofs |
| `chain_work_matches` | `chain_rules::chain_work` | `headerValid`, and the header rules in `validGenesis` | ValidBlockSpec | The two hash functions always return, and give the same answer for the same input. The caller describes the chain as `IsChain` in RustSpec says | A1 to A7 | Rule Code Proofs |
| `connect_matches` | `chain_rules::connect` | `coinsAfter`: every rule for the transactions but the two roots in the header | RustSpec | The hash and the signature check always return, and give the same answer for the same input. The set of coins does what `IsCoins` in RustSpec says, or gives an error | A1 to A7 | Rule Code Proofs |
| `whole_block_matches` | `chain_rules::connect` | `validBlock`, `validGenesis` | ValidBlockSpec | The two hash functions and the signature check always return, and give the same answer for the same input. The caller keeps the chain as `IsStored` in RustSpec says, and gives the same bytes to `link`, `chain_work` and `connect`. The set of coins does what `IsCoins` says, or gives an error | A1 to A7 | Rule Code Proofs |
| `outworks_matches` | `chain_rules::outworks` | `outworks` | ChainSpec | Each work is the `tipWork` of a chain | A1 to A5 | Rule Code Proofs |
| `unmined_header_matches` | `chain_rules::unmined_header_valid` | `headerFollows`: every rule for a header but the proof of work | RustSpec | The caller describes the chain as `IsChain` in RustSpec says | A1 to A5, A7 | Rule Code Proofs |

Some results are narrower than they may sound. `header_read_matches` and `read_block_matches` do not say which error a bad header or block gives, and `header_read_matches` compares the unread bytes only for a header that is accepted. `tx_root_matches`, `witness_root_matches` and `spend_digests_matches` do not say either which error comes back. `check_unmined_matches` and `check_header_matches` do say which error comes back. But both functions take what they need to know about the chain from their caller. That `chain_work` gives them the right values is part of `chain_work_matches`. `brokenBeforeMining` and `headerVerdict` put the locked rules for the timestamp, the difficulty and the proof of work in the order in which the Rust checks them. `apply_spend_matches` and `connect_block_matches` do not say which error a bad transaction or block gives. After an error the set of coins may already have changed, and they say nothing about it. `connect_block` checks no header, root or weight, and `connect` checks no header or root: `link` and `chain_work` do. `unmined_header_valid` is for miners and not one of the four methods. These functions give no answer for some inputs, and the statement says exactly for which:

- `domain_merkle_root` for an empty list or for more leaves than half the address space. A block has 1 to 4,096 transactions.
- `read_block` for more than 2,097,152 bytes, or a header root that does not match the transactions. `blockCodec` alone accepts both.
- `tx_merkle_root` and `witness_commitment_root` for an empty list or more than 4,096 identifiers, and `compute` when the number of spent outputs is not the number of inputs. The definitions do not take such lists.
- `asert_next_target` for a genesis target outside 1 to `2^252`. `expand`, where the rules get it from, never gives such a target.
- `check_header` for a chain whose work reaches `2^384`. That would take at least `2^129` blocks.
- `block_work` for the target 0, and `checked_add` for a sum from `2^384` up.
- `template_timestamp`, which is for miners and not a rule, without earlier headers or above the ceiling of `2^40`.

## Assumptions

- **A1. The translator.** Charon and Aeneas translate the Rust to Lean without changing its meaning.
- **A2. The library models.** Aeneas's hand-written Lean versions of the parts of the Rust standard library that the code uses do the same as the real ones. The list is `models` in [`Axioms.lean`](../verification/rules-aeneas/Axioms.lean). One difference is known: in the models a list can fill the address space, but in Rust only half of it. No block comes near that. For the node code this will also cover the library's threads (Constitution §3.2).
- **A3. The compilers.** The compiler of the released programs gives the code the meaning that Charon's compiler gave it, and makes correct machine code. CI compares how both understood the code, but not the machine code.
- **A4. Lean.** Its kernel, the checkers that read the proofs again and its three standard axioms are sound.
- **A5. Memory.** The node does not run out of memory.
- **A6. The hash and signature functions.** SHA3-256, BLAKE3 and the SLH-DSA check are arguments of the rule code. They always return, give the same answer for the same input, and are the published functions (§8(b), tested in `crates/crypto-diff`).
- **A7. The stored data.** The block store gives the rules the right coins, heights, earlier headers and work, and saves the changes that they make.
- **A8. The node.** It uses this version of `crates/core-types` and passes the right arguments to it (see [below](#between-the-node-and-the-rule-code)), and no other code in the program overwrites its memory.

## Rules by method

Each row is a rule of [wave 2](../rfcs/specs/wave2-tier1-consensus.md), in the words of [`valid-block-coverage.md`](./valid-block-coverage.md), with the function whose proof covers it. If a rule needs more than one, "Proved by" has one entry for each, in the same order. A dash would mean that there is no proof.

### `link`

Reads the bytes of a block with `read_block`, and returns the fields of the header that later blocks need.

| Section | Rule | Function | Proved by |
| --- | --- | --- | --- |
| 2.1 | Header fields, order and widths, `version == 1` | `chain_rules::link` | `link_matches` |
| 2.1 | Both header roots match the body, with its transaction count | `chain_rules::link` | `link_matches` |
| 2.1 | The Merkle tree over 1 or more IDs | `chain_rules::link` | `link_matches` |
| 2.2 | `block_id` | `chain_rules::link` | `link_matches` |
| 2.3 | The tag and contents of every hashed byte string | `chain_rules::link` | `link_matches` |
| 2.4 | The scheme byte is `0x01` or `0x02` | `chain_rules::link` | `link_matches` |
| 3.1 | Both roots of genesis match its body | `chain_rules::link` | `link_matches` |
| 3.1 | A height-0 coinbase has no outputs and no witness | `chain_rules::link` | `link_matches` |
| 3.2 | At most `2^40` | `chain_rules::link` | `link_matches` |
| 3.3 | `n_bits` is canonical and its target at most `2^252` | `chain_rules::link` | `link_matches` |
| 4.1 | Output formats and amounts, no coin below 1,000 atoms | `chain_rules::link` | `link_matches` |
| 4.2 | Transaction, witness and block formats, with every count limit | `chain_rules::link` | `link_matches` |
| 4.2 | A coinbase has only `Spendable` outputs | `chain_rules::link` | `link_matches` |
| 4.2 | No witness for a coinbase, one for each input of a spend | `chain_rules::link` | `link_matches` |
| 4.2 | Nothing follows the block | `chain_rules::link` | `link_matches` |
| 4.4 | Only `SingleSig`, and zero branch and form bytes | `chain_rules::link` | `link_matches` |

### `chain_work`

Checks the header against the chain that it extends, and adds up the work. The rules read all earlier headers. The proof also shows that the last eleven, which the node passes, are enough.

| Section | Rule | Function | Proved by |
| --- | --- | --- | --- |
| 1 | Work of a block, total work of a chain, none for genesis | `chain_rules::chain_work` | `chain_work_matches` |
| 2.1 | Header fields, order and widths, `version == 1` | `chain_rules::chain_work` | `chain_work_matches` |
| 2.2 | `pow_hash`, from both hash functions | `chain_rules::chain_work` | `chain_work_matches` |
| 2.3 | The tag and contents of every hashed byte string | `chain_rules::chain_work` | `chain_work_matches` |
| 3.1 | Genesis nonce and `prev_hash` are zero, its ID is the pinned one | `chain_rules::chain_work` | `chain_work_matches` |
| 3.1 | Genesis needs no proof of work | `chain_rules::chain_work` | `chain_work_matches` |
| 3.1 | Every chain starts at the pinned genesis | `chain_rules::chain_work` | `chain_work_matches` |
| 3.1 | Each header names its parent | `chain_rules::chain_work` | `chain_work_matches` |
| 3.2 | Not before the parent, after the median of the last 11 | `chain_rules::chain_work` | `chain_work_matches` |
| 3.2 | At most `2^40` | `chain_rules::chain_work` | `chain_work_matches` |
| 3.3 | `n_bits` is canonical and its target at most `2^252` | `chain_rules::chain_work` | `chain_work_matches` |
| 3.3 | `n_bits` is the difficulty that the parent sets | `chain_rules::chain_work` | `chain_work_matches` |
| 3.3.1 | Every step of the difficulty formula, and its clamp to 1 and `2^252` | `chain_rules::chain_work` | `chain_work_matches` |
| 3.3 | `pow_hash` is at most the target | `chain_rules::chain_work` | `chain_work_matches` |

### `connect`

Reads the bytes again, checks the transactions and moves the coins: `genesis_body_valid` for the genesis block, and `body_weight_valid` and `connect_block` for the others.

| Section | Rule | Function | Proved by |
| --- | --- | --- | --- |
| 2.3 | The tag and contents of every hashed byte string | `chain_rules::connect` | `connect_matches` |
| 3.1 | Genesis holds one coinbase, of height 0 | `chain_rules::connect` | `connect_matches` |
| 4.1 | A burn never becomes a coin | `chain_rules::connect` | `connect_matches` |
| 4.2 | The first transaction, and no other, is a coinbase, of the height after the tip | `chain_rules::connect` | `connect_matches` |
| 4.2 | Spends run in order, each on the coins that the ones before left | `chain_rules::connect` | `connect_matches` |
| 4.2 | No coin is spent twice, in one transaction or in the block | `chain_rules::connect` | `connect_matches` |
| 4.2 | At most one `BurnData` output in a spend | `chain_rules::connect` | `connect_matches` |
| 4.2 | An output is named by its position among all outputs | `chain_rules::connect` | `connect_matches` |
| 4.2 | No created output replaces an unspent one | `chain_rules::connect` | `connect_matches` |
| 4.3 | Input and output totals within the supply cap, and no output from nothing | `chain_rules::connect` | `connect_matches` |
| 4.3 | The coinbase claims at most the subsidy and the fees | `chain_rules::connect` | `connect_matches` |
| 4.3 | `min_spend_height` | `chain_rules::connect` | `connect_matches` |
| 4.3 | Relative locks, and 720 blocks for a coinbase output | `chain_rules::connect` | `connect_matches` |
| 4.4 | The key and scheme match the coin | `chain_rules::connect` | `connect_matches` |
| 4.4 | The signature verifies on the 228-byte message for this network | `chain_rules::connect` | `connect_matches` |
| 4.4 | Only `SingleSig`, and zero branch and form bytes | `chain_rules::connect` | `connect_matches` |
| 4.4.1 | The five digests inside the message | `chain_rules::connect` | `connect_matches` |
| 4.5 | Block weight at most 2,097,152, coinbase included | `chain_rules::connect` | `connect_matches` |
| 4.5 | The weight is of the encoded bytes and of the actual schemes | `chain_rules::connect` | `connect_matches` |
| 5 | Subsidy and scheduled supply | `chain_rules::connect` | `connect_matches` |

### `outworks`

Compares the work of two chains.

| Section | Rule | Function | Proved by |
| --- | --- | --- | --- |
| 1 | The valid chain with the most work wins | `chain_rules::outworks` | `outworks_matches` |

## Between the node and the rule code

The proofs are about `crates/core-types`. These functions in `crates/node` pass the block, the real hash and signature functions, the earlier headers and the coins to it. No proof covers them, only the tests named here. They need a proof before the freeze, and no exception is possible (Constitution §3.2). Only the hash and signature functions themselves and the standard library stay outside.

| File | Functions | Proved by | Tests |
| --- | --- | --- | --- |
| `rules.rs` | `link`, `chain_work`, `connect`, `outworks`, `chain` | — | `every_block_gets_the_answer_of_the_separate_program` in `rules.rs`, `real_signatures_spend_the_coins_of_a_coinbase` in `spending.rs` |
| `rules.rs` | `signatures`, `link_unsigned`, `connect_unsigned`, `signature_places` | — | `returns_to_a_branch_without_signatures`, `a_rebuild_checks_everything_but_the_dropped_signatures` in `reorganization.rs` |
| `spending.rs` | `connect_unsigned` | — | `returns_to_a_branch_without_signatures`, `a_rebuild_checks_everything_but_the_dropped_signatures` in `reorganization.rs` |
| `rules.rs` | `sha3`, `blake3` | — | `hashes_are_the_published_functions` in `rules.rs` |
| `rules.rs` | `signature_valid`, `verify` | — | `a_signature_is_valid_for_one_scheme_key_and_message` in `rules.rs`, `real_signatures` in `spend_vectors.rs` |
| `spending.rs` | `connect`, `env` | — | `real_signatures_spend_the_coins_of_a_coinbase` in `spending.rs` |
| `signatures.rs` | `on_cores`, `help`, `helpers`, `cores`, `is_valid` | — | `a_block_gets_the_same_answer_on_any_number_of_cores` in `spending.rs` |
| `spending.rs` | `take`, `add`, `key` | — | `the_blocks_of_the_specification` in `spend_vectors.rs` |
| `genesis.rs` | `genesis_block`, `open`, `derive`, `text` | — | `the_node_and_the_launch_tool_derive_the_same_blocks`, `a_node_does_not_start_on_a_mismatch` in `genesis.rs` |
| `header_rules.rs` | `chain_work`, `outworks` | — | `headers_get_the_same_answers` in `rules.rs` |
| `spending.rs` | `encode_coin`, `decode_coin` | — | `only_the_bytes_of_a_coin_are_read_as_one`, `a_damaged_coin_is_a_local_failure` in `spend_vectors.rs` |

`header_rules.rs` checks the headers that peers send, before the node asks for their blocks. It cannot make a bad block valid, but with wrong arguments the node would never ask for a good one.

The functions for blocks without signatures are a second way for a block into the active chain, when the node rebuilds its index or returns to a branch. `connect_unsigned` calls the same `chain_rules::connect` with a signature check that always says yes. `link_unsigned` does not call the rule code: it reads the block and compares the transaction root itself, and does not check the witness root. Both are right only if the node really accepted the block before. The store sees to that, because it drops signatures only from blocks of the active chain ([`node-storage.md`](./node-storage.md) sections 2 and 4). A proof of the four methods does not cover this, so it needs its own proof as well.

`genesis.rs` derives the first block from the launch inputs, compares its ID with the expected one and gives both to the rules. With a wrong one, the node would follow another network.

`signatures.rs` checks the signatures of a block on several cores. For this it gives `connect` a check that answers "valid" before the signature has been checked, and refuses the block afterwards if one was invalid. The proofs assume a check that always gives the same answer to the same question. So they apply to the node only with the argument at the top of that file, which no proof covers. The tests at the end of the file try it with checks that end in different orders.

The other functions in these files are for a miner, for waiting payments, for tests, for text to people or for the choice of which headers to download: `new`, `as_str`, `fmt`, `write_hex`, `spend`, `spend_unsigned`, `unmined_header_valid`, `verdict`, `with_test_signatures`, `with_cores`, `threshold`, `height_bound`, `less`.

## The store's decisions

`crates/node/src/chain.rs` decides which questions it asks about a block, what it does with the answers, and which chain the node follows. If it ignored a "not valid", the node would follow an invalid chain, even with all four methods proved. So these decisions need a proof before the freeze too. The Lean definition of the choice is `bestChain` in ValidBlockSpec. That the archive and the index give back what was stored stays an assumption ([`ARCHITECTURE.md` §8](../ARCHITECTURE.md#proof-of-the-rust-rule-code-before-mainnet)). Today the decisions stand in the same functions as the disk access. A proof will probably need them apart.

| Decision | Functions | Proved by | Tests |
| --- | --- | --- | --- |
| Which coins the rules see, and what a block changes | `Coins::ask`, `Coins::get`, `Coins::set` | — | `both_backends_match_the_model_across_random_reorganizations` in `chain.rs`, `the_blocks_of_the_specification` in `spend_vectors.rs` |
| Which earlier blocks, heights and work the rules see | `ancestors`, `tip_ancestors`, `height`, `Ancestors::height`, `Ancestors::parent_work`, `Ancestors::genesis`, `Ancestors::recent`, `chain_end`, `entry`, `number`, `next_number`, `is_active`, `active_block` | — | `rules_see_the_ancestors_on_every_branch_and_after_a_restart` in `chain.rs` |
| Which questions a new block must pass, also when the index is rebuilt, and that a child of an invalid block is refused | `open`, `add_block`, `try_add`, `read_archive`, `insert` | — | `a_network_starts_only_with_its_own_valid_genesis_block`, `every_block_gets_the_answer_of_the_separate_program` in `rules.rs`, `a_late_block_on_an_invalid_branch_is_invalid` in `chain.rs` |
| Which chain is the best | `load_index`, `best`, `prefer_block`, `commit`, `tip` | — | `both_backends_match_the_model_across_random_reorganizations`, `a_preferred_block_wins_a_tie` in `chain.rs` |
| Moving to that chain, also from genesis on when the undo data is gone, and stopping at an invalid block or a damaged index | `activate_best`, `move_towards`, `try_activate_best`, `note_damage`, `set_keep_undo`, `set_coins_per_commit` | — | `both_backends_match_the_model_across_random_reorganizations`, `follows_every_branch_with_little_undo_data`, `a_switch_from_genesis_in_several_commits` in `chain.rs`, `a_reorganized_store_has_the_coins_of_its_branch_alone` in `reorganization.rs` |
| Which blocks become invalid with another one | `mark_invalid`, `first_invalid`, `first_invalid_before` | — | `a_late_block_on_an_invalid_branch_is_invalid`, `the_first_invalid_block` in `chain.rs` |
| Which blocks lose their signatures, and which are then read without them | `drop_signatures`, `link`, `read_block` | — | `returns_to_a_branch_without_signatures`, `a_rebuild_checks_everything_but_the_dropped_signatures` in `reorganization.rs` |

`chain_end` also uses `BlockEntry::link` in `index.rs`, so its proof includes that function.

The other functions in this file only answer questions about what is stored: `active_height`, `index`, `parts`, `block`, `record`, `has_dropped_signatures`, `block_size`, `read_part`. `refused` and `note_refused` only report an invalid chain with more work, and no decision uses them.

## What keeps this page true

- [`rule_functions.py`](../verification/rule_functions.py) lets Charon follow every call from the four methods and compares the result with `rule-functions.txt`. The `Rule Code Proofs` job runs it when the rule code or a proof changes. It fails if a rule function has no proof and is not in the file, or if the file still calls a proved one unproved. It also fails if someone writes a method by hand that the compiler normally derives, such as `eq` or `clone`.
- [`test_rust_rule_coverage.py`](../scripts/test_rust_rule_coverage.py) runs on every pull request. It fails if a row names a function, definition, statement, test or job that does not exist, if a statement of `Axioms.lean` has no row, if a row calls a function proved that is not, if a rule of `valid-block-coverage.md` is missing, or if the node calls other functions of `chain_rules` than the four. For the node code it also fails if a function has no place on this page. It accepts only a dash in "Proved by" there, until `Axioms.lean` can have a statement for a function of the node.
- The unproved functions may only get fewer. A pull request that adds one must give a reason after its name in `rule-functions.txt`, or the same test fails.

None of these files is locked. The statements are, with the list of what the job must prove, so a change here cannot make the job accept less.

### After a new proof or a change to the rule code

1. With the tools from [`install.sh`](../verification/rules-aeneas/install.sh), run `python3 verification/rule_functions.py --bless`. It takes a few seconds.
2. Add the new statement above, and put its theorem in place of the dashes. The test names each cell that is wrong.
