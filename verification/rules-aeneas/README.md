# Proofs about the rule code

The state of [Proofs of the Rust rule code](../../docs/roadmap.md#proofs-of-the-rust-rule-code): all six steps are done.

[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust in `crates/core-types` to Lean. The proofs then show that, for every input, each translated function returns (no panic, no overflow, no endless loop, apart from running out of memory) and gives the value the rules define:

| Rust | Equal to | Theorem |
| --- | --- | --- |
| `scheduled_supply_after` and `subsidy_at_height` in `emission.rs` | `scheduledSupplyAfter` and `subsidyAtHeight` in `EmissionSpec.lean`, for every `u64` height | `scheduled_supply_matches`, `subsidy_matches` |
| `timestamp_valid` in `timestamps.rs` | `timestampValid` in `AsertSpec.lean`: the parent, median and ceiling rules | `timestamp_valid_matches` |
| `template_timestamp` in `timestamps.rs` | `templateTimestamp` in `AsertSpec.lean`. `None` only without ancestors or above the ceiling | `template_timestamp_matches` |
| `block_work` in `chainwork.rs` | `blockWork` in `ChainSpec.lean`. `None` only for the target 0, which no header can have | `block_work_matches` |
| `ChainWork::checked_add` in `chainwork.rs` | Addition of natural numbers. `None` only from `2^384` up | `add_work_matches` |
| The order of `ChainWork` in `chainwork.rs` | The order of natural numbers | `compare_work_matches`, `partial_compare_work_matches` |
| `U256::div_rem` in `u256.rs` | Division of natural numbers. `None` only for a zero divisor | `div_rem_matches` |
| `U256::mul_wide` in `u256.rs` | Multiplication of natural numbers, with all 512 bits of the result | `mul_wide_matches` |
| `asert_next_target` in `asert.rs` | `asertNextTarget` in `AsertSpec.lean`, for every height and time. `None` only for an anchor outside the target range | `next_target_matches` |
| `Wire::read` for `BlockHeader` in `codec.rs` | `headerCodec` in `CodecSpec.lean`: accepts the same bytes. When it accepts, it reads the same fields and leaves the same bytes unread | `header_read_matches` |
| `domain_merkle_root` in `merkle.rs` | `root` in `DomainMerkleSpec.lean` | `merkle_root_matches` |
| `verify_domain_merkle_proof` in `merkle.rs` | `verify` in `DomainMerkleSpec.lean`, for every proof, index and leaf count | `verify_proof_matches` |
| `read_block` in `block.rs` | `blockCodec` in `CodecSpec.lean`: accepts exactly the encodings of at most `W_MAX` bytes whose header commits to the transactions and witnesses, and returns that block | `read_block_matches` |
| `Block::write` in `codec.rs`, which writes the bytes for `Wire::encode` | The encoder of `blockCodec` | `write_block_matches` |
| `block_id`, `txid` and `wtxid` in `codec.rs` | `blockId`, `txid` and `wtxid` in `CodecSpec.lean` | `block_id_matches`, `txid_matches`, `wtxid_matches` |
| `pow_hash` in `block.rs` | `powHash` in `CodecSpec.lean` | `pow_hash_matches` |
| `tx_merkle_root` and `witness_commitment_root` in `codec.rs` | `txMerkleRoot` and `witnessCommitmentRoot` in `CodecSpec.lean`. An error only for no identifiers or more than 4,096 | `tx_root_matches`, `witness_root_matches` |
| `single_sig_locking_digest`, `SpendDigests::compute` and `SighashPreimage::message` in `codec.rs` | `singleSigLockingDigest`, `spendDigests` and the hash of the sighash preimage in `CodecSpec.lean` | `locking_digest_matches`, `spend_digests_matches`, `sighash_matches` |
| `check_unmined_header` in `block.rs` | The parent's identifier, then `timestampValid` and `nBitsValid` in `AsertSpec.lean`. It returns the first rule that fails | `check_unmined_matches` |
| `check_header` in `block.rs` | The same, then `powValid` in `ChainSpec.lean`, then the chain work that `blockWork` adds up | `check_header_matches` |
| `genesis_header_valid` and `genesis_body_valid` in `block.rs` | The rules in `validGenesis` in `ValidBlockSpec.lean` for the header and for the transactions | `genesis_header_matches`, `genesis_body_matches` |
| `body_weight_valid` in `block.rs`, with `weight.rs` | `weightValid` in `WeightSpec.lean`, over the length of each transaction's encoding, for every surcharge | `body_weight_matches` |
| `apply_spend` in `spend.rs` | `applySpend` in `SpendSpec.lean`: accepts the same transactions after the coinbase, with the same fee and the same unspent outputs afterwards | `apply_spend_matches` |
| `connect_block` in `spend.rs` | `connectBlock` in `SpendSpec.lean`, the same for all transactions of a block, for at most 4,096 of them | `connect_block_matches` |
| `link` in `chain_rules.rs` | The answer of `read_block`, with `blockId` and the other header fields that later blocks need | `link_matches` |
| `chain_work` in `chain_rules.rs` | The rules for a header after a chain of earlier headers, or for the genesis header, and `tipWork` of the new chain in `ChainSpec.lean` | `chain_work_matches` |
| `unmined_header_valid` in `chain_rules.rs` | The same rules without the proof of work | `unmined_header_matches` |
| `outworks` in `chain_rules.rs` | `outworks` in `ChainSpec.lean`, given the work of both chains | `outworks_matches` |
| `connect` in `chain_rules.rs` | On the bytes of a block: the genesis body at height 0, otherwise `weightValid` and then `connectBlock` | `connect_matches` |
| `link`, `chain_work` and `connect` together, on the same bytes | `validBlock` and `validGenesis` in `ValidBlockSpec.lean`: all three accept a block exactly when the locked definition does, and give its new header, chain work and unspent outputs | `whole_block_matches` |
| `expand` and `compress` in `asert.rs`, which the header reader uses | `expand`, `canonicalNBits` and `compress` in `CodecSpec.lean` | `expand_matches`, `compress_matches` |

Every row is checked by the `Rule Code Proofs` job and holds for every input. The rows that take a hash function hold for any function that always returns and gives the same answer for the same input. `merkle_root_matches` assumes the same of the conversion of a leaf to bytes, and `write_block_matches` assumes that the bytes fit in memory. The rows for spending, `connect` and the whole block also take the signature check and the set of unspent outputs. They hold for any check that always returns and gives the same answer for the same input, and for any set whose operations do what `IsCoins` in `RustSpec.lean` says or report an error. The rows for `chain_work`, `unmined_header_valid` and the whole block hold if the caller describes the chain as `IsChain` there says. All rows rest on the translation tools, as listed [below](#what-this-does-not-show).

Read [`RulesAeneas/RustSpec.lean`](./RulesAeneas/RustSpec.lean) for exactly what is claimed. It adds no rule. It says that the Rust follows the rules in the locked specs, so it is evidence and not part of the frozen specification (`consensus_spec_files`). The translation adds no axioms, and the proofs use only `propext`, `Classical.choice` and `Quot.sound`. They found no bug in the Rust.

## What guards it

- The `Rule Code Proofs` job ([`rules-aeneas.yml`](../../.github/workflows/rules-aeneas.yml)) runs `check.sh` on every pull request and merge queue entry that changes `crates/core-types`, `lean/`, `verification/` or the build settings. It fails if `Generated.lean` is not what the Rust translates to, or if a proof fails. On other pull requests it finishes in seconds. That includes a new crate or a new version of a dependency, because `check.sh` refuses any dependency of the `core-types` library. On all of them it refuses a file name that is another file on macOS or Windows, such as `EMISSION.rs` next to `emission.rs`, because users there could then build a file that Charon never read.
- `RustSpec.lean`, `Axioms.lean`, `check.sh`, `install.sh` and the Lake files are G1-locked. `RustSpec.lean` holds the statements and every definition they use, so none of them can be weakened without a maintainer's approval. The proofs and `Generated.lean` are not locked, because the job checks them.
- `Axioms.lean` checks that each statement is a condition applied to the translated function, and that users get this function at the path in the claim. Then it writes down what has to be proved: each statement, and for each condition that some function fails it (`Refutations.lean`), so that no condition is empty.
- A Lean file can run any code while it is built. So `check.sh` first builds the statements, from locked files and `Generated.lean` alone. It then builds the proofs in a sandbox, where they can change no other file, and takes only a text with the proofs out of it. `lake comparator`, a part of Lean, compares this text with what has to be proved: the same theorems, the same meaning of every definition that they use, and no `sorry` or other axiom. A theorem without a proof that nothing here depends on is not refused. Lean's kernel and five other checkers then check every proof in it. Gate G2 also builds the proofs under `lean/` in a sandbox and gives them to these checkers.
- `Axioms.lean` has the list of all library definitions that the translation may use (`models`). Aeneas wrote these models by hand and nobody has proved them right, so a new one needs a comparison with the Rust standard library and a maintainer's approval.
- `Axioms.lean` also checks that Lean reads the translation as Aeneas means it. Aeneas writes the names of the Rust as they are, so with a Rust function `emission::ok`, Lean would read every `ok` in `emission.rs` as that function. `check.sh` therefore translates the Rust a second time, with every name replaced by one that means nothing, such as `item7x`. Lean must read both translations as the same declarations, apart from the names. If it reports a function that it misreads, rename the function, variable or field in the Rust.
- `check.sh` first refuses what could make the job prove something else, because most of these files are not locked:
  - Build settings that can give users other code: a `.cargo` folder or toolchain file anywhere in the repository, a workspace other than the one at the top, and in `core-types` anything but the library (a program, a build script, a dependency, `package.metadata`) and a source file outside `src`. In [`release-toolchain.env`](../../scripts/release-toolchain.env) it allows only comments and three plain values. The release script reads that file with the same few lines of code and never runs it, so it cannot tell the two different things.
  - Code that means something else in another build. The compiler works out names, array lengths and `const` blocks before Charon reads the code, so the translation shows only the answer of one compiler for one system. `check.sh` therefore translates for the system of the released programs and for 32-bit PowerPC, which differs from it in the size of `usize`, the order of bytes and the atomics, and refuses a difference. It also refuses a difference between how Charon's compiler and the one of the released programs understood `core-types`. Both print every function with the full name of everything that it uses, the types of its variables and all constants. This text leaves out code that never runs, which can still decide a type, so `check.sh` refuses such code. It also refuses a type with a name such as `u64`, and a call that a later Rust could give to a new method of the standard library, where the compiler warns about it.
  - Code that asks how it is compiled, because a third system could give another answer than these two. The source may name nothing from the standard library except `core::cmp::Ordering` and, for Kani, `AtomicU64`. It may not use the few words that Rust also knows without a path, such as `size_of`, `file!`, `env!` and `to_ne_bytes`, nor `debug_assert!`, nor `cfg` except in `#[cfg(test)]` and `#[cfg(kani)]`. A macro could take a word from where it is allowed, so the compiler lists what every macro reads and writes, and none of these words may be in it.
  - What the translation leaves out: every attribute but the few that change nothing (such as `#[derive(Clone)]` and `#[inline]`), `Drop` and `unsafe`. For example, a function with `#[no_mangle]` and the name `bcmp` would replace the comparison of arrays in the finished program.
  - A trait of the standard library that is implemented by hand, except `Ord` and `PartialOrd`. Aeneas's models fit only the ordinary ones: in Lean `vec![x; 3]` clones `x` three times, and in Rust two times.
  - A statement that imports an unlocked file other than `Generated.lean`, because the statements are built outside the sandbox.
  - A string or a `char` in the translated Rust, and a name with other characters than letters, digits and `_`. Aeneas writes them as they are, so a string could go on as Lean code, and `impl X<'/', '-'>` would start a comment.
  - A symbolic link in `crates/core-types`, `lean/` or this folder, or in place of `release-toolchain.env`, because the job is skipped when only the target of a link changes.

  [`test_rules_aeneas_check.py`](../../scripts/test_rules_aeneas_check.py) plants each of these and expects a refusal.

### What it promises, and what it leaves to people

If a pull request changes one of the functions in the table so that it gives another result than the rules in the released programs, the job must fail by itself. The same goes for a change to anything that these functions use, to the build settings or to a proof. So where it can, the job names what is allowed and refuses the rest. Two lists name what is forbidden instead: the words that Rust knows without a path, and five warnings of the compiler that the comparison of the two compilers needs.

It cannot promise more than its tools. Four things are left to people:

- **The label.** The job takes the locked files as given: the statements, `models`, what `check.sh` allows, and the pinned tools. A mistake there makes the job pass wrongly, so a change to them needs a maintainer's approval.
- **The reviews.** Someone who knows a mistake in Charon, in Aeneas, in a compiler or in a listed model could write Rust that runs into it on purpose. The same goes for Rust written on purpose so that two compilers read it differently and still print the same text. The lists leave little room for that, but they cannot rule it out. Reviewers should still read the Rust, and ask why a rule needs an unusual way to write something.
- **The release script.** [`repro_build.sh`](../../scripts/repro_build.sh) builds the released programs, and it also runs the build scripts and macros of the libraries that they use. The job does not check what these do, so nothing here would notice a script that changes the source or the compiler first. The script and its settings are locked for that reason, so a change needs a maintainer's approval. The libraries are not: they are pinned in `Cargo.lock`.
- **Other builds.** The comparison covers the compiler and the system of the released programs. Someone who builds with another version of Rust, or for another system, relies on that compiler to give the code the same meaning.

The job compiles Mathlib and Aeneas each time. A cache would save about 15 minutes, but the proofs would then rest on files that an earlier run left behind. The package is outside `lean/` because Gate G2 builds everything there on every pull request, and nothing under `lean/` may import it, so the locked specs stay free of Mathlib.

## Run it

On x86_64 Linux, with bubblewrap (`sudo apt-get install bubblewrap`). Ubuntu 24.04 blocks its sandbox by default, and 26.04 does not.

```bash
./install.sh /tmp/rules-tools      # pinned tools, about 5 GB with the Rust nightly
export PATH=/tmp/rules-tools/bin:$PATH
./check.sh
```

The first run compiles the parts of Mathlib that Aeneas needs: 12 to 18 minutes on 4 cores, longer if they are busy. Later runs take two to three minutes.

After any change to the translated Rust, including comments that move lines, run `./check.sh --bless` and commit the new `Generated.lean`. Never edit that file by hand. If a proof then fails, the Rust may be wrong, or only written differently.

A new `RUST_VERSION` for the released programs can make the comparison of the two compilers fail on code that did not change, because a compiler can write the same code down in another way. Then pin a newer Charon in `install.sh`, or add an exception to `check.sh`. Both files are locked. A proof can use the parts of Mathlib that Aeneas uses. For another part, add it to the first build in `check.sh`.

## What this does not show

- The kind of error is compared only for `check_unmined_header` and `check_header`. For the other functions the proofs say that a bad header or block is refused, not which error comes back, or how much was read by then.
- These functions have no proof, because no rule calls them: `BoundedVec::new`, `Coinbase::miner_tag`, reading a `SighashPreimage` or a `SpendDigests` from bytes, the builder `domain_merkle_proof`, `compute_root` with the older 64-bit prototype around it, and `block_wire_bytes` in `weight.rs`. `BoundedVec::new` matters most, because the wallet, the pool and the node build the lists of transactions and blocks with it. Only tests cover it. A list that is read from bytes comes from `BoundedVec::read`, which is proved.
- The hash functions and the signature check are arguments here. That the node passes SHA3-256, BLAKE3 and the verification of SLH-DSA, and passes the same functions everywhere, is not shown.
- The set of unspent outputs is an argument too. That the node's database behaves as `IsCoins` says is not shown. `Refutations.lean` has a set that does, so the assumption can be met.
- After a refused block the set may hold some of its changes, and nothing is proved about it. The caller must drop it.
- `connect_block` checks no header, root or weight, and `connect` checks no header or root. `whole_block_matches` therefore holds only if the node gives the same bytes to `link`, `chain_work` and `connect`, and accepts a block only if all three do. That it does is not shown.
- The functions of `chain_rules.rs` take the chain as the caller describes it: the height, the work, the genesis block and the last eleven blocks. `IsChain` in `RustSpec.lean` says what that description must be. That the node gives the right one is not shown.
- `domain_merkle_root` is proved for any hash function and any leaf type whose calls always return, and give the same answer for the same input. A Rust closure that counts its calls does not have to. It answers `None` for no leaves, and for more leaves than half the address space, where the specification still has a root. A block has at most 4,096 transactions.
- "No panic" leaves out running out of memory. A `Vec` in the translation can hold more than a real one, which `domain_merkle_root` would reach only above 2^57 leaves.
- Charon reads the code with the nightly compiler pinned in `install.sh`. The job compares how that compiler and the one of the released programs understood the code, but not the machine code that they make of it. The vector tests run in debug and release and cover part of that gap.
- The proofs trust Charon, Aeneas, the compilers, and Aeneas's Lean models of the standard library: integers with `checked_sub` and the other checked operations, slices, `Vec`, `split_at`, `copy_from_slice`, `chunks_exact`, `leading_zeros`, the byte conversions, ranges and the iterators over them, `?` on a `Result`, and the default comparisons. The full list is `models` in `Axioms.lean`.
- The proofs are about `core-types` alone. Nothing here checks that the node uses this crate, and unsafe code in another crate of the node could still replace or overwrite parts of it.
- It does not admit this code to consensus use (`ARCHITECTURE.md` §8(a)).

For the code of steps 1 to 4, Kani checks most of the same functions without Charon, Aeneas or Lean: `div_step_is_exact`, `header_read_takes_each_field_from_its_bytes`, `checked_add_is_exact`, `order_is_numeric`, `timestamp_valid_is_the_three_rules` for at most 64 ancestors, and `domain_root_is_the_padded_tree` for one to four leaves. Its harnesses for `asert_next_target` cover the range of the result, a parent on schedule, whole half-lives and ten times in between. For steps 5 and 6 it checks only that `verify_domain_merkle_proof` refuses some wrong proofs. There the second check is the tests: the vectors, and the random blocks that Rust and Lean both judge.

## Do the proofs notice a wrong rule?

In step 2, fifteen faults were put into the Rust one at a time, then translated again. The proofs stopped compiling for every one, and still compiled for a change that only moved lines. For three of them (`shl` losing the carry, padding hashed as a leaf, last leaf repeated) the first error was only a missing name or a changed signature. A [separate review session](https://github.com/continuon-org/core/pull/594#pullrequestreview-6494717629), also Claude, then ran all fifteen faulty versions against the locked rules and found, for each one, an input that gives a different answer.

Steps 3 and 4 added 29 faults. The proofs failed for every one, and so did the tests in `crates/core-types`. After the last change to `asert_next_target`, fourteen faults were planted there again, four of them new. The proofs and the tests failed for all fourteen.

Step 5 added 41 more. The proofs failed for every one, and the tests missed one: `SpendDigests::compute` accepted more spent outputs than inputs. The test `signed_messages` now covers that.

The first part of step 6 added another 33. The proofs failed for every one, and so did the tests.

Spending added 39. The proofs failed for every one, and the tests missed two: `apply_spend` accepted a coinbase, and an input created above the current height. The test `one_transaction` now covers both.

`chain_rules.rs` added 21. The proofs failed for every one, and so did the tests.

| Part | Faults |
| --- | --- |
| `div_rem` | Skips the last bit, reads the wrong bit, `shl` loses the carry |
| `expand`, `compress` | Refuses the largest target, refuses exponent 32, moves the threshold for the sign bit |
| `BlockHeader::read` | Swaps two fields, refuses the last valid timestamp, accepts one version only, refuses input that ends exactly at the header |
| Blocks in `codec.rs` | A count accepted in a longer form, 253 written as one byte, bytes after the block accepted, the longest list refused, a list with too few entries accepted, amount zero accepted, largest burn refused, a genesis coinbase with outputs accepted, a coinbase with a burn accepted, wrong output tag, third signature scheme accepted, fewer witnesses than inputs accepted, outputs written before inputs |
| Identifiers and messages in `codec.rs` | `txid` with the tag of `wtxid`, witness left out of `wtxid`, count left out of a root, witness root with the tag of the other root, 4,096 identifiers refused, scheme left out of a locking digest, wrong data for the amounts and the ages, too many spent outputs accepted, fee and total in the wrong order, tag of the message hashed twice, `block_id` and `pow_outer` with each other's tag |
| `pow_hash` | Wrong tag for either hash, nonce or parent identifier in or out of the hashed header, nonce and hashed header swapped, nonce left out, wrong field as the nonce, wrong bytes in the inner hash |
| `read_block` | Largest block refused, witness root unchecked, witness root over the wrong identifiers |
| `check_unmined_header`, `check_header` | Height 0 accepted, a missing timestamp accepted, parent or timestamp unchecked, wrong timestamp taken as the parent's, height or time since genesis off, a smaller `n_bits` accepted, no expected `n_bits` accepted, the rules before mining skipped, two rules swapped, block identifier used as the proof of work, digest equal to the target refused, invalid target accepted, outer hash left out, work not added |
| Genesis | Nonce, `prev_hash` or identifier unchecked, a second transaction accepted, height 1 accepted |
| `body_weight_valid` | One scheme taken for the other, burns counted as spendable, witness left out of the length, largest weight refused, limit or output weight off by one, overflow accepted, wrong header length, 253 counted as one byte, surcharges swapped or counted once, framing left out |
| `apply_spend` | Wait of a coinbase output one block too long, a day of 719 blocks, age ignored or off by one, input from a later block accepted, missing input skipped, cap on the inputs ignored or off by one, outputs above inputs accepted, total and fee swapped, key or signature unchecked, key hashed with the other scheme, only the first signature checked, wrong input index or scheme in the message, minimum height ignored or off by one, coinbase accepted, output of a spend that has to wait, total returned as the fee |
| New outputs | Two burns accepted, burns left out of the sum or not counted, output index skips the burn, an existing output overwritten, a disk error taken as an invalid block or ignored |
| `coinbase_wait` | Three months one block longer, a locked part rounded up, the whole subsidy locked, the end of a part counted into it, two waits swapped, subsidy of the next height, outputs before not counted |
| `connect_block` | An output spent twice, only the last fee counted, fees not paid out, height 0 accepted, wrong height in the coinbase accepted, subsidy of the next height, coinbase that takes exactly the limit refused, coinbase outputs without a wait, first spend skipped |
| `chain_rules.rs` | Identifier not taken from the header, wrong field as the parent, earlier blocks in the wrong order, parent or genesis time taken from the wrong block, height off by one, first header unchecked or not compared with the pinned identifier, work not added, bad header or missing proof of work accepted, answer without mining reversed, equal work wins, order of work reversed, wrong height for the genesis rule, weight unchecked, surcharge ignored in the weight, block with a wrong root linked, refused block or unreadable bytes accepted, wrong height for spending |
| `verify_domain_merkle_proof` | Index one past the last leaf, short proof accepted, siblings on the wrong side, index not shifted |
| `domain_merkle_root` | Wrong node tag, children in the wrong order, padding hashed as a leaf, one level too many, last leaf repeated instead of padding |
| `timestamp_valid`, `template_timestamp` | Median of 10 blocks, equal to the median allowed, equal to the parent refused, last second refused, ceiling of `2^41`, template ignores the parent, template takes the oldest ancestor as the parent |
| `block_work`, `ChainWork` | No work at the easiest target, one too little, two limbs swapped or one dropped in the sum, carry lost, lowest limb compared first, order reversed |
| `U256::mul_wide` | Last carry dropped, halves swapped, wrong column |
| `asert_next_target` | Sign of the drift, too few half-lives added to a negative drift or taken off again, remainder one too large, wrong coefficient or rounding in the cubic, wrong bits joined after the product, wrong shift, shift capped too early in either direction, no saturation, largest anchor refused, anchor 0 accepted, no upper clamp |

A proof can also fail when the code is right but written differently, so a failure is a reason to look, not a verdict. Two more changes to `asert_next_target` showed this: the quadratic coefficient of the cubic one larger, and one added before the division that gives `frac`. Both leave every result the same, and the proofs failed for both.

## What resisted

Nothing was left unproved. These parts cost extra:

- **The translator, not the proofs, forced the Rust changes.** It has no model for `?` on an `Option`, `Iterator::position`, `map` with `collect`, `checked_shl`, `split_at_checked`, `split_first_chunk`, `try_fold`, `div_euclid`, `rem_euclid` or `try_from` between integers. It also stops on `?` in a function that is generic over the type it returns, on `contains` of an inclusive range, on `all` over an iterator, on `vec![…]` with elements, and on a local variable named like its own module. Closures passed as `Fn` arguments work. Its model of `%` on signed numbers is wrong: `i128::MIN % -1` panics in Rust and gives 0 there, so `models` leaves it out. About thirty small rewrites removed all of these. None changes a result.
- **What suits the translator can be too hard for Kani.** An earlier version of `asert_next_target` took the remainder by a subtraction. The Kani harness for every input then needed more than its five minutes instead of about one. After a change to rule code, also run the Kani harnesses of `core-types` (job G3b in `ci-gates.yml`).
- **Shifts with a carry took the most proof**, more than the division. `shl` and `shr` share a loop shape but not a proof, because one runs up and the other down.
- **The library has gaps**: no lemma for a reversed range, for comparing arrays, or for the numeric value of bytes. They are in `DivRem.lean` and `BytesMath.lean` for the next proofs.
- **The codec was many small proofs, not a hard one.** Each of its types needs one lemma for reading and one for writing. Lists needed one general proof each way, for any element type.

One limit remains, though nothing here met it: the translator does not support `return` inside a nested loop.

Two habits keep further proofs cheap: write rule code without the constructs listed above, and prove each function in the pull request that adds it.

## Credit

@georgeonweb3 worked out this approach in #113 for the old emission schedule: pinned versions of the tools, scripts and a workflow that translate the code and compare the result, and a first draft of the proofs. The Aeneas release, Rust nightly and Lean version used here are the ones pinned there. The proofs and scripts here were written later.
