# Proof of the Aegis spending limits

The Aegis app decides whether a payment stays inside the owner's limits in [`limits.rs`](../../crates/aegis-check/src/limits.rs). This package proves that this Rust code follows the locked rules in [`RulesSpec.lean`](../../lean/aegis-checker/AegisChecker/RulesSpec.lean). It is the first piece of the proof of the shipped Aegis core, and most of that core is still tested, not proved.

[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust to Lean. The proofs then show that, for every input that meets the conditions below, each function returns (no panic, no overflow, no endless loop, apart from running out of memory) and gives what the rules define:

| Rust | Equal to | Conditions | Theorem |
| --- | --- | --- | --- |
| `broken_limits`: the per-payment, 24-hour and 30-day limits of the wallet, with the timed hold | `debitCapFindings`, the same findings with the same totals in the same order | The payment is not a transfer to the owner alone, and takes at most 21 million BTC out of the wallet | `broken_limits_matches` |
| `window_total`: what earlier approvals still count | `windowTotal`, for a window of any length | None | `window_total_matches` |
| `payee_window_total`: what earlier approvals paid to one payee | `payeeWindowTotal` | The caller's function picks the outputs that the rule picks. The history lists fewer than 2^64 paid outputs | `payee_window_total_matches` |
| `waived`: whether a hold of 24 hours covers a limit | `waived`, for every limit | The caller gives what the limit is now, and a function that tells it from the others | `waived_matches` |

The first row needs no trust in the caller about names or holds: the three wallet-wide limits, the clocks, the voided approvals and the hold are all inside the proof.

[`LimitsSpec.lean`](./AegisAeneas/LimitsSpec.lean) has the exact claims. The translation adds no axioms, and the proofs use only `propext`, `Classical.choice` and `Quot.sound`. They found no bug in the Rust.

## What this does not show

- **Who is paid and how much.** `rules.rs` works out the debit, which outputs are change, whether a transfer goes to the owner alone, and what this payment pays to a payee. It also turns the result into findings and the findings into a decision. All of that is tested against the Lean vectors, not proved.
- **The limits of one payee are only partly proved.** The proof covers the total of earlier approvals and the hold. It does not cover the comparison of names and addresses, `cap_limit` (the lowest limit under a name), or the comparison of the total with the payee's limit (`payee_cap_findings`). Nor does it cover the fee limit.
- **Where the numbers come from.** The approvals, clocks, limits and hold record come from `state.rs`, `timer.rs`, the app's saved files and its screens. If an approval is missing from the history, the proof is about the history without it. [`promises.md`](../../aegis/promises.md) lists what is known about those parts.
- **The machine code in the app.** Charon reads the code as its own compiler, a nightly for x86-64, understands it. The app is built for ARM64 with another version. The proofs trust Charon, Aeneas, the compilers and Aeneas's Lean models of the standard library: integers, slices, `Vec` and the iterator over a slice.
- **Whether the rules are the right ones.** The theorems compare the code with the locked rules. If a rule is wrong, the code is wrong in the same way.

The check here is simpler than the one for the consensus code in [`rules-aeneas`](../rules-aeneas/README.md#what-guards-it), because `aegis-check` uses other libraries and is a verifier, not a consensus rule. It does not compare two compilers, does not refuse every attribute or name that could mislead a reader, and builds the proofs without a sandbox. It catches mistakes. Against Rust or Lean written on purpose to fool it, the reviews are still needed.

## What guards it

The `Aegis Limits Proof` job ([`aegis-aeneas.yml`](../../.github/workflows/aegis-aeneas.yml)) runs `check.sh` on every pull request that changes `crates/aegis-check`, `lean/aegis-checker`, this folder or the pinned tools. It fails if `Generated.lean` is not what the Rust translates to, or if a proof fails. The statements, `Axioms.lean`, `check.sh` and the Lake files are G1-locked. The proofs and `Generated.lean` are not, because the job checks them.

## Does it notice mistakes?

We planted 18 mistakes in the Rust, one at a time: windows of the wrong length, `<` for `<=`, the later clock instead of the earlier one, voided approvals or this same payment counted, limits mixed up, and parts of the hold's conditions left out. The proofs refused all 18 and accepted the unchanged code. The crate's own tests noticed 16. They missed a hold record for one limit that covers every other limit too, and earlier approvals cut to 32 bits, which first matters above about 43 BTC. `limits.rs` now has a test for each. The proof takes the caller's function as given, so that function needs a test of its own: `a_hold_for_other_limits_covers_no_payee_limit` in `lean_vectors.rs` checks the one that tells a payee's limits apart.

## Run it

It uses the tools and the library versions of [`rules-aeneas`](../rules-aeneas/README.md). On x86_64 Linux:

```bash
../rules-aeneas/install.sh /tmp/rules-tools
export PATH=/tmp/rules-tools/bin:$PATH
./check.sh
```

The first run compiles Mathlib and Aeneas, 20 to 30 minutes on 4 cores. Later runs take about a minute. After any change to `limits.rs`, or to a type or function that it uses in `rules.rs` or `time.rs`, run `./check.sh --bless` and commit the new `Generated.lean`. A comment that moves lines counts, because the translation has line numbers. If a proof then fails, the Rust may be wrong, or only written differently.

## What had to change in the Rust

The code could not be translated as it was. Aeneas has no model for `filter`, `map`, `sum` and `any` on iterators, for function pointers, or for comparing two strings. So this part of `rules.rs` moved to `limits.rs`, where the sums are loops. Whatever depends on a payee's name reaches it as a function. In `Context` the field `rules` moved to the end, because Lean reads `rules.…` in the types after it as that field. No result changes, and the public API is the same.

The rest of `rules.rs` needs more of the same. Two things stand in the way of proving `check` as a whole:

- **Names are strings.** Either Aeneas gets a model for comparing strings, or the rules compare names as bytes.
- **Maps.** The checker looks up addresses in a `BTreeMap`, for speed. Aeneas has no model for it, so it needs one, or a sorted list with a proof.
