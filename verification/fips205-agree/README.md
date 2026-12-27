# Two texts of FIPS 205 that agree

[`crates/slh-verify`](../../crates/slh-verify/src/lib.rs) is proved to follow [our Lean text of FIPS 205](../slh-verify-aeneas/SlhVerifyAeneas/Fips205.lean). If that text misreads the standard, so does the proof. [rust-pq](https://github.com/danrobinson/rust-pq) has its own Lean text for its own proved verifier. This package proves that the two always give the same verdict.

For every message, signature, context and public key, of any length:

| Parameter set | Theorem |
| --- | --- |
| `SLH-DSA-SHA2-128s` | `sha2_agree` |
| `SLH-DSA-SHAKE-128s` | `shake_agree` |

Both are about Algorithm 24, `slh_verify`, and so about everything it uses: the parameters of Table 2, addresses, the hash functions of §11, WOTS+, XMSS, the hypertree and FORS. The texts are built differently. Ours keeps an address as 32 bytes and changes it in place, theirs is a record that is written out for each hash. Theirs covers all twelve parameter sets, ours these two.

To know what is claimed, read [`Statements.lean`](./Fips205Agree/Statements.lean). The proofs use only `propext`, `Classical.choice` and `Quot.sound`.

## Run it

It needs the Lean release in `lean-toolchain` and no Mathlib, and takes about 20 seconds:

```bash
./check.sh
```

It reads `Fips205.lean` from `../slh-verify-aeneas`, so there is no second copy that could fall behind.

## What this does not show

- **That either text matches NIST's PDF.** Both could contain the same mistake. No person has compared ours with the PDF.
- **That the two readings are independent.** Our text was written by Claude. The history of rust-pq's file names Claude as a co-author. Two texts from one family of models can share a misreading, so this counts for less than two people who agree. NIST's test signatures are a separate check.
- **Anything about SHA-256 or SHAKE256.** Our text takes them as arguments, and the theorems put rust-pq's definitions there.
- **Signing, or any other parameter set.**
- **That rust-pq's Rust is correct.** Its proofs were not run here. Only the four files in [`rust-pq`](./rust-pq/README.md) are used.
- **No CI job runs this.** It should join the job of `slh-verify-aeneas`. Until then, run `check.sh` after a change to `Fips205.lean`. These files are not under the G1 lock.

## Does the proof notice a mistake?

Sixteen mistakes were put into the texts one at a time. Each text still compiled, and the proof failed for each:

- Ours: the checksum shift, the FORS leaf index off by one, the height in a tree address, left and right swapped, the layer address, the length of the context, its limit of 255 bytes, a byte of the compressed address, the last byte of the root not compared
- Theirs: no check of the signature's length, a chain one step short, a wrong address type, the 12-byte tree field, the leaf index one bit short, the root left out of `H_msg`, the address left out of `T_l` for SHAKE

A change to rust-pq's signing, which the theorems do not cover, left the proof intact. A failed proof is a reason to look, not a verdict: some of these stopped with a timeout, and a harmless rewrite can stop it too.

Both texts were also run, with rust-pq's hash functions, on the 24 NIST and one-check vectors of `crates/crypto-diff` that use the pure variant and a context of at most 255 bytes. All verdicts were right, 14 valid and 10 invalid.
