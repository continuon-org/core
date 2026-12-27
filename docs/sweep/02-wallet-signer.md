# Claims under review: wallet signer

This document states what existing code on main is meant to guarantee. It changes no code. It is only right if every claim below holds, so a claim that the code breaks is a defect of the change, and its anchor is the line of code that breaks it.

**Question:** Can a signing request make the signer sign something that it did not show?

## Claims

1. For every byte string given as a request, `pqr-wallet sign` either refuses it or shows every payment, burn, the change, the fee and the true total before it signs.
2. The bytes that are signed commit to exactly what was shown: the same outputs, amounts, inputs, genesis and lock height.
3. An output is shown as change only if this wallet's own change key up to index 9,999 can spend it.
4. No request makes the signer panic, overflow, take unbounded memory, or print terminal control characters that hide a line.
5. Two different signatures of one key and message are never released after a computing error.

## Code that has to keep them

- `crates/wallet/src/request.rs`
- `crates/wallet/src/cli.rs`
- `crates/wallet/src/keys.rs`
- `crates/wallet/src/text.rs`
- `crates/core-types/src/codec.rs`
- `crates/core-types/src/spend.rs`
- `crates/wallet/tests/signing.rs`
- `crates/wallet/tests/cli.rs`

## Already known

These limits are documented and are no exception to report again: docs/wallet-format.md section 4.
