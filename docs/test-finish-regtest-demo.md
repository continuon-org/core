# Try Test & Finish on disposable regtest coins

This walkthrough uses two independent native wallet processes with fresh regtest wallets, not a browser wallet. The sender and receiver are separate processes on the same Mac (or Linux), with separate files but not separate OS security boundaries. Do not use an existing wallet, a public chain, or funds with value. The chain is private localhost only.

First, in the Core repository and with its pinned Rust toolchain installed:

    cargo build --locked --release -p wallet -p wallet-online --bins
    cargo build --locked --release -p wallet-online --example test_finish_node

Use two Terminal windows with the same current directory (Core repository). In Terminal 1:

    bash scripts/test-finish-regtest-demo.sh sender /tmp/ctn-test-finish-demo-01 28432

Wait for "Disposable regtest ready." In Terminal 2:

    bash scripts/test-finish-regtest-demo.sh receiver /tmp/ctn-test-finish-demo-01 28432

Enter confirmations only when prompted. In Terminal 1 read the 0.1 CTN test, fee and owned change, then type `yes`. In Terminal 2 read the receipt and type `PROVE` once it sees the test. Back in Terminal 1, review the exact 0.9 CTN remainder and fee, and type `FINISH 0.90000000 CTN`. The expected receiver balance is 1 CTN in two coins. Do not stop the localhost node until that balance is displayed in Terminal 2. Then press Enter in Terminal 1. If either window errors, stop both (Ctrl-C); preserve the whole directory and never repeat a payment in a new plan to "fix" an uncertain operation. For a new unrelated experiment choose a previously unused directory name and a free localhost port. No seed or signed transaction should be moved between wallets.

Under the hood, the receiver provides a signature bound to the exact destination, plan, genesis, nonce, test txid and its inclusion block. The sender signs a second payment only after checking that proof and receiving explicit approval. The second payment uses the first payment's change outpoint and a minimum relative input age. It is not independently spendable if the test has not settled. A reorg may remove both; an already signed payment can return with its parent. The proof does not demonstrate identity, backups, account credit at an exchange, or economic finality. The test and finish reuse an address; do not treat the example as a privacy improvement.

The session directory is trusted local sender state. It stores the plan and each exact signed transaction before submission. If node communication fails, use the original saved file and the native `submit` command once the same regtest node is available; never make a fresh signature or a second plan to resolve an uncertain result. A repeated `test-finish` refuses when a signed finish file exists. This demo's runner is intentionally not a crash-recovery service; independent device trust, durable restart and timeout UI, and formal verification need further work before any production deployment.

Automated Linux regression for a node that accepts the finish but returns a simulated error instead of an acknowledgment:

    bash scripts/test-finish-lost-reply-regtest.sh

The regression is test-only; do not enable its fault switch for the manual walkthrough.
