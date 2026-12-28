# Aegis software verification

Use the [Aegis comprehensive software verification](../.github/workflows/aegis-verification.yml) workflow in Actions. It runs automatically for relevant pull requests and can be dispatched against a branch or tag. Each run pins the exact PR head or dispatch commit (not the PR merge tree), records it in the evidence, and runs the software suites in parallel without an input-change skip. Existing G0–G3, review, release, and licence gates remain unchanged and still apply.

- Cargo: all workspace tests with the locked dependencies in debug and release.
- Lean: all Lake packages rebuilt from source in the existing G2 sandbox pattern and checked by the paranoid replay, including axioms and vectors. The Aegis Rust-to-Lean limits correspondence proof and the payment arithmetic replay also run; optional ProofLib is not selected.
- Host JNI and Promise Machine: the existing smoke runner, production Kotlin/host JNI and its synthetic histories.
- Android: the existing eight-process restart probe, with the Android Keystore, JNI and synthetic fixture on a disposable x86_64 emulator. This is not an AndroidJUnitRunner suite or a full UI test.

Inspect the workflow's job conclusions and summary; every constituent job must succeed. Each job uploads its commit and logs or relevant evidence, with the run attempt in the artifact name (14 days). A skipped, cancelled, missing or failed constituent does not count as a pass. For a complete evidence bundle from one run attempt, rerun all jobs rather than only failed jobs. Do not treat a successful workflow as proof of all product requirements. The path filter is for Aegis-related changes; dispatch explicitly after other shared-input changes when full coverage is wanted.

This workflow does not exercise a physical phone or Safe 3, ARM64 hardware, full camera/UI flows, real USB transport, or release signing. Neither does it replace the existing release safety gate, Trezor emulator workflow or a review of the exact APK. Record physical results separately against the tested device, firmware, APK digest and commit, using a disposable test-network fixture; see the [roadmap](roadmap.md) and [Android readme](android/README.md).

Do not use real wallet data, credentials, or mainnet funds in CI. The workflow uses a read-only token and no deployment/signing secrets.
