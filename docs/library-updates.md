# Updating libraries and tools

How Continuon updates code it did not write: Rust crates, compilers, GitHub Actions, the Android libraries, and the proof tools (Lean, Mathlib, Charon, Aeneas, Kani, Veil).

## When

- **A security flaw that affects us:** as soon as we can. [`SECURITY.md`](../SECURITY.md) says how we handle and announce it.
- **A clear need:** a bug we hit, or a feature we use.
- **A planned check** of all versions for known flaws: before the public testnet, before the candidate freeze and before each release.

Every Monday, CI also looks up the Rust and Android libraries in a public database of known flaws. It fails for a flaw in a library of the [node, the wallets, the mining pool or the miners](../.github/workflows/library-flaws.yml) or [inside the Aegis app](../aegis/android/README.md#safety-gate). Flaws in other build and test libraries are only listed.

A newer version is not a reason by itself. A flaw we decide not to fix yet is written down with the reason and a date to look again, in [`accepted-library-flaws.json`](../scripts/accepted-library-flaws.json) or, for Aegis, [`accepted-findings.json`](../aegis/android/accepted-findings.json).

## How

1. One update per pull request, with the libraries that must move together. It says why we update.
2. Name an exact version, with a checksum or commit where the tool allows it. GitHub Actions are named by commit, and the tests use the compiler of the released programs.
3. Read what changed between the two versions, including new indirect libraries and code that runs during a build.
4. Pass all [CI gates](../AGENTS.md#2-ci-first-pre-pr-verification-mandate). A new version of a proof tool must check every proof that uses it again.
5. Libraries for cryptography or for the node's storage, and the proof tools, need two independent reviews under [`AGENTS.md`](../AGENTS.md) §1.7. A maintainer adds the `multi-pass-review` label where the files do not trigger this by themselves.

## After launch

Libraries can change, but the rules cannot. An update that makes the node judge any block differently is refused, unless it corrects a departure from the frozen rules as [`CONSTITUTION.md`](../CONSTITUTION.md) §1.7 allows. The Lean version that checks the locked rules is frozen with them.

Release notes list the important updates.

## Not done yet

- The weekly scans do not cover compilers, Actions or proof tools.
- A flaw in one library of our tests, `proc-macro-error2`, has no written reason or date yet.
- The Aegis debug build and its restart test use the newest Android NDK on the CI machine. The release build names an exact one.
- Solve before any move to Lean 4.38 or later: from 4.38.0-rc1, Lean [no longer includes](https://github.com/leanprover/lean4/pull/16903) two of the five extra checkers that read our proofs again, `lean4lean` and `nanoda`. Lean calls this temporary. Our jobs `G2 replay` and `Rule Code Proofs` then fail until both are back or built by us.
