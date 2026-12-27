# Updating libraries and tools

How Continuon updates code it did not write: Rust crates, compilers, GitHub Actions, the Android libraries, and the proof tools (Lean, Mathlib, Charon, Aeneas, Kani, Veil).

## When

- **A security flaw that affects us:** as soon as we can. [`SECURITY.md`](../SECURITY.md) says how we handle and announce it.
- **A clear need:** a bug we hit, or a feature we use.
- **A planned check** of all versions for known flaws: before the public testnet, before the candidate freeze and before each release.

A newer version is not a reason by itself. A flaw we decide not to fix yet is written down with the reason and a date to look again.

## How

1. One update per pull request, with the libraries that must move together. It says why we update.
2. Name an exact version, with a checksum or commit where the tool allows it.
3. Read what changed between the two versions, including new indirect libraries and code that runs during a build.
4. Pass all [CI gates](../AGENTS.md#2-ci-first-pre-pr-verification-mandate). A new version of a proof tool must check every proof that uses it again.
5. Libraries for cryptography or for the node's storage, and the proof tools, need two independent reviews under [`AGENTS.md`](../AGENTS.md) §1.7. A maintainer adds the `multi-pass-review` label where the files do not trigger this by themselves.

## After launch

Libraries can change, but the rules cannot. An update that makes the node judge any block differently is refused, unless it corrects a departure from the frozen rules as [`CONSTITUTION.md`](../CONSTITUTION.md) §1.7 allows. The Lean version that checks the locked rules is frozen with them.

Release notes list the important updates.

## Not done yet

- Some GitHub Actions are named by a tag that can move, and the main Rust tests use the newest stable compiler.
- The weekly scan for known flaws reads all Rust and Android libraries, but it fails only for known malware and for flaws inside the Aegis app. Flaws in the node's and wallets' libraries are only listed in its report. It does not cover compilers, Actions or proof tools.
- The mutation tests, the Aegis debug build, its restart test and the development container also use the newest compiler or tools.
- The weekly scan also lists known flaws in build and test libraries, mostly those of the Android build. They have no written reason or date yet.
