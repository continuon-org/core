# Permanent tests

Each time someone outside the project finds a flaw in Continuon and we fix it before launch, we keep a test for it. Every version we release after that has to pass the test, whether a person or an AI wrote it.

This folder has one numbered record per flaw: what was wrong, where it was reported and fixed, and which test guards the fix.

## What counts

- A flaw in the rules, their proofs, the node, the wallet, the mining pool and miners, the launch code or the checks of this repository, on `main`. Drafts that never became part of `main` do not count, and neither do attempts.
- The first report of a flaw counts. Flaws with one cause are one flaw. The maintainer decides close calls.
- We reproduced it and fixed it before launch.
- Flaws that maintainers or our own review tools find get a normal test and no record here. Aegis is not covered.

[`SECURITY.md`](../SECURITY.md) says how to report a flaw. A record is recognition. It gives no right to a payment or to coins.

## What protects a test

1. **A lock.** Gate G1 refuses a pull request that adds, changes or deletes a file here or a `break_*.rs` test, unless a maintainer has added the `spec-lock-approved` label.
2. **A check.** [`repo_lint.py`](../scripts/repo_lint.py) fails if a record is deleted, if its test is missing, or if the test is marked to be skipped or takes code from another file in one of the usual ways.
3. **A run.** Gate G3 runs each test by its name, in debug and release builds, before every merge and before any other test. [`run_breaks.py`](../scripts/run_breaks.py) fails unless as many tests passed as the file has.
4. **Proof that it works.** A new test is accepted only after it has failed with the fix taken out. The pull request shows the output.

## What this cannot do

- **It binds our versions only.** Anyone may copy the code and delete the tests.
- **A test runs together with the code it tests.** A change that is written to deceive the test can do so. Only a reviewer notices that.
- **A maintainer can still approve a weaker test.** The change is public.
- **A test guards the code it calls.** If our programs stop using that code, the test still passes and guards nothing. So a new test calls the same functions as the program does, where that is possible, and a reviewer checks this when the code moves. No program of ours uses the code of break 2 today.
- **A test ends with the thing it tests.** If we remove a feature, the test goes. The record stays, and its `retired` field says why.

## Names

A record names the finder in its `name` field, and only if they asked for it. `null` means that the record names nobody. The test, its file name and our commit messages say "break 1" instead.

Credit is separate. An entry in [`LEDGER.json`](../LEDGER.json) shows the finder's GitHub name, and so does [`LEADERBOARD.md`](../LEADERBOARD.md), which is made from it. Since December 28, 2026 we ask before we make such an entry for somebody who did not ask to be named. Breaks 1 and 2 are older: their records name nobody, but the ledger, [`ARCHITECTURE.md`](../ARCHITECTURE.md) and the commit messages of the fix name the finder.

Anyone can have their name changed or removed without giving a reason: open an Issue, or use the [private link](https://github.com/continuon-org/core/security/advisories/new). We then change `name`, or set it to `null`. Say so if you also want your GitHub name out of the ledger, the leaderboard and our documents. We then take it out there, which for the ledger means that `contributor_github` becomes `null`. The record, the test, the ledger entry and its points stay.

**What we cannot remove:** the public history of this repository, older releases, copies that other people have, and your own posts and pull requests on GitHub. A pull request that you open yourself carries your GitHub name for good. A record and a ledger entry still give the number of the Issue or pull request where the flaw was reported or fixed, and GitHub shows there who opened it.

## Adding a record

1. Put the whole test into one new file, `crates/<crate>/tests/break_<number>.rs`. Write each `#[test]` on a line of its own. The test asserts the fixed behaviour, and its expected values do not come from the code under test.
2. Take the fix out, run the test and keep the output. It must fail. Put the fix back.
3. Add `breaks/<number>.json` with the next free number and the fields of [`001.json`](./001.json). The first flaw that a Rust test cannot cover, such as one in a Lean proof, needs more than a record: `repo_lint.py`, `run_breaks.py` and the paths that Gate G1 locks know only Rust tests so far.
4. Do not write the finder's name in the test, the commit message or the pull request, or in the code of the fix.
