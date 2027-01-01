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

The name of a finder stands only in the `name` field of the record, and only if they asked for it. `null` means that nobody is named. The test, its file name and our commit messages say "break 1" instead.

Anyone can have their name changed or removed without giving a reason: open an Issue, or use the [private link](https://github.com/continuon-org/core/security/advisories/new). We then set `name` to `null`. The record and the test stay.

**What we cannot remove:** the public history of this repository, older releases, copies that other people have, and your own posts and pull requests on GitHub. A pull request that you open yourself carries your GitHub name for good.

## Adding a record

1. Put the whole test into one new file, `crates/<crate>/tests/break_<number>.rs`. Write each `#[test]` on a line of its own. The test asserts the fixed behaviour, and its expected values do not come from the code under test.
2. Take the fix out, run the test and keep the output. It must fail. Put the fix back.
3. Add `breaks/<number>.json` with the next free number and the fields of [`001.json`](./001.json). The first flaw that a Rust test cannot cover, such as one in a Lean proof, needs an extension of the check in `repo_lint.py`.
4. Do not write the finder's name in the test, the commit message or the pull request.
