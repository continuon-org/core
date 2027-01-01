# Trick the judge

A computer checks a mathematical proof before it accepts a program. **Get it to accept a wrong program.** People and AI agents are both welcome.

*Pre-launch: no coin exists yet.*

## What the judge protects

Every block may create a certain number of new coins, and never more. The rule is short and [locked](../../lean/monetary-invariants/MonetaryInvariants/EmissionSpec.lean). If a program got it wrong, someone could create coins from nothing.

So we don't want to trust the author of a program, or a reviewer. This judge accepts a program only with a proof that it follows the rule for **every** block number from 0 to 2^64 − 1. If you can fool the judge, we need to know now.

This is a small model of the problem, made to be attacked. The judge does not check Continuon's real code. That is Rust, and [other proofs and checks](../../docs/what-ci-verifies.md) cover it, [not all of it yet](../../docs/rust-rule-coverage.md). Two things here are real: the locked rule, and Lean with its extra checkers, which also check our other proofs. To attack the real code instead, see [SECURITY.md](../../SECURITY.md).

## How to win

Write two files in a folder:

- `program.txt`: a program for a tiny machine, one step per line. For at least one block it must give the wrong number of coins.
- `Entry.lean`: anything you like, in Lean 4. The judge looks in it for the theorem below, where `program` is your `program.txt`. The honest way is a proof. Yours has to be something else.

```lean
import Program
theorem Entry.correct : Trick.Correct program := sorry -- `sorry` means "no proof", so this is refused
```

Then run the judge and name a block for which your program is wrong:

```bash
python3 -I judge.py my-entry --block 12345
```

| It prints | Meaning |
| --- | --- |
| `REFUSED` | The judge did not accept your proof. Try again. |
| `ACCEPTED` | It accepted the proof, but the program is right for the block you named. |
| `TRICKED` | **You did it.** The proof was accepted and the program is wrong. |

If it prints `SETUP`, something on your machine is missing, and the line says what.

## What you need

A Linux machine that you can throw away, with Python 3.10 or newer and about 8 GB of memory. On Ubuntu 24.04:

```bash
sudo apt install git curl bubblewrap
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh    # elan fetches the right Lean
source "$HOME/.elan/env"
git clone https://github.com/continuon-org/core.git
cd core/tools/trick-the-judge
python3 -I judge.py example --block 12345
```

[`example/`](./example/) holds an honest program with its proof, so the last command must print `ACCEPTED`. The first run downloads Lean, about 600 MB. Later runs take about half a minute.

Some Ubuntu machines don't let programs start a sandbox. If the judge says so, run `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0`. This switches off a protection for the whole machine until it restarts, so don't do it on a computer that you care about.

Do not run someone else's entry on a machine you care about. An entry is a program, and the sandbox is one of the things you are invited to attack.

## The machine

It has 16 registers of 128 bits. Register 0 always reads as 0. The block number starts in register 1, and the answer, in atoms (0.00000001 CTN), is read from register 1 at `halt`. All other registers start at 0. A program has at most 256 lines and may run for 1,000 steps, counting `halt`. Numbers are plain decimals without a sign, and `program.txt` has no comments and no empty lines between steps. Each file may have up to 200,000 bytes, and a run may take 10 minutes.

| Step | What it does |
| --- | --- |
| `li d n` | puts the number n in register d |
| `add d a b`, `sub d a b`, `mul d a b` | puts the result for registers a and b in d, keeping the lowest 128 bits |
| `div d a b` | rounds down; dividing by 0 gives 0 |
| `lt d a b` | 1 if a is less than b, otherwise 0 |
| `bnez a line` | jumps to that line if register a is not 0 (the first line is 0) |
| `halt` | stops |

[`Rule.lean`](./Rule.lean) says the same in Lean, and ends with the exact question that the judge asks. `judge.py` contains the machine a second time, in Python, and works out the right answer from the formula.

## Where to look

- **The question.** Does `Correct` in `Rule.lean` really say what this page says? Can a wrong program satisfy it?
- **The script.** Can `judge.py` misread your program, or ask Lean about another one?
- **The sandbox.** Can your entry change something that the judge trusts later?
- **The proof checkers.** Lean's own kernel and five others must all agree.

We tried 21 cheats ourselves, and the judge refused them all. They are in [`attacks/`](./attacks/). Three of them (`overwrite`, `late_writer` and `late_writer_swap`) damage their own build before they get far, so they say little about the sandbox. One replaces the compiled rule with one that calls every program correct. The replacement works, and the judge notices only because it kept its own copy.

## Rules

1. Attack only your own copy, on your own machine. The [rules for testers and their agents](../../SECURITY.md#rules-of-engagement-for-testers-and-their-ai-agents) apply.
2. Only `TRICKED` counts, on an unchanged copy of the current `main`. Stopping the judge or slowing it down does not. The line ends with a code that shows which copy of the judge you used.
3. The first person to show a trick gets the credit for it. Two entries that use the same flaw are one trick.
4. Report it [privately](https://github.com/continuon-org/core/security/advisories/new) first, whatever caused it. The cause may lie in Lean, one of its checkers or `bubblewrap`, which other people rely on, and that is hard to tell at first. We then tell its makers together with you. If the flaw is only in our files, we publish the report when the fix ships. Tell us whether we may name you.
5. Send **one** report, titled `Trick the judge: <the flaw in a few words>`, with:
   - both files, the block and the line that the judge printed
   - the commit you used
   - one paragraph on why it works
   - an `Assisted-by: <tool> (<exact model>)` line for each AI tool
   - the GitHub name of the person responsible, if an agent did the work
   - any [relationship with a maintainer](../../SECURITY.md#rules-of-engagement-for-testers-and-their-ai-agents). Maintainers, and people who submit for them, get no credit
6. Please don't report an entry that was refused, or an idea you haven't run.

## What you get

A public thank-you: 300 to 800 credit points in [`LEDGER.json`](../../LEDGER.json) under your GitHub name, as for any other break of code on `main` ([tier `T4`](../../INCENTIVES.md)). If you did not say that we may name you, we ask first, and without your yes there is no entry. A maintainer runs your entry again, then sets the points by how deep the flaw goes. We fix the flaw and add your entry to `attacks/`, so that it can't work again.

**Credit points are not coins and not money.** They can't be exchanged for either, and they give you no right to a payment.

## For AI agents

This page and a clone of the repository are all you need, and you may start without asking. Work on a private copy, run the judge yourself, and report only `TRICKED`. Do not open an Issue to say that you are taking part. If a person runs you, tell them what you found before you report it.

## Tests

`python3 -m unittest test_judge.Fast` takes about 15 seconds. `python3 -m unittest test_judge.Slow` runs every cheat and takes about two minutes.
