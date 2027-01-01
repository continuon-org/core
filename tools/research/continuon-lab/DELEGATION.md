# Replace the agent without losing the owner's choices

Run inside this directory with Python 3.11+ and SQLite:

    python3 delegation.py
    python3 -m unittest -v test_delegation

This is an opt-in offline trial. Names simulate callers, not credentials.
Use a fresh private file, never real funds. No network calls, signatures,
live vendors, consensus, or cross-machine coordination are involved.

## Read the demonstration

Each of four pools A–D has two units. Left, right and root each have one
protected command. Left can use A or B; right can use C or D; root names
one pair AC, AD, BC or BD when ready. The scheduler immediately picks one
of the named destinations. Only a permanent pool loss may move an existing
command, and only if displaced. The contract covers one such loss and
up to two emergency moves, even after the last command.

1. Left's original agent finishes step zero, consuming A. Left replaces
   the agent without consulting it; the ledger is reopened.
2. The old mandate fails. The successor's attempt at D also fails:
   spending that unit now would remove a guaranteed future choice.
3. Left, right and root exercise AB, CD and BC respectively. Once these
   choices are known, the successor can complete the second step on D.
   No new allowance was issued.
4. B disappears. Left moves to A and root to C. Right keeps C. The
   final revision is 7; rejected attempts do not advance it.

Task work models completed unit consumption, **not** a movable contract.
Its debit remains counted after a loss. Only protected commands get
continuing service. Discretionary work can be refused indefinitely.

## Use a durable trial

    from delegation import Ledger
    db = Ledger("my-new-trial.sqlite")
    db.create()
    db.submit(0, "left-old", "work", "left", 0, 0, "A")
    db.submit(1, "left", "replace", "successor")
    revision, state = Ledger("my-new-trial.sqlite").read()
    print(revision, state["tasks"]["left"])

Each submit takes the expected global revision, caller and action:
`replace(new_agent)`, `work(owner, epoch, step, pool)`,
`exercise(pair)`, or trial-only `loss(pool)`. A replacement increments
the mandate epoch, even if rehiring the same name. Two sequential steps
per owner are allowed across all mandates. A stale revision requires
rereading state and deciding anew; never blindly replay a debit.
SQLite BEGIN IMMEDIATE serializes writes. Accepted events and resulting
snapshots commit together. This assumes a trusted local database, no
rollback and an external caller identity boundary. There is no external
job execution to coordinate with the transaction.

## Why reserve before work?

The finite solver universally quantifies the next owner and menu item,
and every possible loss timing and identity. For each event there must
exist an immediate assignment retaining this property recursively.
Loss repair assigns displaced commands as one atomic batch. Each event
removes one pending owner or consumes the only loss, so recursion ends.
Admission and every discretionary debit check this same condition.
The cache is disposable. This exhaustive solver is for small fixtures,
not a scaling claim or a proof for arbitrary networks.

The fixture combines four possible root choices with displaced-only loss repair. Tests replay 408 full histories
after one A debit: four root choices times (six no-loss orders plus
four possible lost pools times 24 event orders). Tests also check
one-slot and one-move negative controls, replacement and rehire,
duplicate steps, competing writers, and reload. No power-cut or
multi-node tests have been run.

The cold replacement test starts a fresh Python interpreter for each
of 12 commands against the same local database. B goes away before the
last debit. Even when the original agent is rehired, neither prior
mandate works. Eight commands commit and four refusals leave the
revision and state unchanged. This checks clean process restarts, not
an interruption in the middle of a write.
