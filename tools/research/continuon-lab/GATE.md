# One Question: local MPC evidence gate

**Use synthetic data only on a trusted, isolated host.** This demonstrates
shared arithmetic, not confidential data intake or production settlement.

From this directory (tested on Linux with CPython 3.12):

```sh
python3.12 -m venv ../.venv
../.venv/bin/python -m pip install -r requirements.txt
../.venv/bin/python private_gate.py
../.venv/bin/python -m unittest -v test_private_gate
```

The demo prints `eligible: True` then `eligible: False`. Each call launches
three separate [MPyC](https://github.com/lschoe/mpyc) 0.11 workers. This is a local prototype. The launcher passes each
worker just its row on stdin, plus public connection parameters. MPyC 0.11
would otherwise bind wildcard addresses, so the worker uses an asyncio
adapter to accept only pre-bound IPv4 loopback sockets from the launcher.
This requires POSIX descriptor passing. Recheck the adapter before changing
the library version.

## What the bit means

`private_gate.evaluate(rows)` takes three rows in the same public order of
four upstream categories, each entry an integer 0 or 1. A 1 means the
reporter depends on that category. Multiple dependencies and empty rows are
allowed. The launcher and each worker validate inputs locally. There is no
proof that a modified worker follows this rule.

Each worker secret-shares its four bits. The parties multiply the twelve
factors `1 - row[a][j] * row[b][j]` for each distinct pair a < b and each
column j, on shares. Only the final product is opened. The launcher requires
three matching answers. Invalid inputs, timeouts, backend failures or
disagreement raise exceptions; callers must withhold action rather than
substituting plaintext evaluation or using a prior result.

Under the model of **at most one** faulty reporter or one faulty upstream
category, a shared category can affect two reporters. Those two plus a
possible individual fault on the remaining reporter cover everyone, so two
opposite truths could explain the same reports. Without a shared category,
every allowed fault affects at most one reporter, and a majority can
distinguish the truth if honest reporters agree. Eligibility therefore
checks the declared dependency pattern, not the reports or their truth.

## Limits

* The launcher sees every row. A shared host is not three independent trust
  domains. MPyC uses threshold one here, assuming at most one passive
  observer among the three parties and private channels. The demo uses
  unauthenticated, unencrypted loopback on a trusted machine.
* No protection against dishonest declarations, malicious parties, collusion,
  local inspection or information inferred from repeated evaluations.
  No public proof, attestation, source authentication or real-money action.
* The tests run 15 valid MPC cases, covering every pair and column as an
  isolated collision, plus invalid input, missing worker and timeout cases.
  This is not an exhaustive MPC run or a formal verification.

## Separate participant mode

Three local terminals can instead start separate processes, with no intake
launcher collecting the rows. Choose an unused base port together and use
the same value in each terminal. The examples below use 39034; no
connection leaves IPv4 loopback.

Terminal A:
```sh
../.venv/bin/python standalone_party.py --party 0 --base-port 39034
```
Terminal B:
```sh
../.venv/bin/python standalone_party.py --party 1 --base-port 39034
```
Terminal C:
```sh
../.venv/bin/python standalone_party.py --party 2 --base-port 39034
```
Enter a single JSON line into each process (for example A: `[1,0,0,1]`,
B: `[0,1,0,0]`, C: `[0,0,1,0]`). Press Enter. All three print only
`1` to stdout. Repeat with C's changed row `[0,0,1,1]` and each prints
`0`. All participants must start and complete their session within
60 seconds after worker startup. Invalid input or timeout is a failed
session, never an eligibility decision.

Unlike the integrated launcher, no process in this mode receives all
three raw rows. The shared host and its operator remain wholly trusted,
terminal echo can display the entered rows, and loopback is not an
authenticated encrypted channel. The independent mode is for synthetic
demonstrations only; do not send real secrets. Do not share a port group
between concurrent sessions. Each participant independently sees the MPC
output bit; cross-session agreement, separate trust domains, malicious
security and production orchestration are not established here.
