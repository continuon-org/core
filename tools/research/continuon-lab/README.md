# Continuon | Three local testnet experiments

Can an owner change agents, survive the disappearance of the original archive,
and pay for a decision only when the evidence supports it? This package runs
three small, reproducible trials. No node, wallet or credentials required.
**Use synthetic data only.** The trials do not change consensus, submit
transactions, issue a currency or operate a public testnet.

## Run from this directory

The three experiments can land separately in the same directory. With only
the evidence experiment installed, run `run.py evidence` after the setup
below. Test discovery runs evidence's independent tests and explicitly skips
integration tests that need the absent delegation or continuity modules.
The `all`, `offline`, combined journey, and devnet helper modes require
both companion experiments (delegation and continuity). Until then, they
fail rather than treating a missing experiment as a successful trial.

Quick start, Python 3.11+ with SQLite, no network or packages:

```sh
python3 run.py offline
```

This runs **two** trials. It explicitly skips evidence rather than substituting
a plaintext calculation. To run **all three** on a trusted POSIX host with
local loopback sockets (tested on Linux, CPython 3.12):

```sh
python3.12 -m venv ../.venv
../.venv/bin/python -m pip install -r requirements.txt
../.venv/bin/python run.py evidence
../.venv/bin/python run.py test
# Once both companion experiments are installed:
../.venv/bin/python run.py all
```

Only dependency installation needs internet access. The evidence gate launches
three MPyC processes on one computer. It performs real multiparty arithmetic
on **synthetic** inputs, not private intake: the launcher sees all inputs.
Do not enter real dependency data. Missing workers, timeouts or ambiguous
output do not authorize payments.

For the separate-terminal demo, follow [Separate participant mode](GATE.md#separate-participant-mode).
Each of three processes accepts its own synthetic row; there is no common
input-collecting launcher. This still uses a shared trusted machine, not
separate trust domains. It shows only the eligibility bit, not market
settlement.

## Read the results

| Trial | What to check in a successful run |
| --- | --- |
| [Delegation](DELEGATION.md) | The old agent loses authority. The replacement cannot consume protected capacity, then completes the task after the owners choose. Two displaced commands move when pool B disappears. |
| [Continuity](CONTINUITY.md) | No original hosts remain. Six owners exercise their old receipts across 64 alternative histories. A slower first repair fails despite the same total repair budget. |
| [Evidence market](MARKET.md) | With separate dependencies the planner finds level 9 in seven questions. With a shared dependency the challenger earns four trial units instead of guessing a level. See [the gate assumptions](GATE.md). |

Each trial uses fresh temporary state. The third trial checks the supplied
policy over a finite model, not arbitrary real reporters. The 64 histories
in the second are separate resets, not competing live ledgers. These are
functional tests, not security proofs, audits or a production release.

## Reproduce and inspect

```sh
../.venv/bin/python run.py all --json --receipt run-01.json
../.venv/bin/python run.py evidence --json
python3 run.py continuity --json
python3 run.py delegation --json
```

A receipt is an unsigned local record, not an attestation. The JSON object
contains the requested mode, a synthetic marker, overall `ok`, and one
`results` entry per selected trial. A failed trial has an error instead of
data. Check both the exit code and selected mode: successful `offline` does
not mean evidence ran. Existing receipt files are never overwritten. A
failed file write returns nonzero even if all trials passed.

* [Combined journey](JOURNEY.md): run the separate end-to-end fixture with
  `../.venv/bin/python journey.py`.
* [Node context](NODE.md): optionally supply `--node-port PORT` to a trial
  other than `offline` to read a local regtest node, or use `with_devnet.py`
  with a Core checkout. A node observation is not an on-chain commitment.
  No node is contacted by default.

If the evidence trial fails, first run `../.venv/bin/python private_gate.py`
and check for True then False. Use the same virtual environment throughout.
If local sockets are blocked, use `offline` for the two independent trials;
do not treat the missing result as a negative eligibility decision.
