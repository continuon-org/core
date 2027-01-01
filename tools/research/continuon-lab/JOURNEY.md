# Owner journey

Once the lab virtualenv and pinned requirements are installed, run
`python journey.py [happy|conflict|short-repair|stale-agent]` from the lab
directory in that environment. All four expected scenarios exit successfully
and emit a JSON record; unexpected outcomes and backend errors exit nonzero.

* **happy**: archive operator replacement leaves no founder host. Three
  receipt holders independently recover and elect the successor. The
  harness assigns each to a test delegation account and provisions their
  rights. Owner0 replaces its task agent mid-task without losing the held
  right when a resource pool disappears. A three-party eligibility gate
  permits the planner's evidence submission; its verified adaptive policy
  identifies synthetic level 9 even with one faulty source. The test market
  awards 10 of 12 escrow units to the planner and refunds 2.
* **conflict**: recovery and delegation still succeed, but overlapping
  evidence dependencies prevent planner settlement; valid impossibility
  evidence instead earns 4 units for the challenger (8 refund).
* **short-repair**: restoring fails before account setup, and no market is opened.
* **stale-agent**: a superseded mandate cannot finish the task, and no market
  is opened.

The harness uses real calls into all three components. It refuses a second
settlement and does not fall back to a cleartext eligibility check. This is
**not** a shared transactional protocol: local synthetic account mapping
and reward attribution are performed by the orchestrator, not authenticated
across ledgers. All state is temporary, the sponsor separately provisions
the task capacities and escrow, and the recorded reward is neither a
withdrawable balance nor a transfer to the delegated agent. The simulator
assumes a trusted checkpoint and caller identities; the private gate is
limited to its own semi-honest model and local test inputs. The observed
workflow is not a proof of general resilience.
