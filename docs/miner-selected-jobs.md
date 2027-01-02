# Let miners choose transactions while sharing rewards

**Proposal for a local test network. Not implemented or tested.** No change to block validity, issuance, proof of work, payout rules or the public testnet opening criteria.

A miner should be able to include a payment its own node knows about even if the pool's node has never seen it. If the pool refuses, the miner should see that refusal before doing work and have a separate way to mine alone. The pool can still refuse business. Leaving it does not guarantee a block, equal earnings or recovery of unpaid credit.

## What works today

At `00067cbec49d07995cf362fd932dbd173b114bf0`, `continuon-mine` already supports solo mining without a pool in the owner's permit (`crates/mine/src/allow.rs`). In pool mode, the pool uses **its** node's template and replaces the coinbase (`crates/mining-pool/src/pool.rs`, `job.rs`). The miner checks the job with its own node and can submit a solved block directly. Checking someone else's list is not choosing it. See `docs/mining-pool.md` §§2–4, 7 and 9, and `docs/node-rpc.md`.

## First experiment: one miner-proposed job at a time

1. Add an explicit local-only mode. The pool advertises the parent and how much weight to reserve for its coinbase. The miner asks its own node for a template with that reservation. Start with the local node's existing selection policy, not a new transaction editor. Display the ordered selection, fees and any empty list. Do not substitute a pool template if negotiation fails.
2. The miner proposes the parent and complete ordered non-coinbase transactions, including witnesses. This discloses them to the pool. Use a bounded request and one proposal slot per normal job interval across the experiment. Refuse excess requests before expensive checks. Keep the existing live-job window and ordinary share path. This is not a design for allocating slots among many remote miners.
3. The pool checks the parent against its node and derives actual fees from the selected inputs and outputs, not the miner's fee field. This needs a local validation and fee calculation path: today's `checktemplate` returns only a boolean. Missing from the pool's mempool is not a reason to reject. Apply the existing payment planner at the current log position to subsidy plus those fees. If payouts no longer fit, ask for a new proposal with a revised reservation. Never trim transactions or payees to make it fit.
4. Rebuild both roots, check the complete template and recheck the parent and log position before publishing a normal signed job. On the miner side, compare every non-coinbase byte in order, independently verify fees and expected payments, and retain the existing log, time, tip and full-block checks. Only then start work. Submit a solved block through the miner's node without waiting for the pool. Report refusal, timeout and changed tip separately; none proves censorship.
5. On refusal, stop that attempt. Offer solo mining with a fresh owner permit, the owner's payout address and the usual power and time limits. Never reinterpret a pool permit as permission to mine alone.

**Keep payout policy separate.** Two lists can earn different fees. The same accounting rule need not produce the same coinbase. No new share weights, credits, exit compensation or operator fee. Before expanding beyond the local experiment, assess whether miners choosing low-fee lists impose costs on other contributors. A fee floor or compensation scheme would be a separate proposal.

## Acceptance tests for a later implementation

Use deterministic fixtures and a simulated worker in CI. Actual mining only on explicitly authorized hardware under AGENTS.md §3, never on CI or an AI provider's sandbox.

- **Choice:** On the same parent in separate runs, give the miner two different valid lists, one containing a spend absent from the pool's mempool. Require both to pass and compare the exact ordered bytes through the worker's candidate and the block submitted to the node. A reordered or substituted list must produce zero work even when valid.
- **Accounting:** Replay identical starting logs with equal-fee lists and then different-fee lists. Compare outputs, share records and balances against the unchanged planner for each actual reward. Include a false fee report, insufficient reserved weight, duplicate share and restart. A refused proposal must not earn credit or evict a job.
- **Independence:** Disconnect the pool after job acceptance and before simulated discovery. Observe direct submission at the miner's node and acceptance by a second node on the same tip. Separately start solo with no pool process or log, and verify the payout and selected spend on that second node. A pool-only permit must not start solo work.
- **Continuity:** Change tips during negotiation, then exercise the 16-job boundary on one tip. Record accepted and refused shares, job-check latency, bytes, CPU time, memory and time waiting for work against the ordinary pool path. Include an ordinary miner sharing the pool with the proposer. Stop expansion if extra proposals displace still-live jobs early or block ordinary share processing.

Publish the fixture, revision, commands and observed results, including failures. A local pass would demonstrate miner selection with a cooperating pool, not unrestricted inclusion, fair access at scale or reliable earnings.
