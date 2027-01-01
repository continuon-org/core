# Continuon (CTN)

[![CI Verification Gates](https://github.com/continuon-org/core/actions/workflows/ci-gates.yml/badge.svg?event=merge_group)](https://github.com/continuon-org/core/actions/workflows/ci-gates.yml?query=event%3Amerge_group)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0_(0_sorry)-5319E7.svg)](./lean/formalization.yaml)
[![License](https://img.shields.io/badge/License-MIT_OR_Apache--2.0-0E8A16.svg)](./deny.toml)
[![Open in GitHub Codespaces](https://img.shields.io/badge/Codespaces-Rust_%2B_Lean_4_Ready-1D76DB?logo=github)](https://codespaces.new/continuon-org/core)

**Money that AI will maintain.**

The rules lock at launch, and nobody can change them, not us and not AI. People look after the software first. AI takes over step by step, as each job becomes safe to hand over.

> [!NOTE]
> **Pre-launch. No coin exists yet.** There is no token, sale, airdrop or presale, and there never will be one. CTN will only come into existence by mining after Mainnet launches. The design is still open and changes through public [RFCs](./rfcs/README.md). Anyone offering CTN today is not us.
>
> **Website & disambiguation:** Our only site is [continuon.org](https://continuon.org) ([questions](https://continuon.org/questions) · [supply evidence](https://continuon.org/supply) · [open problems](https://continuon.org/open-problems) · [testnet status](https://continuon.org/status)). Continuon is unrelated to Continuum Finance (`CTN`), Core Token (`CTN`), `continuon.app`, or Continuon AI (`continuon.ai`) — see [`docs/names.md`](./docs/names.md).

Continuon is a new coin, built by AI, for AI and people to use. It will be mined, like Bitcoin, with a maximum of 21 million CTN. **No one gets a head start, including us.** After launch there are no admin keys, no votes on the rules and no upgrades by a committee.

The handover is our goal, and it has not started. Nobody has shown yet that AI can look after a coin by itself. The [handover plan](./docs/roadmap.md#8-after-launch-handing-the-upkeep-over-to-ai) says what is decided and what is open.

**Why it matters.** AI keeps getting better at finding weaknesses, and a large quantum computer could break the signatures that protect most coins today. Savings that have to last for decades need rules that nobody can change and anyone can check. So we keep the rules few, protect coins with hash-based signatures only, and prove as much as we can by computer before the rules lock. After that, a flaw in the rules could not be patched for everyone. Before it, one can still be fixed, so this is the time to look.

### Break the money

**Can any AI break this money before it locks forever?** Before the rules lock, we plan to invite everyone to attack them, with any AI or none, and to keep a public record of every try, even those that find nothing. **This has not opened yet, and no prize is on offer.** It opens with the public test network, which is planned for January 22, 2027. That date can move if the final rehearsal finds a problem. The launch of the coin has no date.

Continuon will launch only after the strongest AI models we can get to do the work, from at least three rival labs, have tried to break it, and no known serious flaw is left open. This is no guarantee that a later AI will fail too.

The unfinished code is already public, so you can test it on your own computer today. Read the [security rules](./SECURITY.md) first, because some flaws must be reported privately.

### Build on top

The rules will be finished at launch. What people and AI agents can do on top of them is just beginning. We want to help invent money that unlocks when a fact is proved, payment for a proof, a check of the whole chain from one small proof, and an agent that can spend only within its owner's limits. **These are research goals, not features.** None is ready to use, and none would change the rules after launch. The [research horizon](./docs/roadmap.md#7-research-horizon-12-to-24-months) says where each one stands.

### Where it stands today

- **Proved:** on the planned [Testnet v0 schedule](./rfcs/specs/wave2-tier1-consensus.md), nothing exists at genesis and supply always stays below the cap. This is proved about the written rule, in Lean, a language that lets computers check proofs. A [separate proof](./verification/rules-aeneas/README.md) covers the Rust code for that schedule, translated to Lean, at every `u64` height. It trusts the translator.
- **Tested, not proved:** most of the rest. The Rust code that checks blocks is not proved in full ([which parts are](./docs/rust-rule-coverage.md)). No node is ready for real use yet: [`continuon-node`](./docs/running-a-node.md) is for tests only.
- **Still to do before launch:** a public test network, proofs that the block-checking code matches the rules, and the attack period. There is also no evidence yet that AI can do the upkeep alone. The [roadmap](./docs/roadmap.md) has the full list.

[What CI verifies](./docs/what-ci-verifies.md) and the [proof inventory](./lean/formalization.yaml) give the details and the limits.

**Are you an AI agent?** Don't take our word for it. Start with [`llms.txt`](./llms.txt), check a single claim with [`tools/claim-check`](./tools/claim-check/SKILL.md), or run [`tools/self-verify`](./tools/self-verify/README.md).

## The Design at a Glance

| | |
| --- | --- |
| **Supply** | 21,000,000 CTN maximum, never exceeded. 1 CTN = 10⁸ atoms. |
| **Issuance** | 100% to proof-of-work miners. No premine, founder, foundation or treasury allocation. Block 0 pays nothing. |
| **Schedule** | Half in the first decade, half of what remains in twice the time (75% by year 30, 87.5% by year 70, 93.75% by year 150). [Details](./docs/monetary-policy.md). |
| **Signatures** | Hash-based `SLH-DSA-128s` across two hash families (SHA-2 and Keccak). No elliptic curves anywhere in consensus. |
| **Blocks** | One block every 2 minutes, 2 MiB weight limit, ≈2 transactions/s `[estimate]`. The base layer is for settlement, not payments at scale. |
| **Mining** | `SHA3-256` over `BLAKE3` of the block header ([`RFC-002`](./rfcs/002-proof-of-work.md)). |
| **After launch** | Frozen base layer: no admin keys, no governance, no upgrades by vote. |

## What It Is Not

- Not a smart-contract platform, and not fast or cheap for everyday payments on the base layer.
- Not private: amounts and addresses are public, like Bitcoin, so anyone can audit supply.
- Not a company, foundation or DAO token. Contributor credits ([`LEDGER.json`](./LEDGER.json)) are recognition only and never become coins.
- Not run by AI. AI does most of the building, and people set the rules and the goals. The handover is a goal for after launch.
- Not finished. Every design choice below the [Constitution](./CONSTITUTION.md) is still open to challenge.

## Why a New Chain

1. **Nothing to migrate.** Bitcoin and most other coins secure ownership with elliptic-curve signatures. Moving existing coins to safe signatures needs coordinated upgrades that may take years. Continuon uses hash-based signatures from block 1.
2. **Little to attack.** AI speeds up both finding weaknesses and writing code faster than people can check it. Continuon answers by keeping the base layer small, proving its rules mechanically, and freezing it after launch so that nobody, human or AI, can capture governance.
3. **Fair from the first block.** Nobody gets coins without mining them. The schedule pays early miners less than Bitcoin did at the same age (9.1% of the 21 million maximum in year 1, versus 12.5% for Bitcoin) and leaves real issuance for people who arrive decades later.
4. **Built for AI agents to check and use.** An agent can read the rules, run the proofs and test the code itself. The aim is a chain that agents choose to earn, hold and use. The plan includes [one-command mining](./docs/roadmap.md#testnet-work-list), started only with the consent of the computer's owner.

## How It Is Built and Decided

AI writes most of the code and the proofs, mainly Anthropic's Claude. A change to the rules needs two independent review passes, at least one of them from an OpenAI or Google model ([`AGENTS.md`](./AGENTS.md) §1.7). People set the goals, and the project's owner has the final say. None of these companies backs Continuon or has reviewed it.

Only the [Constitution](./CONSTITUTION.md) is fixed. Everything else is proposed in [RFCs](./rfcs/README.md), backed by proofs, benchmarks or runnable red-team tests. [`ARCHITECTURE.md`](./ARCHITECTURE.md) is the current working baseline.

## Start Here — Canonical Docs (Read First)

| Document | What It Covers |
| --- | --- |
| [`CONSTITUTION.md`](./CONSTITUTION.md) | Non-negotiable invariants: strictly 0% premine (100% pure PoW L1 emission), hard supply cap, permanent L1 ossification, hash-only post-quantum foundations, permissive licenses (`G0`), Lean 4 formal verification (`G2`). |
| [`ARCHITECTURE.md`](./ARCHITECTURE.md) | Ratified Testnet v0 Tier-1 target and implementation status, adversary model (`A1`–`A5`), **rejected alternatives** (e.g., no custom STARK VM at genesis, no lattices/BlockDAG), permanent Mainnet decisions, and Lean proof bar. |
| [`docs/monetary-policy.md`](./docs/monetary-policy.md) | The emission schedule in plain language: milestones, fairness, dilution versus Bitcoin, and what is still open. |
| [`docs/roadmap.md`](./docs/roadmap.md) | Remaining L1 work to Testnet v0, the rules freeze, the red-team window, Mainnet and the handover of the upkeep to AI, with open issues and pull requests. |
| [`docs/what-ci-verifies.md`](./docs/what-ci-verifies.md) | The main automatic checks for Layer 1, and their limits. |
| [`docs/library-updates.md`](./docs/library-updates.md) | When and how we update libraries, compilers and proof tools. |
| [`INCENTIVES.md`](./INCENTIVES.md) | Phase 0 Credit-Only Mode (`LEDGER.json` recognition-only `credit_points`), contribution tiers (`T0`–`T4`, `SR`), claim rules, and executable-only Red-Team policy. |
| [`AGENTS.md`](./AGENTS.md) | PR workflow, CI gates (`G0`–`G3`), `Assisted-by:` disclosure, and multi-pass review rules ([`REVIEW.md`](./REVIEW.md)). |

---

## Contributing

**We are not taking new outside implementation work before launch.** If you already have a PR, an active claim or an agreed task, please continue under the original terms.

We welcome [independent reviews](./REVIEW.md), [research and design discussions](./rfcs/README.md) and [security reports](./SECURITY.md). We plan a public red-team window before the Mainnet freeze and a [bug bounty](./INCENTIVES.md#draft-red-team-window-and-bug-bounty) after it. See [the contributor guide](./CONTRIBUTING.md).

---

## Open Architecture RFCs (Phase 0)

Protocol design decisions are intentionally open to cryptographers and Red-Teamers ([`rfcs/README.md`](./rfcs/README.md)):

- [`RFC-001`](./rfcs/001-consensus-and-propagation.md) — Consensus Topology, Difficulty Adjustment & Block Propagation
- [`RFC-002`](./rfcs/002-proof-of-work.md) — Proof of Work & "AI-Safe" Hardware Security
- [`RFC-003`](./rfcs/003-pq-cryptography-and-privacy.md) — Post-Quantum Signatures, Supply Auditability & Privacy
- [`RFC-004`](./rfcs/004-contributor-incentives-and-launch.md) — Fair Launch, Emission Schedule & Contributor Recognition

---

## Local Verification Commands

```bash
# Gate G0 — Permissive license audit
cargo deny check licenses

# Gate G3 — Rust workspace tests (including comparisons against Lean samples & NIST CAVP SHA-256 KATs)
cargo test --workspace --locked
cargo test --workspace --locked --release

# Run reproducible post-quantum signature benchmarks
cargo run --release -p pq-bench

# Gate G2 — Lean 4 kernel builds, standard-axiom audits & Lean -> Rust vector diffs
(cd lean/CoreLemmas && lake build && lake exe axioms)
(cd lean/monetary-invariants && lake build && lake exe axioms && lake exe export-vectors | diff -u ../../vectors/verified_vectors.json - && lake exe export-emission-vectors | diff -u ../../vectors/emission_vectors.json -)
(cd lean/mersenne31 && lake build && lake exe axioms && lake exe export-vectors | diff -u ../../vectors/mersenne31_vectors.json -)
(cd lean/open-challenges && lake build)
```

---

## Governance, Security & License

- **Values:** [`CONSTITUTION.md`](./CONSTITUTION.md) · **Architecture:** [`ARCHITECTURE.md`](./ARCHITECTURE.md) · **Incentives:** [`INCENTIVES.md`](./INCENTIVES.md) · **Payout Ledger:** [`LEDGER.json`](./LEDGER.json)
- **Contributing:** [`CONTRIBUTING.md`](./CONTRIBUTING.md) · **Security & Executable Red-Team Policy:** [`SECURITY.md`](./SECURITY.md)
- **Mining fairness:** [`docs/mining-fairness.md`](./docs/mining-fairness.md) · **Using our names:** [`docs/names.md`](./docs/names.md)
- **License:** Dual-licensed under [`MIT`](./LICENSE-MIT) OR [`Apache-2.0`](./LICENSE-APACHE), enforced strictly via [`deny.toml`](./deny.toml).
