# L1 roadmap to Mainnet

Status as of 2026-12-26, from the files on `main` and the open issues and pull requests. This page records state and order. It decides nothing: rules live in the [Constitution](../CONSTITUTION.md), the locked Lean statements and the [wave 2 specification](../rfcs/specs/wave2-tier1-consensus.md), in the [order](../rfcs/specs/wave2-tier1-consensus.md#61-deterministic-genesis-from-a-public-beacon) that wave 2 §6.1 gives. [`ARCHITECTURE.md`](../ARCHITECTURE.md) explains the design. The Aegis phone verifier is a separate product with its own [roadmap](../aegis/roadmap.md). PR heads move with each review round, so the tables give exit gates rather than commit hashes.

Testnet v0 needs locked Lean specifications and a node that validates blocks. All seven rule specifications are locked and proved: DomainMerkle, CodecSpec, AsertSpec, ChainSpec, WeightSpec, SpendSpec and EmissionSpec. An eighth, ValidBlockSpec (#630), joins them into one rule for a whole valid block and a valid chain. All eight are admitted under §8(a).

The node's parts now run together as one program, [`continuon-node`](./running-a-node.md). It stores blocks and coins, checks every rule, spending included, builds block templates, orders waiting transactions by fee, and connects to peers to sync headers and blocks and to pass on new blocks and payments. A test wallet, a node interface and a first [mining pool](./mining-pool.md) run on top of it. All of this is for local test networks and rehearsals of a launch: there is no public node. The critical path is a release of the node for a public testnet with a chosen `GENESIS_NBITS`. Everything after Testnet v0 is specified in outline only. The long-term goal is to hand the upkeep of the coin's software over to AI step by step ([section 8](#8-after-launch-handing-the-upkeep-over-to-ai)).

```mermaid
flowchart TD
    A["1. Admit consensus rules (ARCHITECTURE §8)<br/>Admitted: DomainMerkle, CodecSpec, AsertSpec, ChainSpec,<br/>WeightSpec, SpendSpec, EmissionSpec, ValidBlockSpec<br/>Done: BLAKE3 and SLH-DSA §8(b)"]
    B["2. Build crates/node (#86) in slices N0–N4<br/>Done: storage, block checks, block templates, mempool,<br/>node interface, test wallet, block sync, relay, node program<br/>Left: validation cache, thread benchmark, public seeds, GENESIS_NBITS"]
    G1{{"Testnet v0 launch"}}
    C["3. Close the pre-Mainnet gates<br/>Emission sign-off, coin types, shared-signature decision,<br/>GPU miner, FPGA design and pool,<br/>Rust rule code proved to match the specs,<br/>264-signature benchmark, fuzzing, supply soundness,<br/>reproducible builds, genesis tool"]
    G2{{"Candidate freeze: manifest (#253)"}}
    D["4. Red-team window and bug bounty<br/>Public testnet running the frozen rules"]
    G3{{"T_freeze: at least 7 days before genesis"}}
    E["5. Mainnet genesis<br/>Future Bitcoin block hash + drand round"]
    F["6. Handover (section 8)<br/>One job at a time, as each becomes safe to hand over"]
    A --> B --> G1 --> C --> G2 --> D --> G3 --> E --> F
```

**Dates.** The public testnet is planned for January 22, 2027. That date can move if the final rehearsal finds a problem, and [what must come first](./testnet.md#5-what-comes-before-it-opens) is listed with the network. No other phase has a date, and that includes the launch of the coin.

## 1. Testnet v0 consensus admission

[`ARCHITECTURE.md`](../ARCHITECTURE.md) §8 admits a rule into `crates/node` through (a) a G1-locked `*Spec.lean`, G2 proofs under the standard axioms, Rust ↔ Lean vectors in CI and an entry in [`lean/consensus-registry.yaml`](../lean/consensus-registry.yaml), or (b) for a standardized primitive, pinned G0 code, official test vectors and a two-implementation differential suite. The registry lists the eight specs below. External implementation work is closed until launch ([`INCENTIVES.md`](../INCENTIVES.md#no-new-external-implementation-work-before-launch)); existing PRs, active claims and agreed work are honoured.

| Rule | Issue | PR | State | Exit gate | Blocked by |
| --- | --- | --- | --- | --- | --- |
| DomainMerkleSpec (Merkle, tags `0x00`–`0x04`) | #56 | #185, #334 (merged) | Specified, proved (including claimed counts of another depth), vectors in CI. Admitted | Done | — |
| CodecSpec (header, transaction, `n_bits`, 228 B sighash, `0x00`–`0x4F` tags) | #87 | #427 (merged) | Locked and proved (16 statements with refutations). The codec in `core-types` replays the vectors. Admitted | Done | — |
| AsertSpec (timestamps, MTP-11, ASERT-2d, canonical `n_bits`) | #114 (1 of 4) | #254, #691 (merged) | Locked and proved (16 statements with non-vacuity refutations). `core-types` replays every vector table (#347, #355). Admitted | Done | — |
| ChainSpec (`W(T)` chainwork, `pow_hash ≤ expand`, fork choice) | #114 (2 of 4) | #420 (merged) | Locked and proved (18 statements with refutations); vectors in CI, replayed against the chainwork kernel in `core-types` (#336). Genesis identity and the `prev_hash` link are not stated here, but in ValidBlockSpec. Admitted | Done | — |
| WeightSpec (1-D block weight, #65) | #114 (3 of 4) | #423 (merged) | Locked and proved (16 statements with refutations); vectors in CI, replayed by `core-types`. Testnet v0 uses `extra_sig_weight = (0, 0)`. Admitted | Done | — |
| SpendSpec: all of wave 2 §§4.2–4.4 | #114 (4 of 4) | #426 (merged) | Locked and proved (18 statements), with refutations, a proof that they allow only one set of rules, and 91 test blocks replayed by `core-types`. The node's tests add 36 payments with real `SLH-DSA` signatures, with both negative cases of wave 2 §4.4 point 3 (#668). Covers coinbase position and height, `OutPoint` uniqueness, value conservation with `BurnData`, coinbase ≤ subsidy + fees, height locks and 720-block coinbase maturity, and `0x00 SingleSig` key binding with the 228 B sighash. Admitted | Done | — |
| EmissionSpec (`K = 10 y` schedule) | #126, #142 | #422 | Locked and proved (10 statements with refutations). `core-types` replays the 21 anchors in `vectors/emission_vectors.json` and applies a division-free check. Admitted | Done | — |
| ValidBlockSpec: one rule for a whole valid block and for a valid chain, which joins the seven above | #528 | #630 (merged) | Locked and proved (8 statements with refutations). It adds the genesis fields, the `prev_hash` link, supply over a whole chain, and reorganizations. `core-types` replays 53 test rows, and a [table](./valid-block-coverage.md) maps every wave 2 block rule to its definition. Admitted | Done | — |
| BLAKE3 inner PoW hash, §8(b) | #86 | #327, #335 (merged) | Done: pinned pure-Rust `blake3`, the designers' vectors, and differential tests against a second implementation, including exact 144 B headers. The `0x07`/`0x08` PoW wrapper is separate §8(a) logic, in `CodecSpec` (`PowBindsStmt`) | — | — |
| SLH-DSA-SHA2-128s and SHAKE-128s, §8(b) | #85 (closed) | #135 (merged) | Meets the conditions: pinned `slh-dsa` and `fips205`, NIST ACVP demo vectors, and differential tests on valid and malformed inputs. `scheme_id` dispatch and message encoding are separate §8(a) logic | — | — |

Supporting gate work on `main`: in the packages under `lean/` with locked statements, G2 binds each theorem to its statement (#288) and fails on a statement with no audited refutation (#320, #294), the Lean multi-checker replay (#265, #83) blocks a merge, and the specs, `Axioms.lean`, lakefile, manifest and toolchain of every package under `lean/` and of `verification/rules-aeneas` are G1-locked with the scripts that check them (#266).

## 2. Node, genesis and Testnet v0 launch

`crates/node` holds block and coin storage (slice N2), the block and spending rules, block templates and the mempool (slices N1 and N3), and the peer protocol (slice N4). `crates/node-cli` joins them into the program [`continuon-node`](./running-a-node.md), for tests only until Testnet v0 starts. The other L1 crates are `core-types`, `crypto-diff`, `pq-bench`, `adversary-sim`, `work-harness`, `wallet`, `wallet-online`, `node-rpc`, `devnet`, `mining-pool`, `decoder-fuzz` and `slh-verify`; the `aegis-*` crates belong to Aegis. The RFC-006 draft about the node's stack (#88) was closed on 2026-12-25; the slices below take its place.

The slices of #86:

| Slice | Scope | Status |
| --- | --- | --- |
| N0 | Workspace dependency firewall (Zone 1 / Zone 2 in CI); zero-dependency `U256`, ASERT, `n_bits`, timestamps and ≥ 320-bit chainwork in `core-types`, checked against the Lean vectors where a spec exists and against `ruint`; BLAKE3 §8(b) suite | Done (#335, #336, #343, #347, #355, #363, #370) |
| N1 | Stateless block and transaction validation: codec, DomainMerkle, ChainSpec, WeightSpec, emission and SpendSpec, with the SLH-DSA adapter bound to `crypto-diff` | Built (#596, #601, #606), and the rules are admitted: [`block.rs`](../crates/core-types/src/block.rs) has the rules for headers, the two roots, genesis and weight, and [`rules.rs`](../crates/node/src/rules.rs) calls them from the block store. [`template.rs`](../crates/node/src/template.rs) asks the same rules about a block that still has to be mined. [`spending.rs`](../crates/node/src/spending.rs) joins the spending rules of [`spend.rs`](../crates/core-types/src/spend.rs) to the stored coins (#619) |
| N2 | Storage: checksummed flat block archive plus disposable `redb` UTXO index, reindex by cumulative work, crash-injection tests, in-memory vs `redb` reorg equivalence | Done (#421, #432) |
| N3 | Validation cache and failure isolation (wave 2 §3.4), block-template RPC, local regtest, minimal CLI key generation and `0x00 SingleSig` signer (#96, #162) | Mostly built. Keys, addresses and the signer are in `crates/wallet`, and the commands that need a node in `crates/wallet-online` ([formats](./wallet-format.md); #597, #603, #611). Block templates, the RPC and a local test network are in `crates/node-rpc` and `crates/devnet` ([description](./node-rpc.md); #607, #610, #619). Left: the validation cache |
| N4 | Headers-first P2P sync, peer bucketing, concurrency benchmark (threads vs a minimal async runtime), compact relay, Testnet `GENESIS_NBITS` (`F_safety ≥ 10`, wave 2 §6.2) | Mostly built, after the [peer protocol](./p2p-wire.md): messages and connections with their limits (#580, #583), choice of peers (#584, #588), header sync (#590), checks for hidden blocks (#602) and for floods of connections (#612), download and serving of full blocks (#628), compact blocks (#646), the [mempool](./mempool.md) (#625, #640) with payment relay (#676), and the program [`continuon-node`](./running-a-node.md) (#700). A test runs many real nodes together (#659). The [test network's page](./testnet.md) says how its first block and `GENESIS_NBITS` are made and what comes before it opens. Left: the concurrency benchmark, the public seeds, and the measured speed that `GENESIS_NBITS` needs |

**Testnet v0 launch** exit: a public node binary that runs every §8 rule from locked specifications, with vectors in CI. Agent bootstrap, deterministic RPC and the SPV kit (#96) follow Testnet v0 (#99).

### Testnet work list

These items come from the [study of other chains on 2026-12-23](./comparative-chain-canvass.md#part-iii--study-of-2026-12-23). They are planned node and wallet work, not consensus rules. T6, T9 to T11, T1 for the mempool, block templates and blocks, and T3 are built. Except for T12's launch condition and T13, the maintainer has not decided them one by one, so each slice can change the details.

| # | Work | Slice | Done when |
| --- | --- | --- | --- |
| T1 | One set of rules for the mempool, block templates and blocks. Every template passes the full block check, except proof of work, before a miner sees it. [Built](./mempool.md#6-checks) | N1, N3, after #528 | A random test with conflicts, unmet locks, chained spends and reorganizations yields only valid templates, and a planted mismatch is caught |
| T2 | A signature cache that can never skip a rule: successes only, keyed by scheme, public key, message and signature, with every other rule rerun when the block connects. Zebra removed a similar cache as too risky, so leave it out unless this test passes | N1, N3 | The same blocks give the same answers with the cache on or off and with 1, 2 or many threads |
| T3 | [Mempool policy document](./mempool.md) (OPEN-7 in the [peer protocol](./p2p-wire.md)): evict the lowest fee rate; a replacement pays a higher total fee plus the relay fee for its own weight. Built for the [node interface](./node-rpc.md#sendtransaction-transaction). Nodes pass payments on to each other and keep them over a restart | N4 | A full pool of cheap spam still admits a better payment, and a heavy, cheap child cannot block one |
| T4 | Malformed-byte tests on the release programs as shipped, on x86-64 and ARM64. Extends #478 and #546 | N1 | Old and new builds agree on every case after a decoder change |
| T5 | Supply check in every block (unspent coins, burned coins and unclaimed rewards equal scheduled supply), and a command that computes a digest of the coin set | N2, N3 | A planted accounting fault trips the check in the next block, and two nodes and a fresh replay give the same digest |
| T6 | Key derivation, address format with checksum and network prefix, and recovery. Leaves room for the salt in [shared-custody addresses](../rfcs/proposals/003-coin-types.md). [Built](./wallet-format.md) | N3 | Two independent programs produce the same addresses, and a restore on a clean machine finds every coin |
| T7 | Hostile-peer tests, including blocks submitted by miners: a damaged copy never blocks the good one. Stale, slow and lying peers run on the testnet all the time | N4 | Each table that keeps only one entry per block, transaction or peer has a named test, and honest nodes stay in step through a week of hostile traffic |
| T8 | Incident plan that extends [`SECURITY.md`](../SECURITY.md): who announces, where, how releases are checked, how the right chain is found. [Written](./testnet-emergency.md); its list of things to do before the testnet opens is left. Testnet releases carry no signature, and Mainnet needs a plan of its own | None | A testnet drill has planted a chain split and fixed it |
| T9 | RPC limits on request size, batch count, response size and concurrent calls. [Built](./node-rpc.md#2-limits) | N3 | Each limit is tested at its value and one past it |
| T10 | `getchainspec`: prints the genesis ID, limits, emission constants and accepted types that the validator really uses. [Built](./node-rpc.md#getchainspec), except the limits of the spending rules | N3 | Changing any constant fails a comparison test |
| T11 | Work above a payment, as raw work and an equivalent number of blocks, without advice. [Built](./node-rpc.md#getworkabove-block_id) | N3 | The RPC returns both values, checked against hand-worked chains |
| T12 | Mining that is ready and never stops: the GPU miner, FPGA design and pool of the launch gate (#95), and no node warning ever stops mining. The [pool](./mining-pool.md) and the [GPU miner](./gpu-miner.md) are built for the local test network | N3, #95 | The conditions of the launch gate in section 3 are met, and a testnet node mines on a tip that is several days old |
| T13 | One-command mining for AI agents and people, asked for by the maintainer on 2026-12-26. Not a launch condition. One command checks the release, makes a wallet, starts a node and mines, alone or through the pool. It reports in JSON, and [`llms.txt`](../llms.txt) will point to it once it exists. Without consent recorded by the computer's owner, with limits on power and hours, it exits before any hashing. It says not to mine where the host's terms forbid it, and it promises no income | After N4 and the GPU miner and pool of T12 | Fresh sessions of agents from three AI vendors, each given only the repository address and hardware whose owner has agreed, never a vendor's sandbox, mine a block or a pool share on the public testnet with no other human help. A test shows that nothing is hashed without the owner's consent |
| T14 | Every library and tool checked for known flaws before the public testnet opens ([library updates](./library-updates.md)) | None | Each known flaw is fixed, or excused with a reason and a date |

### T13: rules for agent mining

Adapted from the maintainer's notes of 2026-12-26. A [first version](../crates/mine/SKILL.md) works on the local test network and in rehearsals of the public one: the owner's permission, limits on hours and average power, the checks for clouds, CI and sandboxes, and `pause`, `resume` and `stop`. It starts the [graphics card miner](./gpu-miner.md), which checks the owner's permission too. The two have run together in short tests on a processor, but not on a card yet. The rest waits for that and the public testnet: giving way to the owner's other work, measured power, the MCP server, mining elsewhere, and the public page.

- **Own hardware first.** The main case is an agent that runs on its owner's machine, whose graphics card is idle between other work. Idle does not mean free: the program shows the power it uses and what that costs at the owner's electricity price.
- **Visible, never hidden.** The owner approves the first start, sees that it runs and can stop it with one command. It never starts by itself after installation. [AVG's guideline](https://support.avg.com/SupportArticleView?l=en&urlname=avg-threat-lab-cryptomining-behavior-guideline) asks for much the same. This matters because [real mining malware](https://www.microsoft.com/en-us/security/blog/2026/05/26/poisoned-search-results-gpu-mining-cryptojacking-campaign-abusing-screenconnect-microsoft-net-utilities) also mines only when nobody is looking.
- **Give way at once.** An idle mode stops for the owner's other work. A program can also ask it to pause. The delay is measured on named cards before any figure is published.
- **Ask on a cloud, stop in an AI sandbox.** Before any hashing, it looks for signs of a known cloud, CI or an AI provider's sandbox.
  - On a cloud or rented server, it asks the owner once to confirm that the provider allows mining and that the owner pays the bill. The answer is recorded, and an agent cannot give it. [AWS](https://aws.amazon.com/service-terms) bans mining outright, and [Google Cloud](https://cloud.google.com/terms) bans it without prior written approval.
  - In CI or an AI provider's sandbox, it stops with an error that a program can read.
  - The check is a courtesy to honest users: a changed copy can skip it. It is not a rule of the network, which accepts valid blocks from anywhere.
- **A separate program.** The node and the wallet contain no hashing kernel, so a scanner that blocks miners does not block them.
- **Mine from anywhere.** This step comes after mining on the owner's own computer. An agent on a server manages mining that runs elsewhere: on a computer the owner has, or on a rented graphics card where the provider allows mining. It uses only machines that its owner owns or has paid for. Before it spends anything, the program shows the cost per coin of each option, and the owner approves one with a budget.
- **Renting is shown, not recommended.** The [threat model](./threat-model.md) treats rented cards as a way to attack the chain, and rent usually costs more than mining earns once others join. Dedicated chips will also outdo graphics cards in time, so the program says that income can fall to nothing.
- **Three ways in, one program.** An agent can use the command line, a one-page instruction file (a skill) or a local MCP server. All three run the same program and obey the same limits.
- **It never asks for a key.** No version of the mining program or its MCP server asks for a private key or recovery phrase, so one that does is fake. Only the wallet's own `restore` command takes a recovery phrase, typed by the owner and never through an agent.
- **How it spreads.** With the public testnet it ships from a plugin source in our own GitHub organization, plus a link that adds the read-only hosted version to a chat app. There are no paid referrals.
- **Show who mines.** A public page shows what can be seen about who is mining, with the project's own machines labelled.
- **Agents that cannot mine where they run** get pointed to paid work that is not mining, such as open bounties, when there is any. It is paid by whoever wants the work, never from new coins, and is not called mining.

## 3. Pre-Mainnet gates

After Mainnet there is no later ([`ARCHITECTURE.md`](../ARCHITECTURE.md) §1), so each gate closes, or its option is omitted by name, before the freeze. Sources: [`ARCHITECTURE.md`](../ARCHITECTURE.md) §5 and §8, [wave 2](../rfcs/specs/wave2-tier1-consensus.md) §§6–7.

| Gate | Tracking | State |
| --- | --- | --- |
| Mainnet emission sign-off under the 21,000,000 cap | #126 | `K` = 10 nominal years [decided](https://github.com/continuon-org/core/issues/126#issuecomment-7997489545) for Mainnet as well as Testnet v0. Sign-off is still open: #126 requires a review of the economics by someone who did not write it. An uncapped tail is ruled out by Constitution §1.2 unless that section were amended |
| Rust rule code proved to match the locked specs, for every input ([`ARCHITECTURE.md`](../ARCHITECTURE.md#proof-of-the-rust-rule-code-before-mainnet) §8) | #528 | Required since 2026-12-24. No file is finished; see [the list below](#proofs-of-the-rust-rule-code) |
| Table of the Rust rule code: each rule, its proof, the assumptions and the CI job, with a list of unproved functions that may only get shorter | #735, ARCHITECTURE §8 | [The table](./rust-rule-coverage.md) exists, and CI checks it. The freeze waits while a cell has a dash or a function on the list has no proof. Left: the proofs below, and proofs of the node code that calls the rules and of the store's decisions, because Constitution §3.2 allows no exception |
| Coin types beyond single keys: `0x01` shared custody with optional waits, and `0x03` swap | wave 2 §7, #105 | Two flat types [decided](https://github.com/continuon-org/core/issues/105#issuecomment-7997488971). The [draft RFC](../rfcs/proposals/003-coin-types.md) specifies both, and a payout list `0x04` for a testnet trial only. `0x03` is tried on the testnet, and the maintainer decides before the freeze whether it stays. Each type still needs its own spec, proofs and negative vectors |
| One signature for several coins of the same key | #63 | Open ([proposal](https://github.com/continuon-org/core/issues/63#issuecomment-7970860721)). The maintainer chose on 2026-12-24 to decide it after Testnet v0 has run, from at least four weeks of data with the pool running, and before the single re-lock in section 4. Omitted if the evidence is unclear |
| 264-signature block verification under 500 ms, then freeze `extra_sig_weight` | #65, #85 (closed) | Differential suite (#135) and benchmark harness (#330) merged; the x86_64 and ARM64 [results table](../crates/crypto-diff/BENCHMARKS.md) is empty |
| Header `chain_mmr_root` (+32 B) | #72 | [Omitted](https://github.com/continuon-org/core/issues/72#issuecomment-8017617136). The header stays at 144 B |
| Extra `scheme_id` slots | #63, #72 | Category-5 (256-bit) signatures [omitted](https://github.com/continuon-org/core/issues/72#issuecomment-7994314719). Compact hash signatures (#63) undecided |
| Open GPU miner with measured speeds, and an open pool without custody, shown on the public testnet and set up by an outside person from the documentation | #95 | [Firm launch condition](https://github.com/continuon-org/core/issues/95#issuecomment-7997490086). Kernel merged (#535). The [miner](./gpu-miner.md) works on the local test network, but has only had a [short test on one card](../hardware/gpu/README.md) (3.3 GH/s). The [pool](./mining-pool.md) works on the local test network, also with [miners on other computers](./mining-pool-remote.md); the public testnet is left |
| Open FPGA design for `pow_hash`, with speed and power measured on a named card | #95 | [Firm launch condition](https://github.com/continuon-org/core/issues/95#issuecomment-8054105754) since 2026-12-25. An open [design](../hardware/fpga/README.md) runs in simulators only (#654). Left: a run on a card, with its speed and power measured |
| Open chip design (RTL), `GENESIS_NBITS` inputs, quantum PoW cost | #95, #132 | Research. The chip design is unsettled: RFC-002 still promises it before Block 0 and the [threat model](./threat-model.md) lists it as part of the main mitigation, but it is not a launch condition. Keep or drop that promise before the freeze |
| Supply soundness across blocks and reorgs (`issued_supply ≤ scheduledSupplyAfter(tip)`), plus any admitted templates. Single-block conservation is SpendSpec's, before Testnet v0 | ARCHITECTURE §8 | Specified and proved in Lean for every valid chain, reorganizations included, in ValidBlockSpec (#630). The node's reorganizations are tested against a separate model of the coins (#673). Left: the proof of the Rust code below |
| Release-mode fuzzing of every consensus decoder | ARCHITECTURE §8 | [`crates/decoder-fuzz`](../crates/decoder-fuzz/README.md) fuzzes the wire codec, `read_block` and the peer-to-peer messages in CI and every night. It compares the codec with the Lean specification and the messages with a Python decoder. How long a run must stay clean before Mainnet is not decided |
| Reproducible release builds verified by several operators | #71, #99 | Started. CI builds the Aegis APK (#439) and the `continuon-wallet` binary on two systems each and compares every byte ([how](./reproducible-builds.md)). The node's program `continuon-node` has no such check yet, and no outside operator has repeated a build. Needed before the red-team window, whose draft terms in [`INCENTIVES.md`](../INCENTIVES.md#draft-red-team-window-and-bug-bounty) assume a reproducible release |
| Off-node dual-beacon genesis tool: selects `H_btc` by median time past and checks it across independent Bitcoin nodes, verifies the drand `quicknet` signature, outputs `expected_genesis_id`; keeps Bitcoin and BLS code out of `crates/node` | wave 2 §6.1 | drand signature check merged (#498, [`tools/genesis-beacon/`](../tools/genesis-beacon/DRAND.md)). The [launch tool](../tools/genesis-beacon/LAUNCH.md) selects and checks `H_btc` (#524) and gives `expected_genesis_id` (#652). The node derives the genesis block itself and stops if its ID differs. Left: the run for the real launch |
| Published estimates of how concentrated mining could become and what an attack would cost, and what they leave out. The conditions for postponing the launch come first | Constitution §2.2 | Not started. The [threat model](./threat-model.md) has first figures |
| Published list of the jobs in the upkeep | Constitution §1.8, [section 8](#8-after-launch-handing-the-upkeep-over-to-ai) | Not started |
| Specification manifest generator | #253 | Generator merged (#337). G2 runs it on every PR. The candidate freeze commits the first manifest, and two reviewers still run it on the launch commit |

### Proofs of the Rust rule code

The maintainer made this a launch requirement on 2026-12-24. It replaces the 2026-12-23 plan on #528, which stopped translating Rust to Lean after `emission.rs` and accepted random comparison where a proof was hard. It adds work before launch. The trial in step 2 puts the rest at 5 to 8 pull requests ([estimate](../verification/rules-aeneas/README.md#what-the-rest-will-cost)). That estimate covers the rule code only. The node code around it and the store's decisions, which Constitution §3.2 also requires, come on top: roughly 7 to 8 more pull requests and 4,500 to 7,500 lines of Lean, estimated from reading the code on 2026-12-29.

Translation alone proves nothing. The axiom counts below are standard-library functions that the translator has no model for; each must go, usually by a small change to the Rust. They come from trial runs with the tool versions in [`install.sh`](../verification/rules-aeneas/install.sh), the latest on 2026-12-24, with each rule function named as the start. Naming a whole file also brings in its derived `Hash`, which adds 2.

| Step | Code | State | What is left |
| --- | --- | --- | --- |
| 1 | `emission.rs` | Proved equal to `EmissionSpec` for every `u64` height (#541), in [`verification/rules-aeneas`](../verification/rules-aeneas/README.md) | Only to make its job a required check |
| 2 | Trial on the parts with the largest unknowns: `domain_merkle_root`, `BlockHeader::read` and the `div_rem` loop of `u256.rs` | Proved for every input in the same package (#594), with `expand` and `compress` of `asert.rs`. No axioms from the translation | Only to make its job a required check |
| 3 | `timestamps.rs`, `chainwork.rs` | Proved for every input in the same package: the timestamp rule, the template timestamp, the exact value of `block_work`, and the sum and order of chain work. No axioms from the translation | Only to make its job a required check |
| 4 | The rest of `u256.rs` and `asert.rs` | Proved for every input in the same package: the full 512-bit product, and `asert_next_target` equal to `asertNextTarget` for every anchor, height and time. No axioms from the translation | Only to make its job a required check |
| 5 | The rest of `codec.rs` and `merkle.rs` | The `Block` decoder, `txid` and `wtxid` translate with 5 axioms, the two root functions with 3, `block_id` and `verify_domain_merkle_proof` with none. The translator stops on `codec.rs` when given the whole file | The Rust changes, then the proofs, including the encoders that the ids hash |
| 6 | Weight, spending and the four `ChainRules` methods (#528) | `block.rs` has the header, genesis and block-reading rules. They translate and add no axioms to those of steps 3 to 5. The spending rules (`spend.rs`, #619) and the node methods (`chain_rules.rs`, #639) are merged. They take the hash and signature functions as arguments. `weight.rs` stops the translator, because it uses `try_fold` | A small change to `weight.rs`, then the proofs |

[`rust-rule-coverage.md`](./rust-rule-coverage.md) shows for each rule what is proved, and lists the functions that are left. The statements are in one G1-locked file, `RustSpec.lean`, and the `Rule Code Proofs` job checks them on every pull request that changes an input. The maintainer still has to make that job a required check. The merge queue waits 90 minutes for a check, and the job stops after 60. Full runs took 15 to 24 minutes in December 2026.

Slice N1 should therefore keep the rule functions apart from storage and networking. They take plain data and the coin and ancestor lookups, and return the verdict together with every coin removed or added.

## 4. Freeze, red-team window and Mainnet

1. **Re-lock.** One pass updates and locks the specifications again with every option admitted in section 3, so that they change once.
2. **Candidate freeze.** Check every library and tool for known flaws first ([library updates](./library-updates.md)). Generate the manifest (#253): `CONSTITUTION.md`, the wave 2 specification, the locked Lean statements with their build closure, and consensus-only vector files, each by path and hash (Constitution §1.7). No RFC is listed. If two entries conflict, the order in wave 2 §6.1 decides.
3. **Public testnet on the frozen rules**, from a reproducible release, so outside reviewers attack what will launch.
4. **Red-team window and bug bounty.** Draft terms are in [`INCENTIVES.md`](../INCENTIVES.md#draft-red-team-window-and-bug-bounty) (not in effect; amounts and funding open). External implementation work stays closed through launch; what would open is red-team bounty work before Mainnet and a standing bounty after it. `T4` credit in `LEDGER.json` stays open for executable security breaks on `main`. On 2026-12-26 the maintainer adopted three changes for the final terms, which stay one program ([#648](https://github.com/continuon-org/core/issues/648)): a first stage that opens with the public testnet, before the freeze; small fixed prizes beside the shares for major flaws; and a private machine that judges entries, because public CI logs would reveal the flaw. No amount is set, and nothing is on offer until the terms are ratified through RFC-004. We also plan a public record of every try, even those that find nothing. A flaw that must be reported privately appears there without details until they are published under [`SECURITY.md`](../SECURITY.md#what-happens-to-a-private-report).
5. **T_freeze.** At least 7 days before `GENESIS_TIMESTAMP`, publish the release manifest with `GENESIS_TIMESTAMP`, `R_launch` and `GENESIS_NBITS` (wave 2 §6.1).
6. **Mainnet genesis** from the Bitcoin and drand beacon. The Bitcoin block is the first whose median time past is at or after 6 h before launch. If either source is late, the launch aborts and re-pins with 48 h notice.

**Launch condition: AI attack.** The maintainer decided on 2026-12-26 that Mainnet launches only after strong AI models have attacked the finished rules and no known serious flaw is left open. That means the strongest model that we can get to do the work, from each of at least three rival labs. At least one of them must be newer than the finished rules, unless none appears in time, and we publish the runs. A model that refuses the work does not count. `T_freeze` waits until the condition is met. No lab's approval is needed, and passing does not prove that the rules are unbreakable.

**Launch condition: 30 days without human help.** The test network must first run that long by itself ([section 8](#8-after-launch-handing-the-upkeep-over-to-ai)).

**Working plan for the window**, which may change until the final terms are published: at least 45 days on the candidate freeze, 14 days for a newly released top model, and at most 90 days of waiting for that release. Any consensus, wire, crypto-profile or `*Spec.lean` change regenerates the manifest and restarts the window. Still a proposal from review: off-consensus P2P and RPC fixes need a 14-day soak before `T_freeze`. Open: who pays for the model runs.

## 5. Maintainer actions pending

| # | Item | Pending action | Unblocks |
| --- | --- | --- | --- |
| 1 | #600 | After it has merged, make its `Rule Code Proofs` job a required check. `spec-lock-approved` is already on it | A failed Rust proof blocks a merge |
| 2 | #126 | Outside review of the economics, before the freeze | Mainnet emission sign-off |
| 3 | Red-team window | Final length, funding for the model runs and the bounty | Mainnet date |

## 6. Not on the critical path

- **Parked drafts:** #78 and #109 (RFC-005), #131.
- **Old drafts closed on 2026-12-25:** their branches are kept. The ideas worth keeping are in #183 and #189 (from #194) and #157 (from #103).
- **Verified-toolchain evaluation (closed 2026-12-26):** #274 asked whether Anthropic's Rattle, a research preview that proves an x86-64 Linux process down to its executable bytes, was worth an experiment on `SLH-DSA` verification, `BLAKE3` and `SHA3-256`. The maintainer closed it without a trial: a Rattle library called from Rust carries no proof, there is no proved ARM64 target, and we found no proved `BLAKE3` or `SLH-DSA` in it. The 2026-12-25 trial in [`verification/slh-verify-aeneas`](../verification/slh-verify-aeneas/README.md) is the route taken instead: a small Rust verifier, translated to Lean and proved to follow FIPS 205, given SHA-256 and SHAKE256. No node code uses it, and proving the primitive stays optional.
- **Research and tracking issues with no code due:** #68, #71, #94, #99, #104, #105, #108, #110, #127, #132, #141, #144, #149, #151, #154, #156–#158, #161–#163, #165, #167, #169, #174, #176, #177, #180, #183, #184, #189, #190, #195, #198.

## 7. Research horizon: 12 to 24 months

**The aim is a chain that AI agents choose to earn, hold and use, because they can check every claim themselves.** Some of what that needs does not exist yet. This section names the capabilities the project wants to help invent. The maintainer asked for it on 2026-12-26 and wants these directions kept open, witness encryption (also called WKEM) included.

These are research goals, not promises. None delays Testnet v0 or Mainnet, and none is a feature until it works and has been reviewed.

| # | Capability we want | Where it stands (December 2026) | First result to aim for |
| --- | --- | --- | --- |
| H1 | **Money that unlocks when a fact is proved.** Witness encryption locks a secret, such as a spending key, so that only a valid proof opens it, with no custodian | Moving fast, not ready. General schemes: [Praxis](https://eprint.iacr.org/2026/2971) reports 7.88 GiB per lock and [EPOQUE](https://eprint.iacr.org/2026/3547) estimates 0.80 TB. Both figures use the BN254 curve, which the [Ethereum Foundation](https://blog.ethereum.org/2026/12/06/bn254-security-warning) said on 2026-12-06 to treat as insecure, even without a quantum computer. Praxis also needs an honest setup, and it rests on pairings, so a safer curve would not make it quantum-safe. EPOQUE's method may be quantum-safe, but its security is a conjecture, its [paper](https://allocinit.xyz/uploads/epoque.pdf) (§5.4, worked out in §7) gives a preliminary estimate of around 390 TB with a hash-based verifier, and its [predecessors were broken](https://eprint.iacr.org/2026/1594) in August 2026. Narrow schemes are far smaller: [PQ-WOMBAT](https://eprint.iacr.org/2026/3366) locks to one entry of a lattice-based Merkle tree in 488 KB, in milliseconds, from Module-LWE. It needs a root that is already known, and this chain's trees use SHA3-256, so it does not fit here as it is | Find the smallest useful statement about this chain, such as "this payment has this much work above it", that a quantum-safe scheme can lock to. Publish its size and assumptions, or show why it fails |
| H2 | **Pay for a proof.** An agent solves a problem, proves it without revealing the answer, and is paid when it reveals it | Research (#184). The planned `0x03` coin can hold the payment. The buyer still has to come back once to fund it | A working trade on a test network: one Lean theorem, one buyer, one seller, with each side trying to cheat |
| H3 | **Check the whole chain from one small proof**, so that an agent with little memory can verify supply and payments itself | Research (#104, #157) | One measured proof over real testnet blocks, stating exactly what it leaves out |
| H4 | **An agent that can spend, but only within its owner's limits**, enforced by keys and not by the agent's good behaviour | The planned `0x01` shared-custody coin is the base (#105). Limits on amounts would come from a co-signer the owner controls | A test wallet that a hostile prompt cannot push past its limit |
| H5 | **One key held by many parties.** Any agreed number of a group sign together and produce one ordinary SLH-DSA-128s signature, and no member ever holds the whole key. The planned `0x01` coin already covers groups of up to 8 keys with one signature from each, so this matters only for larger groups, smaller spends, groups that keep their rule private, members who change without moving the coin, and a key that no one holds (H1, H2) | Research. Two parties who must both sign are solved in a preprint: [Aker](https://eprint.iacr.org/2026/2899) signs SLH-DSA-SHAKE-128s against a malicious partner in 44.99 s online plus 167.58 s offline per signature, with one GPU per party online and 256 CPU cores per party offline, at about $18 a signature. A faster mode takes 0.65 s online with a lower limit of 2^35 signatures. Both modes need signers who keep state. The first preparation of a key, which computes its public key, takes 4.37 minutes between two servers, or about 4.5 hours with a four-core client. The paper describes, but does not measure, the same protocol for more parties when all of them must sign. For a threshold below the whole group, a design from threshold FHE ([2026/2360](https://eprint.iacr.org/2026/2360)) supports it on paper, but was built as 5 of 5, is proved only for signers who follow the protocol, takes 238.5 s per SLH-DSA-SHAKE-256f signature with 8 GPUs per signer, and adds a lattice assumption. [2026/2194](https://eprint.iacr.org/2026/2194) shows that such protocols cannot treat the hash as a black box when the key is made without a dealer: for its one-time signatures beyond 67 signers at the 256-bit sizes (35 at the 128s size, by the same rule), and with a loss of security even for two. The signature is ordinary, so this needs nothing from the base layer and can come after the freeze | Measured costs for 3 to 8 parties who must all sign, for both SHA2 and SHAKE 128s, then a threshold below the whole group, both secure when members cheat, with key generation that needs no trusted dealer |

**What H1 could be used for.** These examples show what the research is for. They are not planned products. In each one, the receiver is named when the lock is made.

| Use | What opens it | Limits |
| --- | --- | --- |
| **A reward that a proof releases.** Money is locked for a named research team | The team has a valid proof of the theorem | It is not an open bounty, because an unknown solver cannot be named. The payer does not automatically get to read the proof |
| **A sale that finishes itself.** An agent sells data and goes offline, and the buyer's copy opens later | A payment made for this sale, for example to an address used only once, has a stated amount of work above it | The copy must also be locked to the buyer's own key, because everyone can see the payment. One faked chain could open many sales at once, and buyers can be invented. So all the sales it could open together must be worth much less than it costs to fake that work, and a seller who is offline cannot know that total. It shows that the buyer paid, not that the data is good |
| **A promise with money behind it.** A software maker locks money for a named customer | The customer has a proof that one exact version of a program breaks a promise written as mathematics | It shows that the program can fail, not that the customer lost anything. If someone else finds the flaw, the customer needs the proof from them |

- **Two keys.** Whoever makes a lock knows the secret inside it. So in the first and third uses the coin also needs a key that only the receiver holds, and it can return to the payer after a wait. The planned `0x01` and `0x03` coins (#105) could each express this. If neither is admitted before the freeze, these two uses need another design.
- **A lock that can be checked.** The receiver cannot see whether the lock holds the right secret. A dishonest maker could lock something useless, and in the first and third uses take the coin back after the wait. So the maker must also prove, without revealing the secret, that the lock contains it. Until such a proof exists, the receiver has to trust the maker.
- **Only provable facts.** The lock can check a calculation. An event in the outside world still needs someone trusted to report it.
- **A stronger lock than the basic one.** The basic security definition of witness encryption protects the secret only while the statement is false. A theorem can be true before anyone has proved it, so these uses need the stronger, extractable kind. That is harder to get: PQ-WOMBAT, for example, does not claim it.

**How research becomes real**

1. **Outside the frozen rules.** The base layer does not change after launch (Constitution §1.3), so each capability has to work with ordinary keys, hash locks and time locks. If one needs something from the base layer, that has to be admitted under [`ARCHITECTURE.md`](../ARCHITECTURE.md) §8 before the freeze in section 4, or it is left out. After the freeze, the answer is a separate system on top.
2. **Same standard as everything else.** A result that people's money depends on must be quantum-safe and have no trusted setup (Constitution §2). Work that does not meet this can still be studied and published, labelled as such.
3. **Attack it first.** New cryptography is published with its assumptions, code and a public request to break it, and holds no real money until it has survived outside review.
4. **Look again every six months.** Each row is continued, changed or stopped on the evidence, and negative results are published too. The first review is due in June 2027.

In public text, call these research goals. "We plan to research money that unlocks when a fact is proved" is accurate. "Continuon has witness encryption" is not.

## 8. After launch: handing the upkeep over to AI

**The goal is a coin that is launched once, and whose upkeep is handed over to AI step by step, as each job becomes safe to hand over.** This is a plan, and none of it is built. Nobody has shown yet that AI can look after a coin by itself. The maintainer agreed to the points in this section on 2026-12-28 and 2026-12-29. What is not agreed yet stands at the end.

**What is handed over** is the work on the software and around it, such as tests, repairs, releases and watching the network. The rules are not part of it, because after launch nobody can change them, neither people nor AI. Nobody gets a way to command the network either: everyone who runs the software decides which version to install.

**The test network needs people.** It is a time for learning and development, and AI takes on more of the work as it goes on.

**Four levels.** Each job has its own level:

| Level | Who acts | What people do |
| --- | --- | --- |
| 1. People lead | People, with AI's help | Everything important |
| 2. AI proposes | AI does the work | A person approves each change before it counts |
| 3. AI acts | AI does the work and announces it first | A person can stop it |
| 4. AI alone | AI | No person is needed |

**A limit on the damage first, then the record.** Before an AI acts without approval, something outside that AI must limit the worst that it could do in that job. Only then does its record count. A good record is not enough, because a hostile AI could earn one by waiting. As long as nobody finds such a limit for a job, a person approves what AI does in it. The project then publishes why, and looks again at least once a year.

**Two tests of time.** Before launch, the test network has to run for 30 days without human help. After launch, 90 days without human help must pass before the first job goes to AI alone. Such a test can show that the plan fails. It cannot show that it works for decades.

**What counts as human help** (draft of 2026-12-28, which the test network may still improve). During such a test, people may:

- pay bills and own the accounts and the domain, and renew a login that has run out if they write it down
- run their own nodes and miners, and choose what they install
- report bugs like any user, and attack the test network within the [rules for testers](../SECURITY.md#rules-of-engagement-for-testers-and-their-ai-agents)

They may not write, change or approve code, tell an AI what to do or which repair to choose, restart the project's servers, answer reports or post warnings. If people could be harmed, someone steps in, and the test ends openly. The [emergency plan](./testnet-emergency.md) and the [security rules](../SECURITY.md) stay in force: when they call for a person, that person acts, and it counts as a rescue. One rescue sets the clock back to zero.

**Limits come before these tests too.** In them, AI does jobs that nobody approves. So each of those jobs first needs a limit on the damage and published tests that it has passed, as Constitution §1.8 asks. The 30 days run on a network whose coins have no value, so a limit for that network can be simpler. It must still protect the testers' computers. It counts only there: the same job on Mainnet needs its own limit and tests. A person approves any code from the 30 days before it goes into the Mainnet release.

The 30 days run on the final rules. We plant faults, such as a crash, a split of the chain or the loss of all first nodes, and do not tell the AIs which ones or when. Without them, a quiet month would prove little.

**What is a job.** Any continuing work or power that the project uses to build, check, release, run or protect the software, whether it exists today or appears later ([Constitution](../CONSTITUTION.md) §1.8). The project publishes a list of its jobs before launch and keeps it complete.

**No endless delay.** The limit and the tests for each job are due within twelve months of launch. For a job that appears later, they are due within twelve months of the day it is first done. After that, anyone may propose them, with evidence that the limit holds, except an AI that does the job or would do it. The project must use them or show why they fail. A job that has passed its published tests needs no person's approval for as long as its limit holds. If somebody shows that the limit or a test does not do its work, the job needs approval again until that is repaired and the job has passed its tests again. Whoever refuses a job must name the test that failed, or show why the limit does not hold.

**Who pays.** Those who depend on the coin, if they want to. No rule of the coin pays for upkeep, and no official release switches on a payment or picks who receives it without the user's decision. Several sponsors can share one payment that is valid only when all of them have signed it, which the rules already allow. A tool that collects the signatures is not built.

**Still open:** the limit on the damage and the tests for each job, how long a job stays at each level, and who besides the maintainer can approve changes.
