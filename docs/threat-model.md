# Threat Model — Continuon Layer 1 and this repository

- **Status:** Pre-launch: no coin exists yet, no public network runs, and no funds are at risk. The programs are prototypes for private tests.
- **Purpose:** Who might attack, what must never break, and what we do not defend against. A place to start, not a limit.
- **Aegis has its own model:** [section 8 of its specification](../aegis/phone-verifier.md#8-threat-model-and-claims) and the [eleven promises](../aegis/promises.md). Read both before you review Aegis code. [`aegis/threat-model.md`](../aegis/threat-model.md) belongs to an older design that is on hold.
- **Precedence:** [`CONSTITUTION.md`](../CONSTITUTION.md), [`ARCHITECTURE.md`](../ARCHITECTURE.md) and the specifications win over this page.

---

## 1. System Overview & Critical Assets

### Every program, and where it is covered

`scripts/repo_lint.py` fails if a directory is missing here or a row names one that is gone. Folders of tool settings, such as `.claude`, need no row.

| Directory | What it is | Threats |
| --- | --- | --- |
| `crates/core-types` | Consensus rules | Covered: §2 to §5 (A1, A2, A4, A5) |
| `crates/node` | Block storage, block rules, waiting transactions, network | Covered: §2 to §5 (A1 to A5, P1, P2, P9, P10) |
| `crates/node-cli`, `crates/devnet` | `continuon-node` and a local test network | Covered: §4 (P1, P2, P3, P8) |
| `crates/node-rpc` | Interface for programs on the same computer | Covered: §4 (P3, P4, P9) |
| `crates/wallet`, `crates/wallet-online` | Offline signer, and a wallet that asks a node and signs too | Covered: §4 (P3, P4, P5, P7, P9, P10) |
| `crates/mining-pool` | Pool, its log and audit, local and remote miners | Covered: §4 (P2, P3, P6, P11) |
| `crates/gpu-miner` | Miner for graphics cards, alone or in a pool | Covered: §4 (P3, P6) |
| `crates/mine` | One command that starts a node and a miner within the owner's limits | Covered: §4 (P3, P7, P12) |
| `crates/aegis-check`, `crates/aegis-chain`, `crates/aegis-qr`, `crates/aegis-report`, `crates/aegis-trezor`, `crates/aegis-jni`, `crates/aegis-cli`, `aegis/android` | The Aegis app and command line | Covered: the Aegis model linked at the top |
| `tools/trick-the-judge` | A public challenge: a proof check that strangers try to fool. It runs their code in a sandbox | Out of scope: no program that people run depends on its output. Its README says to use a machine that you can throw away |
| `tools/claim-check` | Tells people and AI agents what backs a claim. A changed copy can give false answers | Covered: §4 (A6, P7) |
| `tools/packages` | Builds the packages for crates.io and PyPI. A changed one reaches everyone who installs it | Covered: §4 (P7) |
| `tools/genesis-beacon` | Values of the first block, of a launch and of a test network | Covered: §4 (P8) |
| `.github`, `scripts` | CI gates, review counting, release builds | Covered: §2 to §5 (A6, P7) |
| `lean`, `verification`, `vectors`, `breaks` | Locked rules, proofs, test vectors and records of fixed flaws | Covered: §3 and §5 (A6) |
| `crates/crypto-diff`, `crates/decoder-fuzz`, `crates/work-harness`, `crates/aegis-trezor-emulator` | Tests of other code. | Covered: §4 (A6) |
| `crates/adversary-sim`, `crates/pq-bench`, `crates/slh-verify` | Simulations, benchmarks and a trial verifier | Out of scope: offline, and used at most by tests |
| `hardware/gpu`, `hardware/fpga` | Open mining designs | Out of scope: the node checks every result. See the first chips in §4 |
| `tools/archive-check`, `tools/block-space`, `tools/codec-check`, `tools/hash-margins`, `tools/hopping-sim`, `tools/launch-numbers`, `tools/node-costs`, `tools/research`, `tools/self-verify`, `tools/timestamp-sim`, `tools/wallet-latency` | Calculators and second readers of our formats | Out of scope: no program that people run depends on their output |
| `models` | Models of protocol rules, checked with Veil | Out of scope: they check a design. No program uses them, and no required check runs them |
| `aegis/payments`, `aegis/trezor` | Test bed, proof trial and Trezor notes | Out of scope: none of it is in the app |
| `docs`, `rfcs`, `lessons`, `benchmarks` | Text and measurements | Out of scope: no program runs from them |

### Critical Assets

1. **The money supply:** at most 21 million coins on schedule, and no spend that creates value.
2. **Hash-only cryptography**, with one encoding per object and a separate domain per use of a hash.
3. **One answer for every node,** in debug and release builds and on every platform, with bounded work.
4. **The checks themselves:** the gates `G0` to `G3`, the credit ledger and workflow tokens.
5. **Keys and payments:** a wallet's seed, and a signer that signs only what its owner saw.
6. **A node's view of the network:** it finds the chain with the most work.

---

## 2. Entry Points & Untrusted Inputs

### Consensus & Decoding Boundaries (`crates/core-types/`, `crates/node/`)

Every caller, block, transaction, proof and signature is hostile: any length, trailing bytes, second encodings, indices out of range, overflow. A Merkle `leaf_count` that comes with a proof is hostile too.

### Programs people run

Hostile too: every byte and address from a peer; requests to a local interface; signing requests, wallet and scan files, typed addresses and a node's answers; every message between a pool and its miners, and a pool's log; launch values; and a node's files after a crash or a full disk.

### Public Fork PRs & Supply Chain (`.github/workflows/`, `scripts/`, `Cargo.toml`, `lean/*/lakefile.*`)

Everything in a fork's pull request is hostile: code, text, branch name, dependencies and build scripts. CI runs that code, its workflow included. Read-only credentials limit the damage, but its verdict cannot be trusted.

---

## 3. Trust Boundaries

### Boundary 1: Wire Input → Consensus Primitives

- Every consensus check runs in **both debug and `--release` builds**, never only in a `debug_assert!`.
- Every decoder of [`mersenne31.rs`](../crates/core-types/src/mersenne31.rs) values calls `from_canonical`, which rejects `a >= P`. `canonicalize` is for internal arithmetic only.
- `verify_domain_merkle_proof` in [`merkle.rs`](../crates/core-types/src/merkle.rs) does **not** check `leaf_count`: counts of the same tree depth, such as `5` and `8`, accept the same proofs. Callers take the count from committed header or transaction data, never from the prover.

### Boundary 2: Prototype vs. Admitted Consensus Code

[`ARCHITECTURE.md`](../ARCHITECTURE.md#consensus-admission-rule) §8 says how a rule is admitted to consensus. [`consensus-registry.yaml`](../lean/consensus-registry.yaml) lists the admitted ones. All other rule code is a prototype, which no public network may use. Consensus code must never call `merkle::verify_merkle_proof` or `merkle::test_mix_hash`, which use a toy hash for test vectors.

### Boundary 3: Proofs, Locked Files and Pull Requests

- [`AGENTS.md`](../AGENTS.md) §§2 and 3 say what a Lean package must pass, which files are locked and that no secret is ever committed. `G1_GLOBS` in [`scripts/check_review_passes.py`](../scripts/check_review_passes.py) is the full list of locked files. Rust must give the same answers as every file in [`vectors/`](../vectors/).
- A gate stops a hostile pull request only if its workflow and its checker come from a **trusted base ref** and treat the pull request as data.

---

## 4. Adversary Model (Aligned with `ARCHITECTURE.md` §2)

[`ARCHITECTURE.md`](../ARCHITECTURE.md) §2 has the targets and the evidence for A1 to A5.

| ID | Attacker | Threat | Defence |
| --- | --- | --- | --- |
| **A1** | **Rented computers** (cloud GPUs or FPGAs) | Rewriting recent blocks for the price of a few hours, above all at launch | `BLAKE3` inside `SHA3-256`, so that chips for other coins do not fit; a hard first difficulty; cost model in `a1_rental.rs` |
| **A2** | **A split network,** with 40–60% of the hashrate cut off | Difficulty that stalls or overflows, or chains that do not rejoin | 256-bit difficulty arithmetic, `MTP-11` timestamps, `a2_partition.rs` |
| **A3** | **Slow or distant links** | Lost blocks push mining towards a few well-connected places | A block every 120 s, at most 2 MiB, compact relay, `a3_starlink.rs` |
| **A4** | **Quantum computers and AI-assisted cryptanalysis** | Broken signatures, or a break of one hash family | No elliptic curves, lattices or trusted setups; signatures from two hash families (`scheme_id` `0x01` and `0x02`) |
| **A5** | **Bugs in consensus code** | Crashes, overflow, debug and release builds that disagree, second encodings, forged Merkle proofs | Strict decoders, Lean specs and proofs (`G2`), debug and release tests (`G3`), fuzzing |
| **A6** | **Someone who attacks our checks,** through a pull request, a dependency or text that instructs an AI reviewer | A gate that passes when it should fail, a weakened or empty Lean statement, script injection in a workflow, stolen tokens | Locked files (`G1`), proof and axiom checks (`G2`), licence audit (`G0`), read-only tokens, checkers from a trusted base ref, independent reviews |

### Attackers of the programs people run

| ID | Attacker | What must hold | Known limits today |
| --- | --- | --- | --- |
| **P1** | **Hostile peers,** with many addresses and perhaps some hashrate. They hide the chain from a node, use up its memory, disk, processor or bandwidth, or send damaged copies of good blocks | No peer can make a block valid or invalid. Repeated or slow messages use up a limit of the peer that sends them, not only of each message. A damaged copy never blocks the good one. A node looks for blocks that its peers hide ([`p2p-wire.md`](./p2p-wire.md) §§8, 10, 11) | Holding each block back for under about 2 minutes is not noticed. If every seed is hostile, only warnings are left. Unrequested data and addresses are limited for each peer address but not for the whole node, and total memory (G22) is not checked yet. Until a release sets `MIN_CHAIN_WORK`, hostile peers can make a new node store about a million false headers (OPEN-3) |
| **P2** | **Someone on the network path,** who reads, delays, blocks or changes traffic, or pretends to be any peer or seed | Validity never depends on who sent the data. A pool signs its jobs for remote miners, so nobody on the way can change who a job pays ([`mining-pool-remote.md`](./mining-pool-remote.md) §3) | The first testnet uses plain TCP without authentication. Encryption and authenticated seeds for Mainnet are undecided (OPEN-1, OPEN-11). The line to a pool is not encrypted either, and whoever controls it can cut it, make an honest pool look bad, or keep a miner's shares back. The miner's side then stops after 40 to 80 seconds, or after up to 11 minutes if it does not have the pool's log yet, and the work until then pays others ([§5 there](./mining-pool-remote.md#5-what-stays-possible)) |
| **P3** | **Another program or user on the same computer,** or a web page in its browser | The interface listens on this computer only and refuses requests from web pages. Connections that a page leaves open take no place from the owner's programs. No method reveals a key or spends a coin ([`node-rpc.md`](./node-rpc.md) §1) | There is no password. Any local program can call it, or answer in its place while the node is off |
| **P4** | **A lying node or a false signing request** that tries to change who is paid or how much, or to hide the fee | The signer trusts nothing in the request. It works out change and fee itself, shows every payment and refuses another network. A false input amount makes the signature invalid ([`wallet-format.md`](./wallet-format.md) §4) | The wallet believes its node about balances and about which payments arrived, so a payee who controls the node can get an owner to pay twice (§7 there) |
| **P5** | **A thief of the wallet file or the seed** | The seed never leaves the wallet's own commands and file, and the offline signer `continuon-wallet` contains no network code | `continuon-wallet-online` talks to the node and signs with the same seed, so a flaw in reading the node's answers can reach the seed. The file is not encrypted, because test coins have no value. Mainnet wallets need encryption |
| **P6** | **A dishonest pool operator, or a dishonest miner in a pool** | The pool never holds a coin. The log and its audit show false payments for the work in it ([`mining-pool.md`](./mining-pool.md) §§1, 7) | The log cannot show work that the operator refused, and a miner that starts its program often for short runs can miss many refusals. A miner without a node has to trust the operator. No program compares the logs that different miners get. A miner can throw away the blocks it finds (§8 there) |
| **P7** | **Someone who changes a dependency, a compiler or a release** | Versions are pinned (`Cargo.lock`), licences checked (`G0`), and anyone can rebuild a release to the same bytes ([`reproducible-builds.md`](./reproducible-builds.md)) | No node or wallet release exists. CI compares builds of the Aegis APK and of the node, pool and wallet programs, but not yet of `continuon-mine` |
| **P8** | **Someone who gives a node false launch values or a false network file,** to start it on another chain | The node derives the first block itself and stops if its ID is not the expected one, which finds a mistake in the file. A payment for one network is invalid on another | It does not find a false file, because the expected ID is in the same file. Until a release carries the ID, people have to compare it with each other. The node does not check the Bitcoin and drand values: that takes [`launch.py`](../tools/genesis-beacon/LAUNCH.md) and several independent sources |
| **P9** | **A payer who takes a payment back,** by replacing it while it waits or by a reorganization | No program calls a payment final before it is in a block | Every waiting payment can be replaced ([`mempool.md`](./mempool.md) §4). A shop has to decide how many blocks to wait for. The node shows the work above a payment and gives no advice |
| **P10** | **Someone who links payments to a person** or an internet address | Peers hear of a payment after random delays, and the order of announcements does not show who made it (OPEN-9) | All payments are public on the chain. How well the delays hide the payer from someone connected to many nodes is not measured. An observer of the plain connection (P2) sees which node sends what, and Tor is undecided (OPEN-10) |
| **P11** | **A stranger who connects to a pool,** to push out its miners or use up the computer | Connections, time, message sizes and traffic have limits. A miner with a counted share in the last hour keeps its place ([`mining-pool-remote.md`](./mining-pool-remote.md) §§3, 4) | A large flood can fill the line or keep new miners out, and after a restart all are new (§5 there). A little work from eight networks (IPv4 /24 or IPv6 /48) can hold all places. Untried over the internet |
| **P12** | **An AI agent or a program that mines on a computer without its owner's consent,** or beyond the limits | `continuon-mine` starts no miner before the owner has said yes in a terminal. It refuses in CI and in AI providers' sandboxes, and keeps the hours over a restart. The owner sees who gets the coins, and in which pool it mines if any. No option of `start` changes either. After a false log of the pool it starts again only with a new yes ([page for agents](../crates/mine/SKILL.md)) | The permission is a file, so a program of the same user can forge it. The miner for graphics cards checks it too, but counts no hours when another program than `continuon-mine` controls it, and short tests need no permission. The practice miner does not ask when it is started directly, and does not check whom a block pays, so a false node on this computer can take its coins (P3). The miner for graphics cards checks that. A dishonest pool, or a program that takes its port, can keep the blocks that were found since the last check of its log, which can be up to six hours. The signs of an agent, a cloud or a sandbox can be hidden. The limit in watts rests on the owner's own number |

### Named threat: one farm gets the first chips (exclusive first-batch chip capture)

**What happens.** One operator privately designs the first dedicated chips for our `pow_hash`, or buys the whole first batch, and leads for months. With most of the hashrate, it can collect most of the new coins, and censor or reorganise the chain.

**Why it is plausible.**

- With the current inputs of [`a1_rental.rs`](../crates/adversary-sim/src/a1_rental.rs), a dedicated chip does about 283 times the hashes per watt of an RTX 4090 GPU and about 56 times those of a tuned FPGA miner `[estimate]`. Only the GPU is [measured on our proof of work](../hardware/gpu/README.md), on one card with a miner that is not tuned (#95). Published rates of tuned miners for other coins would put its lead over the GPU nearer 180 times `[estimate]`. With more hashrate than all others together, an operator can ignore rival blocks and take all of them.
- Chip design can start once the rule is final.

**What limits it.** Mainly open chip, FPGA and GPU designs before launch (#95). They help a second supplier, but not in a foundry's queue. `BLAKE3` keeps out chips for plain SHA3-256 coins, not chips for ours.

**What remains.** Consensus cannot prevent or reliably detect this, because an operator can use many addresses. The coins exposed depend on the lead and on #126. Three quarters of the new coins are locked for 3 to 12 months ([§4.3](../rfcs/specs/wave2-tier1-consensus.md#43-value-conservation-and-height-locks-candidate-height-h_spend--1)), but we do not count that as protection: an operator can pay locked outputs to a buyer in advance, and the lock does not change who gets the coins.

---

## 5. High-Priority Review Areas (What to Flag)

Besides [`REVIEW.md`](../REVIEW.md) §4:

### Rust rules and cryptography

- **Arithmetic:** shifts past the width, lossy `as` casts, or `n_bits` without `compress(expand(n_bits)) == n_bits`.
- **Domains:** missing tags, a duplicated last Merkle leaf (CVE-2012-2459), no check of a proof's length, or a sighash without `genesis_hash` or `scheme_id`.

### Node network, wallet and pool

- **Limits** on one item but not on the total, or a shared limit that hostile peers use up.
- **Lasting damage:** a good block or transaction refused later because a damaged copy came first.
- **Crashes and full disks:** a half-finished write after which a node accepts a wrong chain, or a wallet forgets a payment.

### `.github/workflows/` and `scripts/`

- **Workflows:** `${{ github.event.* }}` text inside a `run:` block, `pull_request_target` with code from the pull request, wider `permissions:`, actions that are not pinned, or secrets that a fork can reach.
- **Gates:** **a required check whose workflow or checker comes from the pull request instead of a trusted base ref.** Also a new Lean package that `G2` skips, a hidden `axioms` failure, fewer `G1` paths, or a missing `--locked` or `--release` in `G3`.
- **Scripts:** a `--check` that passes when it should fail, a path outside the repository, or unsafe shell use.

### Lean and dependencies

- An `@[implemented_by]`, `@[extern]` or `unsafe` escape, a theorem left out of `AxiomCheck.lean`, or a build script or proc-macro that runs commands or reads the network.

---

## 6. Old Flaws

See [`ARCHITECTURE.md`](../ARCHITECTURE.md) §7, and [`lessons/entries/`](../lessons/entries/) for later ones.

## 7. What Not to Report

See [`REVIEW.md`](../REVIEW.md) §2. Also simplifications in simulations and benchmarks, and the toy hash in `merkle.rs`, unless consensus code calls it.

## 8. Keeping This Page Current

1. **A new program needs a row** in the table of §1, or CI fails.
2. **When a review finds a kind of attack that neither model covers,** the fix adds it.
3. **Before the public testnet, the rule freeze and each Aegis release,** someone rereads both models in full, and another reviewer attacks the code before reading them ([`REVIEW.md`](../REVIEW.md) §4).

Keep it short: link, do not repeat. Do not describe an unfixed flaw here that [`SECURITY.md`](../SECURITY.md#where-to-report) asks to report privately.
