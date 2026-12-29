# Protocol models

Small models of rules that depend on several computers, on restarts or on the order of events. [Veil](https://github.com/verse-lab/veil), a Lean tool, checks them. [`AGENTS.md`](../AGENTS.md) §3.5 says when a rule needs one.

**A model checks the design, not our Rust code.** People and AI write it by hand from the text and the code, and nothing compares it with the program. It never replaces a proof in [`lean/`](../lean) or [`verification/`](../verification), or a test of the Rust. "Proved" below is about the model.

| Rule | Model | Proved, for any size | Only searched, in small cases | Assumed or left out |
| --- | --- | --- | --- | --- |
| News of a better chain ([`p2p-wire.md`](../docs/p2p-wire.md) §7 "Announcing", §7.3, §8.3) | [`News.lean`](./News.lean) | When nothing is on the way and nobody waits to ask, two connected honest nodes know equally good chains, if both have ended their first sync, neither is behind and both have validated every header they know | Every order of events for two nodes and three chains. Both planted mistakes are found | How long it takes; limits that delay a question (C22, G24, G11); an announcement dropped because too much waits for a slow peer (C24); long answers in several parts; the work threshold; restarts; a sync replaced by a faster one; temporary peers; headers from the future; invalid blocks; dishonest nodes |
| Pushing compact blocks (§8.1 "Pushing", §5) | [`PushCross.lean`](./PushCross.lean), [`PushRun.lean`](./PushRun.lean) | On one connection, our node never disconnects an honest peer that answers in order, and never takes a push for an answer | Three messages of ours and one push. All four planted mistakes are found, and so is a push that breaks the assumption | **Assumed:** 60 s after `setrelay 0`, the peer has read it and every push that crossed with it has arrived. Without that the claim is false. Left out: several peers, speed, `blocktxn`, dishonest peers |
| First sync from several peers (§8 "First sync") | [`SyncRun.lean`](./SyncRun.lean) | Nothing | Once an honest outbound peer is connected, the first missing block arrives within a fixed time, as long as that peer has it and whatever silent peers do. One honest peer with four blocks and two silent ones that show five, at most one or both of them outbound, one block for each peer. All five planted mistakes are found. Two of them are the faults that [#784](https://github.com/continuon-org/core/pull/784) and [#824](https://github.com/continuon-org/core/pull/824) fixed | **Assumed:** time passes only when the node has done all that its rules allow, the node asks all it can before the next peer joins, and silent outbound peers alone cannot take all places of G6. In the node, nine of them hold at most 144 of 160. Without that the claim is false. Left out: slow honest peers, so the model does not say whether the stall rule disconnects one (tests of the node do); peers that show few blocks; the measured line speed and the rules that use it, so the model does not say how long a delay lasts; the stall time that doubles and falls; one block at a time after a stall; requests in groups of eight; at most ten peers asked at once; `notfound`; peers that keep only recent blocks; peers that deliver now and then; several chains; blocks that the store refuses |
| When the graphics card miner leaves its pool for time without work ([`gpu-miner.md`](../docs/gpu-miner.md) §2) | [`Blame.lean`](./Blame.lean) | Nothing | An honest pool is never blamed. A dishonest one is blamed once the card has been idle for longer than the limits allow. One pool, one new block and one pause: 6 ticks if the pool is honest, 7 if not. All ten planted mistakes are found. Earlier versions of the miner had all of them | **Assumed:** an honest pool answers at once, its node and the miner's have the same tip unless it changed during the question or by a block that the card solved, and the miner's own node checks its block in time. A node that hangs just then can make the miner leave an honest pool, as the document says. The limits forgive a wait of up to 2 s each time the card has lost its work, and for each pause and each failed call to the own node the answers to one question (up to three calls). After a failed call, the pool's next answer is forgiven too. Left out: the lower limit for rare blocks, which only blames a pool earlier, and which a simulation in [`mining-pool.md`](../docs/mining-pool.md) §7 tries with honest pools; slow answers to shares; that the wait before the pool's first answer does not count; refused shares; the check of the log; the ten minutes without a job; how a stop ends |
| Swaps of two coins under one secret ([`003-coin-types.md`](../rfcs/proposals/003-coin-types.md) §4.3, §6.2) | [`Swap.lean`](./Swap.lean), [`SwapRun.lean`](./SwapRun.lean) | A side that follows the rules never loses both coins and ends with one of them, whatever the other side does. It holds for all waits, if the earliest end of the first lock comes after the latest end of the second one by more than the sum of: an absence, the burial of the refund, an absence again, and the time until the own claim is final | Waits of one unit, and refunds that open up to one unit late, with one side cheating or none. All five planted mistakes are found, also a first lock that ends one unit too early. Not a number for any real wait | **Assumed:** how long burial takes against a private branch ([#715](https://github.com/continuon-org/core/issues/715)), how late the public chain can reach the height of a refund, that nobody is away for longer than one absence, and that a buried funding stays. The waits of a fast swap in §6.2 do not meet the condition, so the result does not cover one. Left out: showing the secret before the other coin is buried, with which the side that made the secret can lose both coins; the length of the secret; keys used twice; fees; amounts; the wallet's code |

## Adding a model

1. Start the file with the section it describes, the claim, the assumptions and what it leaves out. A number that only keeps the search small belongs there too: raise it once, together with the numbers that depend on it, and see whether the claim still holds.
2. Plant mistakes: `immutable individual <name> : Bool` constants, each of which breaks one rule. The script expects every such constant in `models.json`. A model that cannot fail shows nothing. If the file also has a proof, `assumption [no_mistake]` on one line excludes them there.
3. End with `#check_invariants` for a proof, `#model_check interpreted` on one line for each search, or both.
4. Add the file to [`models.json`](./models.json), with its sections, its claims (every `safety` that is not only a helper) and the claim that each mistake must break. A proof also passes if an event that matters can never happen, and `run` cannot see that. So check it in a small search next to the proof, with a planted mistake that shows only when it happens (`PushRun.lean` for `PushCross.lean`). Then run `python3 models/check_models.py sections --bless` and add a row above.
5. If the section is in another folder than `docs/` or `rfcs/`, add that folder to the paths in [`protocol-models.yml`](../.github/workflows/protocol-models.yml).

If a model shows a fault that is still in our code, publish the model after the fix.

## Running

`models.json` pins the Veil commit. Veil is Apache-2.0 and only a tool: nothing that we ship contains it.

```bash
# Debian and Ubuntu: apt-get install clang libc++-dev libc++abi-dev zstd
# Lean goes last in PATH: its own clang cannot compile the solver's binding.
scripts/install_lean.sh /tmp/lean && export PATH=$PATH:/tmp/lean/bin
git clone https://github.com/verse-lab/veil /tmp/veil
git -C /tmp/veil checkout "$(python3 -c 'import json; print(json.load(open("models/models.json"))["veil"])')"
(cd /tmp/veil && lake --no-cache build cvc5/cvc5Enums)   # downloads the solver, does not run it
python3 models/check_models.py solver /tmp/veil          # compares it with the checksum in models.json
(cd /tmp/veil && lake --no-cache build Veil)
python3 models/check_models.py run /tmp/veil
```

The checksum is for Linux on x86-64, which CI uses. `run` also checks that each proof uses only Lean's three standard axioms, so the solver that Veil calls need not be trusted. The search is Veil's own program and has no such check.

CI does this only when a model or its tools change. When only a described section changes, CI asks for another look at the model. Neither is a required check.
