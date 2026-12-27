# Protocol models

Small models of rules that depend on several computers, on restarts or on the order of events. [Veil](https://github.com/verse-lab/veil), a Lean tool, checks them. [`AGENTS.md`](../AGENTS.md) §3.5 says when a rule needs one.

**A model checks the design, not our Rust code.** People and AI write it by hand from the text and the code, and nothing compares it with the program. It never replaces a proof in [`lean/`](../lean) or [`verification/`](../verification), or a test of the Rust. "Proved" below is about the model.

| Rule | Model | Proved, for any size | Only searched, in small cases | Assumed or left out |
| --- | --- | --- | --- | --- |
| News of a better chain ([`p2p-wire.md`](../docs/p2p-wire.md) §7 "Announcing", §7.3, §8.3) | [`News.lean`](./News.lean) | When nothing is on the way and nobody waits to ask, two connected honest nodes know equally good chains, if both have ended their first sync, neither is behind and both have validated every header they know | Every order of events for two nodes and three chains. Both planted mistakes are found | How long it takes; limits that delay a question (C22, G24, G11); an announcement dropped because too much waits for a slow peer (C24); long answers in several parts; the work threshold; restarts; a sync replaced by a faster one; temporary peers; headers from the future; invalid blocks; dishonest nodes |
| Pushing compact blocks (§8.1 "Pushing", §5) | [`PushCross.lean`](./PushCross.lean), [`PushRun.lean`](./PushRun.lean) | On one connection, our node never disconnects an honest peer that answers in order, and never takes a push for an answer | Three messages of ours and one push. All four planted mistakes are found, and so is a push that breaks the assumption | **Assumed:** 60 s after `setrelay 0`, the peer has read it and every push that crossed with it has arrived. Without that the claim is false. Left out: several peers, speed, `blocktxn`, dishonest peers |
| First sync from several peers (§8 "First sync") | [`SyncRun.lean`](./SyncRun.lean) | Nothing | Once an honest outbound peer is connected, the first missing block arrives within a fixed time, whatever silent peers do. One honest and two silent peers, at most one or both of them outbound, five blocks, one block for each peer. All four planted mistakes are found. One of them is the fault that [#784](https://github.com/continuon-org/core/pull/784) fixed | **Assumed:** time passes only when the node has done all that its rules allow, and silent outbound peers alone cannot take all places of G6. In the node, nine of them hold at most 144 of 160. Without that the claim is false. Left out: the measured line speed and the rules that use it, so the model does not say how long a delay lasts; the stall time that doubles and falls; one block at a time after a stall; requests in groups of eight; at most ten peers asked at once; `notfound`; peers that deliver now and then; several chains; blocks that the store refuses |
| When the graphics card miner leaves its pool for time without work ([`gpu-miner.md`](../docs/gpu-miner.md) §2) | [`Blame.lean`](./Blame.lean) | Nothing | An honest pool is never blamed. A dishonest one is blamed once the card has been idle for longer than the limits allow. One pool, 7 ticks with two new blocks if it is honest and 6 ticks with one if not, one pause. All ten planted mistakes are found | **Assumed:** an honest pool answers at once, and the miner's own node checks its block in time. A node that hangs just then can make the miner leave an honest pool, as the document says. **The program differs in three points:** the wait until the own node has taken a solved block counts against the pool, a share that waited for the own node counts as late, and the free wait of 2 s for a new block can be used again if two blocks are tied. In tests of the real miner the first two blamed an honest pool only with a stand-in node that needs 3 s for each block. The third keeps within the half of the time that the limit allows anyway. Left out: refused shares; the check of the log; the ten minutes without a job; how a stop ends |

## Adding a model

1. Start the file with the section it describes, the claim, the assumptions and what it leaves out. A number that only keeps the search small belongs there too: raise it once, together with the numbers that depend on it, and see whether the claim still holds.
2. Plant mistakes: `immutable individual <name> : Bool` constants, each of which breaks one rule. The script expects every such constant in `models.json`. A model that cannot fail shows nothing. If the file also has a proof, `assumption [no_mistake]` on one line excludes them there.
3. End with `#check_invariants` for a proof, `#model_check interpreted` on one line for each search, or both.
4. Add the file to [`models.json`](./models.json), with its sections, its claims (every `safety` that is not only a helper) and the claim that each mistake must break. If a mistake shows only with other numbers, or much faster, give them under `numbers`. A proof also passes if an event that matters can never happen, and `run` cannot see that. So check it in a small search next to the proof, with a planted mistake that shows only when it happens (`PushRun.lean` for `PushCross.lean`). Then run `python3 models/check_models.py sections --bless` and add a row above.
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
