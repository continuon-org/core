# The public test network

- **Status: not open. Planned for January 22, 2027.** Draft for Testnet v0 ([#86](https://github.com/continuon-org/core/issues/86)). Pre-launch: no coin exists yet, and test coins have no value.
- **Scope:** which network it is, how its first block is made, how hard it starts, and what comes before it opens. [Running a node](./running-a-node.md) explains the program.

## 1. The current round

| | |
| --- | --- |
| Name | none yet |
| Genesis ID | none yet |
| Opens | planned for January 22, 2027 |
| Release | none |
| First nodes | none |

When a round is open, `continuon-node network` prints the same values from the program itself. If they differ from this page, do not use that program. If something looks wrong, read the ["Testnet status" issue](https://github.com/continuon-org/core/issues/832) and the [emergency plan](./testnet-emergency.md).

## 2. What keeps it apart from the real launch

| | Test network | Real launch |
| --- | --- | --- |
| Text in the first block | `Continuon testnet-1: test coins without value` followed by the 32-byte specification digest | The launch label with a Bitcoin hash and a drand value ([wave 2 §6.1](../rfcs/specs/wave2-tier1-consensus.md#61-deterministic-genesis-from-a-public-beacon)) |
| Addresses | `tctn1...` | Another prefix. No wallet offers it yet |
| Peers | Every message carries a mark made from the genesis ID, and the handshake compares the whole ID, so nodes of two networks refuse each other | The same, with another ID |
| Payments | A signature covers the genesis ID, so a payment on one network is invalid on another | The same |
| Reset | Possible (below) | Never |

The block rules are the same on both, except in one later round that [tries larger blocks](#6-a-later-round-with-4-mb-blocks). The test network has no easier mining rule and no central switch, because then it would test something else than what launches.

**It can start anew.** A reset is a new round, `testnet-2`, with a new first block and a new release. The name is part of the first block, so each round has its own genesis ID. All coins of the old round are gone. We reset rather than build in a checkpoint or a way to refuse a certain block. That includes any change to a rule that decides which blocks are valid.

**Repairs for an open round.** While `main` has the rules of the open round, a repair is merged there and released from there. Just before `main` takes the rules of a later round, a branch with the name of the open round, such as `testnet-1`, is cut from it. From then on, releases for that round come from the branch.

**Keep separate keys.** Make a new wallet for each round. Never use a test wallet's words for anything of value.

## 3. The network file

One small file defines a test network. A rehearsal runs from the file, and an open round is the same file built into the program, so both take the same path through the code.

```sh
python3 tools/genesis-beacon/testnet.py --name testnet-rehearsal-1 \
    --opens 2027-01-09T16:00:00Z --hashrate 3326000000 --safety 1 > rehearsal.json

target/release/continuon-node network rehearsal.json       # what it is, and what it still lacks
target/release/continuon-node run ./data --network rehearsal.json --private --listen 0.0.0.0:19333
```

The tool and the node each work out the first block with their own code. The node stops if its ID is not the one in the file. It also stops if the first difficulty does not follow from the speed and the safety factor in the file. That finds a damaged file, not a false one: compare the genesis ID with other people. The node prints it at every start.

**Which rules did this round start with?** For a numbered round (`testnet-` followed only by digits), the tool and node require a commitment to the specification. A rehearsal with a nonnumeric suffix may omit it and keep its old ID; the node then reports `unbound` (JSON `null`). Rehearse the release path as follows, on a trusted candidate checkout with its pinned Lean toolchain. The manifest generator runs the candidate’s Lake files.

```sh
set -e
rev=$(git rev-parse HEAD)
python3 scripts/spec_manifest.py generate --commit "$rev" > round.sha256
python3 scripts/spec_manifest.py verify --commit "$rev" --manifest round.sha256
python3 tools/genesis-beacon/testnet.py --name testnet-rehearsal-1 \
    --opens 2027-01-09T16:00:00Z --hashrate 3326000000 --safety 1 \
    --spec-manifest round.sha256 > bound.json
target/release/continuon-node network bound.json --json
sha256sum round.sha256
```

Compare the last hash to `spec_manifest_sha256`. To check the commitment against a genesis ID obtained independently (not copied from the same network file), run `python3 tools/genesis-beacon/testnet.py verify bound.json round.sha256 "$PINNED_ID"`. This checks the manifest digest and reconstructs the block. It does not check the seeds or the starting difficulty formula; also run the node command above.

The tag is the ASCII text above with the actual network name, then the raw SHA-256 of the exact manifest bytes, including the last LF. No separator, hex or byte reversal. Even the longest name fits: 36 + 32 + 32 = 100 bytes. The digest in JSON is hex. The node recomputes genesis from this field. It cannot tell whether a supplied manifest is complete, matches a particular source tree, or describes the running binary. The generator checks basic formatting; only the separate verification step checks membership and contents against Git. The sample in the test fixtures is synthetic and must never be used for a release.

The network file and actual genesis ID are outputs, never inputs to the specification manifest. Keep them outside its members. This does not change Mainnet’s beacon, the block rules, or the format of a payment. A different digest means a different network, not an update to an existing one.

**The block rules have a number,** `rules`, in the file and in the program. It goes up with every change to a rule that decides which blocks are valid. A node stops if the file has another number than itself, so no program can join a round with other rules by mistake. Round 1 has the number 1. The genesis ID does not contain the number, so a new file for a round with other rules also needs a new name.

In a rehearsal, mine with [`continuon-mine`](../crates/mine/SKILL.md#other-test-networks), or for a short test with the pool and its miner (`continuon-pool`). For programs, `continuon-node network rehearsal.json --json` prints the same as JSON. `continuon-devnet mine` refuses `tctn1...` addresses.

**A first node** names its own address with `--announce`, exactly as it stands in the file, so that it does not count itself among the nodes it has to hear from. Start the first nodes at least an hour before the opening. Until a node has heard from three other operators, its first sync goes on for up to 33 minutes after the first answer.

**When it opens.** `--opens` is the time of the first block. It can lie in the future, so that everyone can download the release first. Nodes wait, and answer `too_early` to any block whose time is more than 15 minutes ahead. So mining really starts 15 minutes before the opening, and an announcement must say so. Somebody can still compute blocks in secret before that and publish them at the opening. With coins that have no value we accept this. The real launch prevents it with values that nobody knows beforehand.

Do not choose a time that is long past. The difficulty rule counts the delay since the first block, so the second block would already be far too easy.

## 4. How hard it starts

Nobody knows who will mine. So we count only the computers that will surely be there, and start ten times too hard for them, as [wave 2 §6.2](../rfcs/specs/wave2-tier1-consensus.md#62-genesis_nbits-calibration-hard-side-no-consensus-slow-start) says:

`target = 2^256 / (hashrate × 10 × 120 s)`

`--hashrate` is the **measured** speed of our own machines together. The number in the example above is one RTX 4090 at its standard limit of 450 W, [measured](../hardware/gpu/README.md) on 2026-12-28 as an average over five minutes. An average over some hours is still missing. Count only cards that have passed `crates/gpu-miner/card-test.sh` and that will surely mine from the opening on: with a card too many in the number, the start is too hard for the others.

After that the difficulty follows the real speed. A delay of two days makes it half as hard, and a lead of two days twice as hard. Computed for a constant speed, with every block taking its average time:

| Real speed against `--hashrate` | First block | 100 blocks | 720 blocks: the first coin can be spent | About two minutes a block (within 10%) |
| --- | --- | --- | --- | --- |
| Only our machines (1×) | 20 min | 28 h | 4.7 days | after 13 days |
| 2.5× | 8 min | 12.5 h | 2.8 days | after 10 days |
| 10× | 2 min | 3.3 h | 1 day | at once |
| 100× | 12 s | 20 min | 2.8 h | after 6 days, too fast until then |

Too hard costs patience. Too easy floods new nodes with blocks that come faster than they can spread. That is why the first is the safer mistake, though here no real coins are at stake.

- **A rehearsal** on computers of our own knows its speed, so it uses `--safety 1`.
- **If a large miner comes and leaves,** the blocks stay slow for days. After one with 100 times the speed of all others, the first block takes over three hours, and it takes about 20 days until blocks come every two minutes again. That is the rule at work and no fault.

## 5. What comes before it opens

The date is a plan, not a promise. It moves if a step below is late, and the final announcement comes at least 48 hours before the opening. The maintainer decides on the last step.

| By | Step |
| --- | --- |
| Fri, January 8 | 1, 2 and 3 |
| January 9 to 16 | 4, the rehearsal |
| Wed, January 13 | 5, with the practice emergency: about an hour, on a separate test network, so that it does not disturb the rehearsal |
| Sat, January 16 | 6, then the decision whether the date holds |
| Mon, January 18 | 7 |
| Tue, January 19 | 8 |
| Wed, January 20 | 9 |
| Fri, January 22 | The network opens |

1. Every rule change chosen for this round is merged, with its proof. For round 1 that is the smallest coin of 0.00001 CTN (merged on 2026-12-29). Any later rule change, such as new coin types, needs a new round.
2. The graphics card miner has run on a real card, and its speed is measured (done on 2026-12-28 for five minutes; a run over some hours is left). Computers with that speed together will surely mine from the opening on, day and night.
3. The computers for the rehearsal are ready, on at least three different internet lines, with the programs built as for a release.
4. A rehearsal has run for a week on these computers, with moving difficulty. If it finds a serious fault, the week starts again after the fix.
5. The [emergency plan](./testnet-emergency.md) is approved, and its [list of things to do before the opening](./testnet-emergency.md#before-the-testnet-opens) is done (roadmap item [T8](./roadmap.md#testnet-work-list)).
6. At least five first nodes promise to stay, run by five different operators, in different address groups and with different network numbers ([peer protocol §10](./p2p-wire.md#10-finding-peers)). Each has a fixed public address, which will stand in the program for everyone to read. It is best if they take part in the rehearsal.
7. Generate the numbered file with `--spec-manifest` as in section 3. Publish the exact manifest, source revision, digest and genesis ID. Independently repeat the manifest verification at the release commit and compare both hashes before opening. A pull request adds the file as `crates/node-cli/testnet.json`, names it in [`testnet.rs`](../crates/node-cli/src/testnet.rs), raises the version, and fills in the table in section 1. A test fails while the file lacks one of: a numbered name, a start at least ten times too hard for the speed in the file, a dated list of first nodes, an opening in the eight weeks after that date, or the first nodes of step 6. The test cannot know whether the speed is the measured one, or whether both dates have the same wrong year. So a person compares the output of `continuon-node network` with the announcement.
8. Two people build the release with `scripts/release_build.sh` and get the same bytes ([reproducible builds](./reproducible-builds.md)).
9. The maintainer publishes the release and announces the opening, at least 48 hours ahead. The operators start the first nodes at least an hour before it.

## 6. A later round with 4 MB blocks

**Planned, not built.** The maintainer decided on 2026-12-28 to try blocks of twice the size, up to 4,194,304 bytes of weight, in one later round. The rules stay at 2 MB (2,097,152). The maintainer chooses the final size from the results, before the rules freeze. Round 1 does not wait for any of this.

**Why not at once.** The same measurements with full 2 MB blocks come first, on real computers and lines. Without them, nobody could say what the larger size changed. They need the log described below and some days of full blocks, about 233 ordinary payments each. That can happen in round 1 after its opening, once a release has the log. Otherwise the later round starts with such days, with the miners keeping their blocks under 2 MB.

### What the round needs

1. **A node that checks signatures on several cores.** Built (#834). On one core of a cloud server the worst 4 MB block took about 0.8 s, by scaling up a measurement at 2 MB. The limit is 0.5 s. With twice today's ordinary signatures, two cores were 1.9 times and four about 3 times as fast as one. A worst block of 4 MB has not been tried, and neither has a home computer.
2. **Programs of its own.** The limit is a constant in the program, and its proofs hold for 2 MB. So the round gets a branch and a release of its own, for the node, the pool, the miner and the wallet. The branch is never merged, and the release says that its size limit is not proved.
3. **A number of its own for the block rules** ([section 3](#3-the-network-file)). Otherwise a 2 MB program would join and then split off at the first larger block.
4. **Larger memory limits,** which are fixed numbers today:

| Limit ([peer protocol §11](./p2p-wire.md#112-the-whole-node)) | Now | At 4 MB |
| --- | --- | --- |
| Longest `block` and `blocktxn` message | 2 MiB | 4 MiB |
| Memory for decoding (G5) | 16 MiB | 32 MiB |
| Payloads of large messages, and the reserve for new blocks (G5) | 42 and 6 MiB | 84 and 12 MiB |
| Compact blocks being rebuilt (G8) | 32 MiB | 64 MiB |
| Recent blocks kept for relay (G26) | 40 MiB | 80 MiB |
| All memory for peers (G22) | 384 MiB | 520 MiB |
| Blocks on disk that wait for their parent (G28) | 2 GiB | 4 GiB |

The memory for decoding matters most. In a trial with only the first row changed, a node read a block of 2.5 MB, but not one of 2.7 MB. It waits for memory that it can never have, and says nothing. With 32 MiB it read a full 4 MB. The other rows are doubled by calculation and not tested. The limits on traffic can stay, but they then let through half as many full blocks.

**The time allowed for one block** also has to be looked at. A peer may send as slowly as 32 KiB a second ([peer protocol §4](./p2p-wire.md#4-frames)), so a full block may take 158 s at 4 MB, against 94 s today. That is longer than the two minutes between blocks. Such a peer stays connected but falls behind, and a sync waits longer for a stalled one.

### What it has to show

| | Question | How it is measured | Needs the round? |
| --- | --- | --- | --- |
| 1 | Is the worst 4 MB block checked in under 0.5 s on a cheap computer? | The [benchmark](../crates/crypto-diff/BENCHMARKS.md), with twice the signatures, on a real one | No, do it first |
| 2 | Do full blocks reach 90% of nodes in a few seconds, between homes on several continents? | Each node writes down when it first heard of a block, when it had all of it and when it was checked | Yes |
| 3 | How many payments in a block are new to a node, and are fewer than about 1% of blocks lost to a rival block? | Each node counts the payments it had to ask for, and the blocks that lost | Yes |
| 4 | Do small miners at home earn within about 2% of their fair share? | Share of lost blocks, home miners together against all others | Yes |
| 5 | Does a node keep up when the list of coins no longer fits in memory? | A node with little memory and a list filled beforehand. The round is too short to grow one | No |

If 1 fails, the round is not worth opening.

**The node cannot measure 2 to 4 yet.** It keeps neither these times nor these counts. That needs a small log on the node's own disk, off unless its operator turns it on, and never sent by itself. It changes no rule. Question 2 also compares the clocks of different computers, so each one's clock must be right to well under a second.

**Question 4 cannot be read from anyone's income.** A miner with 1% of the speed finds about 100 blocks in two weeks, give or take 10, so luck hides a loss of 2%. Lost blocks can be counted instead. If the home miners together find 3,000 blocks and lose 1.9% of them, that figure is good to about 0.25 percentage points (one standard deviation).

### Size of the test

- **Two weeks** with steady two-minute blocks, after the first coins can be spent (720 blocks). That is about 10,000 blocks. If 0.7% are lost, the figure is good to about 0.1 percentage points (one standard deviation).
- **Full blocks.** One takes about 467 ordinary payments. Our wallet needs 0.3 s on one core of a cloud server to sign one, so filling every block keeps about 1.2 such cores busy. The payments must start at many nodes, or question 3 measures nothing.
- **Disk and line.** Full blocks add about 2.7 GB a day, or 38 GB in two weeks. The announcement must say so.

### Still open

The weight charged for each new coin is 471. Twice the block size lets a hostile miner grow the list of coins twice as fast, and a charge of 983 would prevent that. A full block would then hold about 419 ordinary payments instead of 467. If the round is to test the rules as they would launch, it needs the new charge too. The maintainer decides this when the round is built.

*Assisted-by: Claude Code (Claude Opus 5.6)*
