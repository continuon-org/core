# The public test network

- **Status: not open.** Draft for Testnet v0 ([#86](https://github.com/continuon-org/core/issues/86)). Pre-launch: no coin exists yet, and test coins have no value.
- **Scope:** which network it is, how its first block is made, how hard it starts, and what comes before it opens. [Running a node](./running-a-node.md) explains the program.

## 1. The current round

| | |
| --- | --- |
| Name | none yet |
| Genesis ID | none yet |
| Opens | no date |
| Release | none |
| First nodes | none |

When a round is open, `continuon-node network` prints the same values from the program itself. If they differ from this page, do not use that program. If something looks wrong, see the [emergency plan](./testnet-emergency.md).

## 2. What keeps it apart from the real launch

| | Test network | Real launch |
| --- | --- | --- |
| Text in the first block | `Continuon testnet-1: test coins without value` | The launch label with a Bitcoin hash and a drand value ([wave 2 §6.1](../rfcs/specs/wave2-tier1-consensus.md#61-deterministic-genesis-from-a-public-beacon)) |
| Addresses | `tctn1...` | Another prefix. No wallet offers it yet |
| Peers | Every message carries a mark made from the genesis ID, and the handshake compares the whole ID, so nodes of two networks refuse each other | The same, with another ID |
| Payments | A signature covers the genesis ID, so a payment on one network is invalid on another | The same |
| Reset | Possible (below) | Never |

The block rules are the same on both. The test network has no easier mining rule and no central switch, because then it would test something else than what launches.

**It can start anew.** A reset is a new round, `testnet-2`, with a new first block and a new release. The name is part of the first block, so each round has its own genesis ID. All coins of the old round are gone. We reset rather than build in a checkpoint or a way to refuse a certain block. That includes any change to a rule that decides which blocks are valid.

**Keep separate keys.** Make a new wallet for each round. Never use a test wallet's words for anything of value.

## 3. The network file

One small file defines a test network. A rehearsal runs from the file, and an open round is the same file built into the program, so both take the same path through the code.

```sh
python3 tools/genesis-beacon/testnet.py --name testnet-rehearsal-1 \
    --opens 2027-01-10T16:00:00Z --hashrate 3400000000 --safety 1 > rehearsal.json

target/release/continuon-node network rehearsal.json       # what it is, and what it still lacks
target/release/continuon-node run ./data --network rehearsal.json --private --listen 0.0.0.0:19333
```

The tool and the node each work out the first block with their own code. The node stops if its ID is not the one in the file. It also stops if the first difficulty does not follow from the speed and the safety factor in the file. That finds a damaged file, not a false one: compare the genesis ID with other people. The node prints it at every start.

In a rehearsal, mine with the pool and its miner (`continuon-pool`). `continuon-devnet mine` refuses `tctn1...` addresses.

**A first node** names its own address with `--announce`, exactly as it stands in the file, so that it does not count itself among the nodes it has to hear from. Start the first nodes at least an hour before the opening. Until a node has heard from three other operators, its first sync goes on for up to 33 minutes after the first answer.

**When it opens.** `--opens` is the time of the first block. It can lie in the future, so that everyone can download the release first. Nodes wait, and answer `too_early` to any block whose time is more than 15 minutes ahead. So mining really starts 15 minutes before the opening, and an announcement must say so. Somebody can still compute blocks in secret before that and publish them at the opening. With coins that have no value we accept this. The real launch prevents it with values that nobody knows beforehand.

Do not choose a time that is long past. The difficulty rule counts the delay since the first block, so the second block would already be far too easy.

## 4. How hard it starts

Nobody knows who will mine. So we count only the computers that will surely be there, and start ten times too hard for them, as [wave 2 §6.2](../rfcs/specs/wave2-tier1-consensus.md#62-genesis_nbits-calibration-hard-side-no-consensus-slow-start) says:

`target = 2^256 / (hashrate × 10 × 120 s)`

`--hashrate` is the **measured** speed of our own machines together. The number in the example above is a guess from published figures of other coins, not a measurement.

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

In this order. The maintainer decides on the last step.

1. Every rule change that is already decided is merged, with its proof. A later one needs a new round.
2. The graphics card miner has run on a real card, and its speed is measured.
3. A rehearsal has run for a week on real computers, with moving difficulty.
4. At least five first nodes promise to stay, run by five different operators, in different address groups and with different network numbers ([peer protocol §10](./p2p-wire.md#10-finding-peers)).
5. The [emergency plan](./testnet-emergency.md) is approved, and its [list of things to do before the opening](./testnet-emergency.md#before-the-testnet-opens) is done (roadmap item [T8](./roadmap.md#testnet-work-list)).
6. A pull request adds the file as `crates/node-cli/testnet.json`, names it in [`testnet.rs`](../crates/node-cli/src/testnet.rs), raises the version, and fills in the table in section 1. A test fails while the file lacks one of: a numbered name, a start at least ten times too hard for the speed in the file, a dated list of first nodes, an opening in the eight weeks after that date, or the first nodes of step 4. The test cannot know whether the speed is the measured one, or whether both dates have the same wrong year. So a person compares the output of `continuon-node network` with the announcement.
7. Two people build the release with `scripts/release_build.sh` and get the same bytes ([reproducible builds](./reproducible-builds.md)).
8. The maintainer publishes the release and announces the opening, at least 48 hours ahead.

*Assisted-by: Claude Code (Claude Opus 5.6)*
