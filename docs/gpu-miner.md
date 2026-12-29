# Mining with a graphics card

- **Status:** First working version for test networks ([#95](https://github.com/continuon-org/core/issues/95), item T12 of the [testnet work list](./roadmap.md#testnet-work-list)). Pre-launch: no coin exists yet, and there is no public network to mine on.
- **Scope:** the program `continuon-gpu-miner`. It gets work from your own node or from a [pool](./mining-pool.md), searches on the card, and sends blocks and shares. None of this is a consensus rule.
- **Code:** [`crates/gpu-miner`](../crates/gpu-miner/src/lib.rs). The search itself is the open kernel of [`hardware/gpu`](../hardware/gpu/README.md).

**On a graphics card it has only had a short test so far.** On an RTX 4090 it mined 100 blocks and 100 pool shares at the easy target of the local test network, and the search alone reached [3.3 billion hashes a second](../hardware/gpu/README.md). It has not yet run for hours or against a real difficulty, and nobody knows yet how a desktop behaves while it runs. To measure a card, use [`pow-gpu bench`](../hardware/gpu/README.md#measure-a-card).

Mine only on a computer whose owner has agreed. [`AGENTS.md`](../AGENTS.md) §3 item 5 rules out mining on GitHub's machines, in Codespaces and in an AI provider's sandbox, and many cloud providers forbid it too.

## 1. Trying it

You need Linux, Rust and a graphics driver with OpenCL. All coins of this network are worthless.

**To mine, use [`continuon-mine`](../crates/mine/SKILL.md).** The owner of the computer allows it once, with limits on hours and power, and it starts a node and this miner:

```bash
cargo build --release --locked -p mine -p node-cli -p wallet -p gpu-miner
target/release/continuon-mine allow --local --card-watts 300 --max-watts 150 --hours 8
target/release/continuon-mine start --blocks 20
```

This is the local test network. [Other test networks](../crates/mine/SKILL.md#other-test-networks) need another `allow`, and there it mines until it is stopped.

Started directly, the miner runs only short tests of at most 16,777,216 hashes. They need no permission:

```bash
cargo build --release -p devnet -p wallet -p mining-pool -p gpu-miner
target/release/continuon-devnet run ./devnet-data           # first terminal, keeps running

# In a second terminal:
genesis=1ce1c3569331b2e18dc02c15bc65163edba6048f3d095e7894cf938d50560ad3
target/release/continuon-wallet new miner.txt --network regtest --genesis $genesis
target/release/continuon-wallet address miner.txt           # prints rctn1...
target/release/continuon-gpu-miner list
target/release/continuon-gpu-miner mine --to rctn1... --solo --count 20 --max-hashes 16777216
```

For a pool, start `continuon-pool run <directory>`, or [`continuon-pool connect`](./mining-pool-remote.md#6-trying-it) for one on another computer. Then use `--pool 19333` instead of `--solo`. With `continuon-mine`, the owner chooses the pool: `continuon-mine allow --pool 19333`, with the other options. You still need a node of your own.

**To test a card in one go,** also a rented one, run [`card-test.sh`](../crates/gpu-miner/card-test.sh). It installs what it needs, compares the card with the processor, measures its speed and power for five minutes, and mines 100 blocks alone and 100 shares in a pool. It then prints a short result to copy. It needs an NVIDIA card and the root user, asks for no key and sends nothing anywhere. With `--hours 8` it then mines for 8 hours in a pool, on a test network with a real difficulty, and asks for your `yes` first. A rented computer belongs to a stranger: put nothing of value on it, and check first that the provider allows mining.

```bash
curl -fsSLO https://raw.githubusercontent.com/continuon-org/core/main/crates/gpu-miner/card-test.sh
bash card-test.sh
```

The blocks of this test are so easy that the card is hardly used. It shows that the parts work together, and only the measurement says how fast the card is. A long run against a real difficulty is still missing.

| Option of `mine` | Meaning |
| --- | --- |
| `--to <address>` | Who is paid. The program never asks for a key or a seed |
| `--solo` or `--pool <port>` | Mine alone, or in the pool at this port of this computer |
| `--node <port>` | The port of your node, 19332 if it is left out |
| `--device <n>` | The number from `list`. Otherwise the first graphics card. Start the program once for each card |
| `--load <percent>` | The part of the time in which the card works. This is no limit in watts. If it is left out, it is what the owner allows, and 100 in a test |
| `--count <n>` | Stop after so many blocks, or shares in a pool |
| `--max-hashes <n>` | Stop after so many hashes |
| `--permission <directory>` | Where `continuon-mine` keeps the owner's permission, `~/.continuon-mine` if it is left out |
| `--json`, `--control` | For other programs (section 3) |

Ctrl-C stops the miner after the current run of the card. In a pool it then checks the log, which can take a while. A second Ctrl-C ends it at once, without this check.

Wait until your node has caught up with the network (`first_sync_done` in [`getnetworkinfo`](./node-rpc.md#getnetworkinfo)). `continuon-mine` does that for you. The miner does not look at it, and would work on old blocks.

On a device that is no graphics card, and in CI or an AI provider's sandbox, it runs only such short tests too.

## 2. What it does

**Work.** It asks for new work every 5 seconds alone, and every second in a pool. Four times a second it looks whether its node has a new tip, and then drops the old work at once. If the node or the pool is away, it waits and tries again. After a minute without either, it stops working on what it had.

**The search.** A run on the card should take about a tenth of a second: until it ends, a pause or a new block has to wait. The size of a run adapts to the card. No two runs try the same nonce, because each start of the program picks random bytes for its nonces.

**Alone, it checks whom a block pays.** The interface of the node has no password, so another program on your computer could answer in its place. If a block does not pay the whole reward to your address, the miner stops.

**Checks of the card.** Before the first search it compares the card with the processor, on under 100,000 hashes. Every minute it repeats this with 4,096 hashes. A card that has stopped finding hashes would otherwise look like one with bad luck. The processor computes the hash of every find again, with the node's own code, before it is sent. If the card is wrong, the miner stops.

**Solved blocks go to your own node at once,** also in a pool, and also while the pool does not answer. If the node is away, the miner tries for about 30 seconds.

**In a pool** it makes the same checks as the test miner `continuon-pool mine`, with the same code and [limits](./mining-pool.md#7-checking-the-pool):

- Your node checks each job in full before the card works on it.
- It stops if the pool refuses more than five shares and a fifth of all as too late, or gives no job on your node's tip for more than five seconds and half of the time. With two minutes between blocks, a run of a day allows only about 9% of the shares and of the time. In a longer run it comes close to 10 seconds for each block. A slow line, a slow computer and a tie between two blocks count too, so a miner that often waits longer than that also leaves an honest pool.
- With the first job, then after 1, 2, 4 minutes and so on, at last every six hours, and at the end, it copies the pool's log, looks for all of its own jobs and shares there, and audits the copy. It remembers the log in `pool-seen-<port>.json` of the current directory. Always start it in the same directory, as `continuon-mine` does with the place of the network. If you start a new pool of your own on the same port, delete this file. Otherwise the miner takes the new log for a false one. If your node is away then, the log cannot be checked. That is only a warning at the end, and a check in between waits for the node. It also waits up to ten minutes for a pool that is away. To see whether the pool shows another miner the same log, run `continuon-pool audit` in this directory for your mark, and [`continuon-pool compare`](./mining-pool.md#comparing-with-other-miners) with the other one's.
- A call to the pool ends after 40 seconds, however slowly the answer comes. The card stops at once when you stop the miner, but the program ends after such a call (shares that still wait are then left), and after the last check of the log, which can take ten minutes with a very slow pool, and twice that if one of the checks in between is under way.

Five things differ, because it runs for days and works on while an answer is on its way:

- A pool that cannot be reached is no fault at first. The time counts as time without a job. After ten minutes in a row the miner stops.
- A share that could not be sent is sent again while its job is on the tip. Afterwards it counts as refused. If the miner ends first, it does not count.
- A share that is still in the queue when a new block comes is not sent. It counts as refused if it waited for more than two seconds, because then the pool was slow.
- A slow answer with a good job counts too, if the card had no work for more than two seconds. A pool could otherwise leave the card idle most of the time without a fault. It can still cost up to two seconds at each new block.
- Time in which your own node is away, is slow to answer or has not yet taken a block that you solved does not count against the pool, and neither does a pause. The time in which it checks a job's block does count, because the pool chose the block. So a node that hangs for long just then can make the miner leave an honest pool. That your node was slow while the card had work excuses no later wait. Each pause, and each time that your node does not answer, can hide the pool's slow answers to one question for work. That is up to three calls, so at most two minutes. After a missing answer of your node, the pool's next answer is hidden too, because the time counts again only when your node answers.

It picks the [level](./mining-pool.md#2-counting-work) of its shares so that it finds about one in 30 seconds, as far as the pool allows.

## 3. For other programs

With `--json` each line of the output is one JSON object. With `--control` the miner also reads commands from its standard input. **It then starts paused and hashes nothing before the first `resume`.** When the standard input ends, the miner stops. So it never outlives the program that started it.

Unless it is a short test, the miner first checks the [permission of the computer's owner](../crates/mine/SKILL.md#what-the-owner-can-rely-on). It refuses another address or another pool than the one in it, a pool if it names none, and a higher load. **It does not count the hours and reads the permission only once.** Both are the work of the program that controls it, as `continuon-mine` does. A program that runs as the same user can forge the permission.

| Line on the standard input | Effect |
| --- | --- |
| `resume` | Work |
| `pause` | Stop working after the current run. In a pool, the pause does not count against the pool |
| `load <1 to 100>` | Change the load. More than the owner allows has the effect of what the owner allows |
| `stop` | End the program |

| `event` | Other fields |
| --- | --- |
| `ready` | `device` |
| `status` | `state` (`mining`, `waiting` or `paused`), `hashes`, `hashes_per_second`, `shares`, `blocks`, `watts`, `reason`. Every 5 seconds, and when the state changes, also before `ready`, while the node or the pool cannot be reached. A paused miner always says `paused` |
| `block` | `height`, and as `status` the [answer of the node](./node-rpc.md#submitblock-block-prefer) |
| `share` | `accepted`, `reason` |
| `warning` | `message`. The miner goes on |
| `stopping` | Nothing is hashed from here on. It comes at once, also while the miner still connects to the node or the pool. Blocks and shares that were found before can still follow |
| `stopped` | `hashes`. The last line, exit code 0 |
| `error` | `code`, `message`. The last line, exit code 1 |

`watts` is always `null`: reading the power of a card is not built, because it could not be tested.

| `code` | Meaning |
| --- | --- |
| `usage`, `start` | A wrong option or address |
| `no_device`, `card` | No graphics card, or one that fails or computes wrongly. With OpenCL error -9999 under load, the card may be unstable: an overclocked RTX 4090 (driver 620.85.02) failed so within a second each time, and worked with rests between the runs |
| `tests_only`, `use_continuon_mine` | Only a short test is allowed here, or without `continuon-mine` (section 1) |
| `permission_missing`, `permission_unusable`, `mining_forbidden_here` | There is no permission that is good for this computer |
| `beyond_permission` | Another address or a higher load than the owner allows |
| `wrong_network` | Your node now belongs to another network than the one that the owner allows |
| `node`, `block_refused` | Your node gives answers that make no sense, or refuses a block that it had approved |
| `pool`, `pool_log` | The pool breaks its promises, or its log could not be checked |
| `target`, `internal` | A fault of this program |

`list --json` gives one object with `devices`.

## 4. What is missing

- **Longer runs, on more cards:** the speed over hours, the best length of a run, and how a desktop feels meanwhile. Mainnet waits for measured speeds on named cards.
- **A faster kernel.** The [present one](../hardware/gpu/README.md#known-room-for-improvement) was written to be easy to check.
- **The power of the card** in `watts`.
- **A public network.** The limits for pools are those of the local test network, and section 9 of the [pool's page](./mining-pool.md#9-what-this-version-leaves-out) lists what the pool lacks.
