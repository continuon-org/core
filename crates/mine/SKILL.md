---
name: continuon-mine
description: Use when someone asks an AI agent to mine Continuon (CTN) or to try its mining on their own computer. Runs one command within limits that the computer's owner has set. Test networks only so far.
---

# Mine with one command

**Today this is practice.** There is no public network, no release and no Continuon coin (CTN). The command works on a test network on one computer, or on a [rehearsal](#other-test-networks) of the public one. All their coins are worthless. Do not tell anyone that they can mine or earn CTN now.

## Rules for agents

1. Mine only on a computer whose owner has agreed. **Only the owner can run `allow`**, in a terminal of their own. Never run it for them, type the answers, write the permission file or hide the signs that you are an agent.
2. Never mine in CI, in GitHub Codespaces or in an AI provider's sandbox. The program refuses there. Do not look for a way around it.
3. Never raise a limit. If more hours or power would help, tell the owner which `allow` command to run.
4. Never open `wallet.txt`, and never ask for a key or a recovery phrase. Mining needs neither.
5. Promise no income. Say what the electricity costs.

## Steps

You need Linux, Rust and a copy of this repository.

```sh
cargo build --release -p mine -p node-cli -p wallet
target/release/continuon-mine status
```

`status` answers in JSON. `next` says what to do. If `allowed` is `false`, give the owner this command, with their numbers:

```sh
target/release/continuon-mine allow --local --card-watts 300 --max-watts 150 --hours 8 --price 0.30
```

`--card-watts` is what the graphics card draws at full load, from its data sheet. `--price` is for one kWh in the owner's currency. The program shows what this allows and what the electricity costs at most, and the owner types `yes`. It makes a wallet for the coins, or takes `--address`. It mines alone, or with `--pool <port>` in a [pool](../../docs/mining-pool.md) on this computer. Once is enough for this computer. Then:

```sh
target/release/continuon-mine start --practice     # 10 blocks, on the processor
target/release/continuon-mine pause                # also: resume, stop, status
```

`start` runs a node if there is none, prints one JSON object on each line, and keeps running until it has its blocks (`--blocks`, at most 1,000 on the local test network). Run it where the owner can see it. Without `--practice` it needs [`continuon-gpu-miner`](../../docs/gpu-miner.md), the program for graphics cards, next to it: build it with `cargo build --release --locked -p gpu-miner`. On a graphics card it has only had a short test, without this command.

| Exit code | Meaning |
| --- | --- |
| 0 | Done |
| 3 | Only the owner can go on. The message says how |
| 1 | Anything else. The last line has a `code` and a `message` |

## Other test networks

The owner chooses the network in `allow`, and `start` has no option to change it:

| Option of `allow` | Network |
| --- | --- |
| `--local` | The one on this computer |
| `--network <file>` | The one in a [network file](../../docs/testnet.md#3-the-network-file), for a rehearsal |
| neither | The public test network that `continuon-node` knows. Today it stops, because none is open |

- **The permission is for one genesis ID.** `allow` shows it, so compare it with the announcement. The program for graphics cards compares it with your node again before each new job, and stops if another network's node has taken the port. A new round needs a new yes: `start` and `status` then say so.
- **Mining goes on until it is stopped,** or has as many blocks as `--blocks` says. Such a network has a real difficulty, so one card can search for hours or days without a block. `--practice` works only with `--local`.
- **Before the opening it waits,** and uses up none of the owner's hours. It begins 15 minutes before, when nodes start to take blocks.
- **Each network has its own place,** `network-<genesis ID>` in the program's directory, with its wallet and its node's data. The hours are counted together.
- **The node:** a program `continuon-node` that already runs on the port is used, if it is on the right network. Start it yourself if it needs options, such as `--private` for a rehearsal between private addresses, or `--announce` for a first node.
- For the public test network, build all programs from the tag of its release. Others do not know it.

## Pools

A pool decides who gets the coins of a block. So **only the owner chooses one,** with `allow --pool <port>`, and `start` has no option for it. The `started` event, `status` and `last_status` name it as `pool_port`, which is `null` for mining alone. `--practice` always mines alone, so it needs a permission without a pool.

If the pool shows a log with a fault, or no log for ten minutes when the miner wants to check it, the program ends with the code `pool_log`. From then on `start` and `status` answer `owner_needed` with the reason. Tell the owner, and do not look for a way around it. The owner can allow mining alone, or the same pool again if they know the reason, for example a new log of their own pool ([what to delete then](../../docs/gpu-miner.md#2-what-it-does)). To end both, stop the miner before the pool.

## What the owner can rely on

- Before the owner has said yes, `start` starts no miner, and it refuses in a sandbox. A test checks this for each reason to refuse. The program for graphics cards checks the permission, the network, the address, the pool and the load itself too, also when somebody starts it directly. Two things get past the owner then: short tests need no permission, however many follow each other, and nobody counts the hours if another program controls it. The practice miner does not ask at all when somebody starts it directly.
- **Hours:** counted over the last 24 hours and the hour that has begun, also after a restart.
- **Watts:** a limit on the average. The card works only part of the time: 150 of 300 watts means half. The program does not measure the draw, so this rests on the number that the owner gave. The card still draws up to its full power for moments, and some while it rests. For a fixed ceiling, set the limit of the card itself, for example with `nvidia-smi -pl`.
- **Stopping:** `continuon-mine stop`, Ctrl-C or closing the terminal. The card stops at once. With a slow pool the program can then take up to 25 minutes to check the pool's log. If the program is killed, the miner stops too, but a node that it started goes on. The node does not mine, and the next `start` uses it.
- `continuon-mine revoke` takes the permission back and stops the mining.
- It never starts by itself, and an agent has no option to change the address or the pool that the owner saw. In a pool, the owner's part of each block goes to that address if the pool is honest. A dishonest pool, or another program that takes its port, can keep everything that was found since the last check of its log. The checks come with the first job, after 1, 2, 4 minutes and so on, at last every six hours, and at the end. If the program is killed, the one at the end is missing. The next start checks the log too, but it no longer knows what this miner found since the last check, so a dishonest pool can leave that out unnoticed. The program for graphics cards also checks that the node's block pays this address. The practice miner solves the block that the node gives it and does not check whom it pays. So with `--practice` this holds only if the node on this computer is honest: do not use `--node-port` for a node that the owner does not know.
- On a rented computer it asks whether the provider allows mining. It knows the large clouds, but not every rented machine.

**The limit of all this:** the permission is a file. A program that runs as the same user can forge it. It keeps honest agents within the owner's limits, and it does not stop malware.

## Not built yet

Mining for real, a check of the release (there is none), a pause when the owner uses the card for something else, a local MCP server, and rented machines. See [item T13](../../docs/roadmap.md#t13-rules-for-agent-mining).
