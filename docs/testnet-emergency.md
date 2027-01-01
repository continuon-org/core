# Testnet emergency plan

- **Status:** Not in use yet: the public testnet has not opened. Pre-launch: no coin exists yet, and testnet coins will have no value.
- **Scope:** Item T8 of the [testnet work list](./roadmap.md#testnet-work-list). It extends [`SECURITY.md`](../SECURITY.md), which says where to report a flaw.

## If something looks wrong

1. **Read the [Testnet status issue](https://github.com/continuon-org/core/issues/832)** or [continuon.org/status](https://continuon.org/status). They say if there is a known problem and what to do.
2. **Check that you run the current release** and the right network. `continuon-node status` shows your genesis ID, the ID of the network's first block. The page [`docs/testnet.md`](./testnet.md#1-the-current-round) shows the current one.
3. **Compare your chain with someone else's,** as described [below](#compare-your-chain).
4. **Report it** in a new issue, with your release, the output of `continuon-node status` and the last lines that the node printed. Report a flaw that could harm someone's computer [privately](https://github.com/continuon-org/core/security/advisories/new).
5. **Leave the node running and keep its data,** unless a notice says otherwise or the flaw could harm your computer.

## Who does what

- **The maintainer, `@richardmentormatch`,** is the only person who announces an incident, publishes a release or resets the testnet. There is no deputy and nobody watches around the clock. While the maintainer is away, nothing is announced, and running nodes carry on without them.
- **AI agents** may watch, investigate and draft. The maintainer approves every notice before it is posted.
- **Node operators** decide what they run. No notice can change a running node, and the program has no switch to stop the network or refuse a chosen block.

## Where notices appear

| Place | Use |
| --- | --- |
| Pinned [Testnet status issue](https://github.com/continuon-org/core/issues/832) on GitHub | The live record. Only maintainers can write in it. Subscribe to it to get every notice |
| [`docs/testnet.md`](./testnet.md) | The current round, genesis ID, release and first nodes. It can lag behind the issue by some hours |
| [continuon.org/status](https://continuon.org/status) | The same notices, hosted away from GitHub. It is meant for the case that GitHub is down or an account is stolen, but is not ready for that yet ([list below](#before-the-testnet-opens)) |

The maintainer aims to post a first notice within an hour of learning of an incident, even if the cause is unknown, and an update at least once a day until it is over.

**A real notice never asks for** a recovery phrase, a key, a payment or access to your computer. Ignore instructions that appear only in a chat, an email or on social media. If the two places for notices contradict each other, install nothing and wait.

## Compare your chain

Pick a height about ten blocks below the newest one. Both people run this with the same number:

```sh
curl -s http://127.0.0.1:19332/ -H 'Content-Type: application/json' \
  -d '{"jsonrpc":"2.0","id":1,"method":"getblock","params":{"height":1000}}' \
  | grep -o '"id":"[0-9a-f]*"'
```

The same ID means the same chain up to that block. Different IDs in the newest block or two are normal and settle with the next blocks. Different IDs ten blocks down are worth a report. If a command prints nothing, that node does not have the block yet or is not running.

## The likely cases

### 1. Two chains

**Which one is right**

- **If both follow the rules,** the one with the most work is right. Nodes switch to it by themselves once they can reach each other, even if that undoes payments. Nobody chooses. If the split lasted more than about 15 days (10,800 blocks), each node on the other chain [connects the whole better chain again](./node-storage.md#7-undo-data). That can take hours, and the node does not answer meanwhile.
- **If only one follows the rules,** that one is right, however many nodes or miners the other has. The written rules decide: the locked Lean statements and the [specification](../rfcs/specs/wave2-tier1-consensus.md), not what a program does.

**The maintainer** finds the first block where the chains differ. The notice gives its height and both IDs, and says which one follows the rules and why.

**Node operators** install the current release if theirs is older, then restart the node so that it connects again at once. After ten minutes they compare their chain at the height in the notice. If their ID is not the right one, it depends on the notice. If both chains follow the rules, they keep the data and look for a connection problem, because the node switches by itself. If the notice says that the other chain breaks a rule, they [start fresh](#starting-fresh), because a node does not check its old blocks again. Do not count payments as final until the notice says that it is over.

### 2. Blocks are slow or have stopped

**Slow blocks alone are no emergency.** Difficulty falls only after a block is found, and then by at most half for every two days of delay. If nine of ten miners leave, a block takes about 20 minutes at first, 11 after two days, 6 or 7 after four and 3 after eight. The first days of a new testnet are also slow on purpose.

**The maintainer** checks whether nodes refuse blocks (case 3) or miners have left. If they have left, the notice asks miners to come back. After three days without any block, the maintainer may reset the testnet.

**Node operators and miners** keep running. Waiting does not make the next block easier, so one more miner helps at once.

### 3. The program breaks a rule

Nodes crash on a block, refuse a good one or accept a bad one.

**The maintainer** posts a warning, then writes a test that shows the fault, fixes it and publishes a release. If nodes have accepted a bad block, the network goes on with the valid chain, as in case 1. The testnet is reset only if no valid chain is left to go on with, for example because nearly everyone built on the bad block, or if the written rule itself is wrong. A changed rule goes through the normal review.

**Node operators** install the release. They [start fresh](#starting-fresh) if the notice says so.

### 4. Someone can steal coins, create coins or harm your computer

**The finder** follows [`SECURITY.md`](../SECURITY.md). Flaws in test software are reported in public, except during a red-team window. A flaw that could harm a computer or reach files on it is reported privately.

**The maintainer** warns at once and says what is at risk, without details that would help an attacker harm computers. After the fix, the testnet is reset if coins were stolen or created in the chain that goes on.

**Node operators** treat every testnet payment as worthless until the notice says that it is over. If the notice says "stop your node", stop it at once and start it again only with the fixed release.

### 5. The first nodes are down

Nodes that are already connected carry on. Only new nodes are stuck, because the first nodes are how they find the others.

**The maintainer** asks the operators of the first nodes to restart them, and posts other addresses if they stay down.

**New nodes** add the posted addresses, best from three different operators: `--seed <address:port>`, once for each. These take the place of the first nodes that the program knows. Then compare your chain with someone else's, because a false first node can show you a false chain.

### 6. A false notice or a stolen account

**The maintainer** says so in the place that is still under their control, gives the last good release, and takes down what was false.

**Everyone else** installs nothing until both places agree again.

## Installing a release

Install only a release that a notice or [`docs/testnet.md`](./testnet.md) names. Run `sha256sum` on the download and compare the result with the one on GitHub and on `continuon.org/status`. Testnet releases carry no signature, so this check does not help if someone has taken over both places. You can also build the release yourself and compare.

## Starting fresh

This removes bad blocks that a node has accepted. The network and the wallet stay the same.

1. If a mining pool or a miner uses the node, stop it. Then stop the node.
2. Rename its data directory. Do not delete it until the incident is over, because it can show what happened.
3. Start the current release with an empty directory and the same `--seed` addresses as before, if you used any. The addresses of other nodes were in the old directory.
4. Check that the height rises, and compare your chain at the height in the notice.
5. Start the pool or the miner again when `first_sync_done` is `true` in `continuon-node status`. If the pool then says that the node's chain ends far below its highest job, it needs a new directory, and the work in its window is lost.

## When the testnet is reset

A reset is a new network with its own first block and round name, such as testnet-2. All coins of the old round are gone.

| Reset | No reset |
| --- | --- |
| Nodes have accepted a block that breaks the rules, and no valid chain is left to go on with | Blocks are slow |
| A rule itself has to change | Some nodes have accepted a bad block, and the valid chain goes on |
| Coins were stolen or created through a flaw, in the chain that goes on | A longer valid chain has undone payments |
| No block for three days, and miners do not come back | Somebody lost their own test coins |
| | The first nodes are down |

The maintainer announces a reset at least 48 hours before the new round opens, so that everyone can mine from the first block. To join it:

1. Install the new release and [start fresh](#starting-fresh), but with the `--seed` addresses of the new round, if the notice names any.
2. Compare the genesis ID with the notice.
3. Make a new wallet. The old one belongs to the old round.

## Text for a notice

> **[Time in UTC] Testnet incident: [one line]**
>
> **What we know:** [what happens, since which height]
>
> **Who is affected:** [releases, miners, new nodes, everyone]
>
> **What to do:** [keep running / install release X / stop your node / start fresh]
>
> **Right chain:** [height and block ID, or "not known yet"]
>
> **Next update:** [time in UTC]

The last notice says that the incident is over, what caused it and what now prevents it.

## Before the testnet opens

- [ ] The [Testnet status issue](https://github.com/continuon-org/core/issues/832) is pinned. It exists, and only maintainers can write in it
- [ ] [continuon.org/status](https://continuon.org/status) can be changed while GitHub is down, and stays under the maintainer's control if the GitHub account is stolen. So far the page is hosted away from GitHub, but every change to it goes through GitHub
- [ ] Every operator of a first node is subscribed to the issue
- [ ] There is a private place to prepare and test a fix, and the maintainer has checked who can read it. It exists, and a practice change passed the tests there. We need it because [`SECURITY.md`](../SECURITY.md#what-happens-to-a-private-report) promises private fixes the same tests
- [ ] One practice run: split a private test network with a planted fault, find the first different block, post a notice, publish a fix and bring all nodes back to one chain, also those that had accepted the bad block

## The real network has no reset

This plan is for the testnet only. After launch the rules are frozen, nobody can undo blocks or reset the chain, and changed rules make a separate network ([`CONSTITUTION.md`](../CONSTITUTION.md) §1.7) that each holder can refuse. A release may only repair a program that breaks the frozen rules. The real network needs its own plan before launch.
