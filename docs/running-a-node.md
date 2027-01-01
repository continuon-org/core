# Running a node

- **Status:** Draft for Testnet v0 ([#86](https://github.com/continuon-org/core/issues/86)). Pre-launch: no coin exists yet.
- **Scope:** the program `continuon-node`, which joins the parts of a node: block storage, the block and spending rules, the [peer protocol](./p2p-wire.md), the [waiting transactions](./mempool.md) and the [interface for local programs](./node-rpc.md).
- **For tests only.** The [public test network](./testnet.md) is not open. So the program runs only the local test network and rehearsals, and coins there have no value.
- **Code:** [`crates/node-cli`](../crates/node-cli).

## 1. Two computers

```sh
cargo build --release -p node-cli -p devnet -p wallet

# On the first computer, here 10.0.0.1:
target/release/continuon-node run ./node-data --local --listen 0.0.0.0:19333

# On the second one:
target/release/continuon-node run ./node-data --local --listen 0.0.0.0:19333 --seed 10.0.0.1:19333

# On either, in another terminal:
target/release/continuon-node status
target/release/continuon-devnet mine rctn1... 10      # an address from continuon-wallet
```

The blocks appear on both. The wallet and `continuon-devnet mine` work with this node as they do with [`continuon-devnet run`](./node-rpc.md#5-a-local-test-network). Do not run both programs at once on one computer with the same port. [`AGENTS.md`](../AGENTS.md) §3 item 5 bans long mining on hosted computers.

| Option of `run` | Meaning |
| --- | --- |
| `--local` | Run the local test network. Without this option, `--network` or `--launch` the node would join the public test network, so today it stops and says that there is none |
| `--network <file>` | Run the test network in this file, for example a [rehearsal](./testnet.md#3-the-network-file). The node connects to the first nodes in the file |
| `--listen <address:port>` | Accept connections from other nodes. Without it the node only connects to others |
| `--announce <address:port>` | The address at which others reach this node. It is passed on to them. Needs `--listen` |
| `--seed <address:port[=operator]>` | A node to connect to first. Can be repeated. Seeds with the same operator name count as one source. They take the place of the first nodes in the network's file |
| `--rpc-port <port>` | The port for programs on this computer, 19332 if it is left out |
| `--launch <file>` | Run a rehearsed launch. The file is the answer of the [launch tool](../tools/genesis-beacon/LAUNCH.md#from-the-answer-to-a-node). The node derives the genesis block itself and stops if it does not have the ID in the answer |
| `--drop-signatures` | Delete the signatures of blocks older than about 15 days, once the node has checked them. A year of full blocks then takes about 11 GB in place of 492 GB, without the [database](./node-storage.md#1-where-the-space-goes). The node no longer gives old blocks to new nodes, so the first nodes of a network should not use it. It cannot be undone: to get the signatures back, start with an empty directory |
| `--private` | With `--network` or `--launch`: the nodes have private addresses, such as 10.0.0.1 |

A node without seeds and without known nodes takes itself for the first one of its network and starts with the chain it has. A node that names a seed looks for the best chain first. If two nodes name each other, the one that starts first tries again about once a minute, so the first contact can take that long.

If a node loses the only other node it knows, for example because that one restarts, it tries again after about a minute on the local test network and with `--private`. On a public network this takes 16 to 32 minutes. Restart the node to connect at once.

## 2. Stopping and restarting

Ctrl-C or SIGTERM stops the node after the block that it is checking. A second signal ends it at once. That is safe too, as is a crash or a power cut: at the next start the node goes back to the last block that is whole on disk and downloads the rest again.

One case takes longer: if the network was split for more than 15 days, the node may have to [connect the better chain from its first block on](./node-storage.md#7-undo-data). That can take hours. The node prints nothing and answers nobody meanwhile, and the first signal counts only when it is done. A second signal is safe here too. The next start goes on where the node stopped, before it prints its first line.

The node ends by itself, with an error and exit code 1, when it cannot go on, for example when a write to its database fails in a way that needs a new start. A service manager should then start it again.

A wrong bit in the memory or on the disk must not take the node off the chain without a word. The node therefore checks `index.redb` against its checksums at every start, and each row again when it reads it. If it finds damage while it runs, it ends as above. If it finds damage at the start, it makes the file again from the blocks. With a long chain, this takes hours.

A bit can also have been wrong before the checksum was computed. The node may then refuse a good block. As long as it refuses a block whose chain has more work than its own, `continuon-node status` says so, and `synced` is `false`. Such a block can also really be bad, and then the honest chain soon has more work. If other nodes accept the block, stop the node, delete `index.redb` and start it again. The node does not do this by itself, because anyone who mines a bad block could then keep every node that restarts busy for hours.

While the disk is full, the node keeps its last good state and refuses new blocks. If a block from another node cannot be put aside in `bodies/`, the node reports the failure and tries again. If a write to `blk*.dat`, `index.redb` or `headers.redb` fails, it ends as above. New headers are written once a minute, so a node whose disk stays full usually ends within a minute.

| In the directory | Content | If it is lost |
| --- | --- | --- |
| `blk*.dat`, `thin*.dat` | Every block, in `thin*.dat` [without its signatures](./node-storage.md) | The node refuses to start ("the archive is missing"). Delete `index.redb` too, and it downloads all blocks again |
| `index.redb` | The unspent coins, and what it takes to go [15 days back](./node-storage.md#7-undo-data) | Made again from the blocks, also if it is damaged |
| `headers.redb` | The headers of all known chains | Made again from the blocks and from other nodes |
| `bodies/` | Blocks that wait for the one before them | Emptied at every start anyway |
| `waiting` | Transactions that wait for a block | They are gone, unless another node or the wallet sends them again |
| `peers.dat` | Addresses of other nodes, saved every 10 minutes and at the end | The seeds name others |
| `synced` | Nothing. It is there once the node has caught up with all its seeds | The next start waits for the seeds again |

Only one program can use the directory at a time.

## 3. What the node says

`continuon-node status` shows the answers of [`getchaininfo`](./node-rpc.md#getchaininfo) and [`getnetworkinfo`](./node-rpc.md#getnetworkinfo), among them the release and the name of the network. `continuon-node version` shows the release alone. The program also prints a line when its height or its state changes, at most every five seconds.

## 4. Limits of this draft

- The interface for programs answers only on 127.0.0.1 and has no password. Any program on the computer can use it.
- The local test network counts as private, so the node accepts private addresses and tries a lost node again sooner. Every other network counts as public unless `--private` is there.
- Seeds are IP addresses, not names. There is no list of public seeds, because there is no public network.
