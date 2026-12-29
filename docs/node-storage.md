# What a node stores, and what it can drop

- **Status:** Draft for Testnet v0 ([#86](https://github.com/continuon-org/core/issues/86) slice N2). Pre-launch: no coin exists yet.
- **Scope:** how a node can drop old signatures and keep the rest of every block, how long it keeps the data to take blocks back, what it can still do afterwards, and why nodes do not share an archive among them yet. None of this is a consensus rule. No block becomes valid or invalid by it, and every node can choose differently.
- **Code:** [`crates/node/src/thin.rs`](../crates/node/src/thin.rs) describes the file format, [`archive.rs`](../crates/node/src/archive.rs) replaces the files, and `ChainStore::drop_signatures` in [`chain.rs`](../crates/node/src/chain.rs) decides which signatures go. The option `--drop-signatures` of [`continuon-node`](./running-a-node.md) turns it on.

## 1. Where the space goes

Continuon uses hash-based signatures, which are safe against quantum computers but large: 7,856 bytes each. A block full of payments with one input and two outputs holds 233 of them, or 98% of its bytes. A node needs a signature once, to check it. After that it needs the rest of the block, to rebuild its list of unspent coins, and the signature only to pass the block on.

One year of such full blocks, from the [calculator](../tools/node-costs/README.md):

| Part | Now | Without old signatures | |
| --- | --- | --- | --- |
| Blocks | 492 GB | 10.8 GB | `[computed]` |
| The newest 10,800 blocks, still whole | in the line above | 20.2 GB, once and not each year | `[computed]` |
| Undo data, to take the last 10,800 blocks back | 0.4 GB, once | 0.4 GB, once | `[computed]`, before the overhead of the database |
| Unspent coins | 5.5 GB | 5.5 GB | `[computed]`, before the overhead of the database |

The database takes about 2.2 times the bytes in it `[measured]`, so with its list of blocks it comes to about 13 GB on disk after that year. If it kept all undo data, it would be 35 GB (section 7).

Dropping signatures does not help against blocks that hold few of them. The worst ones only split coins: 50 GB of blocks and up to 210 GB of database in a year. The weight of an output is what limits those.

## 2. How signatures are dropped

The archive consists of files of 128 MiB, `blk00000.dat` and so on. When every block of the active chain in a file is old enough, the node writes `thin00000.dat` with the same blocks but without the signatures, makes it durable, reads it once more, and only then deletes the old file. If the power fails in between, both files are there and the old one counts.

- **Only signatures go.** The header, every transaction, and the kind and public key of each signature stay.
- **Only checked blocks lose them.** A block that is not in the active chain at that moment stays whole inside the new file, because this node may never have checked it. So a missing signature always means that this node has accepted the block.
- **Nothing else changes.** Each block keeps its position, so the database and everything that refers to the archive stay as they are.

A full file of 71 blocks shrinks from 133 MB to 2.9 MB in about 2 seconds `[measured]`. The node does nothing else with its blocks meanwhile. A file of nearly empty blocks takes longer, about 12 seconds `[measured]`, but it holds the blocks of a year and a half.

**How old.** With [`continuon-node run --drop-signatures`](./running-a-node.md) the last 10,800 blocks, or 15 days, keep their signatures. A node that offers `RECENT_BLOCKS` promises the last 10,080 ([peer protocol](./p2p-wire.md)), and the difference leaves room for a branch that overtakes. In the code the number is a parameter.

**When.** The program looks every five seconds and does one file at a time, also during the first sync. After an error, such as a full disk, it says so, loses nothing and tries again after 10 minutes.

## 3. When the chain reorganizes

A reorganization works at any depth, in both directions. One of more than 15 days takes much longer (section 7).

- **Away from blocks without signatures.** Taking a block back needs undo data, not signatures.
- **To another branch.** Its blocks are whole, and each is checked in full.
- **Back again.** The node had accepted the blocks without signatures, and that answer still holds: the ID of a block fixes every block before it, and so every coin that it spends. The node checks all other rules again.

## 4. When the database is rebuilt

The database can always be made again from the archive, and the node does so by itself [if it finds damage](./running-a-node.md#2-stopping-and-restarting). For a block without signatures the node checks the proof of work, that the transactions are the ones the header names, amounts, locks and every other rule. It cannot check the signatures again, nor that the header commits to them.

So it trusts its own disk for that, as it trusts its own database today. Two limits follow:

- **Do not copy such an archive from someone else.** Whoever made it could have left out signatures that were never valid. Someone who copies whole files has them checked when the database is rebuilt.
- **A fault in the signature check cannot be looked for later** in blocks whose signatures are gone. It needs a node that kept them.

## 5. What other nodes notice

A node answers `notfound` for a block without signatures, as for one that it does not have. It never sends an incomplete block. A node that has dropped signatures must therefore not offer `FULL_HISTORY`. It offers `RECENT_BLOCKS` instead, from its start with the option on, and also later without the option.

**Old blocks come only from nodes that keep everything.** A node does not ask a peer with `RECENT_BLOCKS` alone for older blocks. If fewer than three of the peers it has chosen keep the next one, it replaces one of the others each minute, with three to five of them one every 10 minutes ([peer protocol](./p2p-wire.md#8-blocks) §8). While no peer at all keeps it, the node does not count as caught up, and the program says what is missing.

**Wallets read such blocks as before.** [`getblock`](./node-rpc.md#getblock-height) gives a block with zeros in place of the signatures and says so. A wallet compares the transactions with the header, and never needed the signatures.

**A new node still checks everything itself,** as the [Constitution](../CONSTITUTION.md) demands. It downloads whole blocks from nodes with `FULL_HISTORY` and checks every signature before it drops any. For that, some nodes must keep everything. Dropping is therefore a choice of the operator, and the default is to keep.

If no node kept the old signatures, new nodes could no longer check them, and nobody could bring them back. A shorter proof of the past could replace them one day. That is a separate question.

## 6. Sharing the archive: not before the testnet

The idea: each node keeps the signatures of a few parts of the past, so that together they hold everything. **This is a poor trade today.**

**It needs many nodes.** Suppose the past has S parts and each node keeps k of them, chosen at random. A part is lost with probability (1 − k/S)^N when N nodes take part. For a chance of at most one in a million that any part is lost `[computed]`:

| Each node keeps | Space for a year of full blocks | Nodes needed |
| --- | --- | --- |
| 1 part of 10 | 48 GB | 153 |
| 5 parts of 100 | 24 GB | 360 |
| 1 part of 100 | 5 GB | 1,833 |

These nodes must be online, independent and honest. With 20 nodes that keep one part of 10, each part is missing with probability 12%, so on average one of the ten is lost.

**Nobody can count the copies.** A hostile node cannot forge a block, because the header commits to the signatures. But it can run many nodes that claim a part and never send it. An honest node sees that only when it asks. The network could then believe in many copies and have none.

**It slows down new nodes.** Each part comes from fewer nodes, and a node sends at most 2 MiB each second to one peer.

**Waiting costs nothing.** A year of full blocks takes 0.5 TB, which a few operators can keep in full. A part list can be added later without a new protocol version: 62 bits for what a node offers are unused, and nodes ignore those they do not know. The testnet should show how many nodes stay online, how full blocks are, and how many operators keep everything. If fewer than five independent operators do (a rule of thumb, not a calculation), this question comes back.

## 7. Undo data

To take a block back, a node needs the coins that the block spent. The database keeps them as undo data. Every node keeps it for the last 10,800 blocks of its chain, or 15 days, and drops the rest in the same step that adds a new block. There is no option for it, because nothing is lost: the blocks are enough to find the coins again. The database uses the freed space again and does not shrink by itself.

**A deeper reorganization starts from the first block.** If a chain with more work leaves the node's own more than 10,800 blocks back, the node forgets its list of unspent coins and connects the better chain from its first block on. It does this by itself, and an interruption costs only the blocks since the last commit. But it takes roughly 5 hours for each year of full blocks `[computed]`, with one core for the signatures, and the node answers nobody meanwhile.

Such a chain needs more work than the whole network did in those 15 days. It can come from a network that was split for that long, or from an attacker with most of the computing power. A new node can also meet a cheap one: someone shows it a long chain with little work before it hears of the real one. Little time is lost then.

If such a chain breaks a rule, the node finds that out on the way and returns to its own chain, again from the first block. It does not remember this over a restart, and checks the chain again after each one until its own has more work.
