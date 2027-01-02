# Miners on other computers

- **Status:** Draft and first working version (item T12 of the [testnet work list](./roadmap.md#testnet-work-list), [#95](https://github.com/continuon-org/core/issues/95)). For test networks only.
- **Scope:** the connection between a [pool](./mining-pool.md) and miners elsewhere. It changes neither how the pool counts and pays, nor any consensus rule.
- **Code:** [`remote.rs`](../crates/mining-pool/src/remote.rs) (the pool's side), [`proxy.rs`](../crates/mining-pool/src/proxy.rs) (the miner's side), [`wire.rs`](../crates/mining-pool/src/wire.rs) (messages), [`sign.rs`](../crates/mining-pool/src/sign.rs) (the pool's key).

A pool that only miners on the same computer can reach is of no use. But a pool that listens to the whole internet is open to anybody, and whatever lies between it and a miner can read and change what they send. This page says how both sides stay safe.

## 1. The design in short

```text
continuon-pool mine, audit ── this computer only ── continuon-pool connect ══ internet ══ continuon-pool run ── its node
        └── the miner's own node
```

- **The miner's side is a program of its own,** `continuon-pool connect`. It keeps one connection, checks everything that comes, and then looks like a pool on the miner's computer. `mine` and `audit` work with it without any change. All of the checks of [section 7 there](./mining-pool.md#7-checking-the-pool) still hold.
- **The pool has a name:** the digest of the first line of its log, which contains a public key. A miner gets it together with the address, for example from the pool's web page: `<name>@<host>:<port>`. Whoever gives a miner a false name can send it to another pool, as with any address.
- **The pool signs every job.** The header of a job fixes the payments, the transactions, and every earlier line of the log. So one signature covers all of it.
- **The line is not encrypted.** Section 5 says what a listener sees.
- **The pool's node and its simple interface stay closed to the outside.** Remote miners reach only the few messages of section 2.

## 2. Messages

Each message is a length of four bytes, lowest first, and as many bytes of JSON.

| From the miner | Answer |
| --- | --- |
| `hello`: version, and the name of the log it wants | `welcome`: network and first line of the log. The connection ends if the name is another one |
| `payee`: somebody who is paid for work from here | None. Jobs come by themselves |
| `share`: job, payee, nonce, and an `id` | The number of shares so far, or the reason of a refusal, with the same `id` |
| `transaction`: a part of a transaction of a current job | Up to 64 KiB of it |
| `parent`: a part of the block before a current job | Up to 64 KiB of it |
| `log`: a position in the log | Up to 128 KiB of whole lines. No lines at its end |
| `ping` | The number of the latest job |

**Only jobs are signed.** All other answers can be changed on the way, so the miner's side takes none of them on trust: a signed job commits to every byte of the log before it, a block and its transactions have the digests in a header, and whether a share counts and which job a block was is read from the log.

The pool sends each new job to all of them: header, coinbase and its Merkle proof, the digests of the other transactions, and the signature. The miner's side takes the other transactions from the miner's own node, by their digests, and fetches from the pool only what is still missing.

**The signature** is SLH-DSA-SHA2-128s, one of the schemes of the chain, over the SHA3-256 digest of a tag, the name of the log, the number of the job, and the header without its nonce. Signing takes about 0.36 s, because the code signs twice to notice an error of the computer, and checking takes 0.16 ms `[measured, one computer]`. A miner therefore learns of a new block this much later, which is 0.3% of two minutes `[computed]`. The fast variant signs in 8 ms, but its signature has 17,088 bytes instead of 7,856.

The key signs jobs and nothing else. **No coin belongs to it.** Whoever steals the file `pool-key` can make jobs that look like the pool's, but the miner's node still checks each block, and the log still shows each payment.

## 3. Attacks and what stops them

Each row has a test, in [`tests/remote.rs`](../crates/mining-pool/tests/remote.rs) unless another file is named.

**Somebody on the way** who can read, change, hold back and repeat every message:

| Attack | What stops it | Test |
| --- | --- | --- |
| Answer in place of the pool | The first line must have the digest that the miner knows | `another_pool_cannot_answer` |
| Change a job so that the thief is paid, or make one up | The signature | `nobody_on_the_way_can_change_a_job` |
| Change the transactions of a job, so that its block is worthless | The miner's side computes both Merkle roots of the header itself | `nobody_on_the_way_can_change_a_transaction` |
| Repeat an old job, so that the miner works in vain | A job must have a higher number than the last one. For the first job after a start, the miner's node knows the tip | `an_old_job_does_not_come_back` |
| Show the miner another log, to make the pool look dishonest or to hide its share | The log is read, kept and handed on only up to a signed job, because that job fixes each byte before it. The rest is forgotten when the connection ends or the pool has no more | `nobody_on_the_way_can_change_the_log`, `nobody_on_the_way_can_change_the_first_line` |
| Spoil a share and say that it counts, so that the pool seems to hide it | The miner's side looks for each accepted share in the log. If it is missing, the share is sent again. If that does not help, the message names both who can be at fault | `a_false_answer_about_a_share_shows` |
| Say that all shares count and keep them back, so that the miner works for those whom the pool pays | No more work when an accepted share is not in the log after eight more signed jobs or 80 seconds, and somewhat later during the first copy of the log (section 5) | `nobody_works_long_for_a_thief`, `the_work_goes_on_when_the_log_comes`, `a_long_log_has_more_time` in `proxy.rs` |
| Give a false number for the latest job, so that the log seems to lack the newest shares | The log must have all jobs and accepted shares of this miner, whatever the pool says | `a_false_answer_about_the_latest_job_does_no_harm` |
| Change the block before a job, or say that it was another job | The block must have the ID in the signed job, and both Merkle roots must fit. Which job it was is read from the log | `nobody_on_the_way_can_change_the_block_before_a_job` |
| Change a signature in a transaction, which leaves its ID as it is | The second Merkle root of the header | `nobody_on_the_way_can_change_a_signature` |
| Send commands to the miner's terminal inside a text | Only printable ASCII is shown, and at most 200 characters | `a_text_from_the_way_is_harmless` |
| Name oneself as the payee of a new pool, whose blocks pay one payee until the first share | Only the operator can name that one. The payees that miners elsewhere send only tell the pool whose nonces to expect | `nobody_on_the_way_can_name_who_is_paid`, `the_key_belongs_to_the_log` |
| Copy a share and send it as one's own | The payee is part of the hashed nonce. For another payee it is another hash, which is worth nothing | `a_stolen_share_pays_its_owner` |
| Send a share again to have it counted twice, or before its owner does | It counts once, for its owner, whoever sends it. The owner's own message then gets the same answer | the same |
| Break the connection between a share and its answer | The share is sent again after the next connection, and counts once. If the pool finds it too old by then, the log decides whether it counted | `a_share_survives_a_lost_connection`, `a_share_survives_a_long_break` |

**This is the difference to Stratum V1,** the protocol of most Bitcoin pools, in which the connection and not the work says who is paid. There, whoever controls the line gets the miner's work paid to themselves. That is [well described](https://petsymposium.org/popets/2017/popets-2017-0028.php) and [still happens](https://braiins.com/blog/bitcoin-hashrate-hijacking-unencrypted-stratum-v1). Here a share always belongs to its owner, but whoever controls the line can still keep it back (section 5).

**Somebody who connects to the pool:**

| Attack | What stops it | Test |
| --- | --- | --- |
| Many connections, to take all places | At most 16 from one address and 500 in all. If all are taken, one goes that has sent no counted share for an hour: the one that has been there longest, times how many came lately from the same place. A miner who works keeps its place, and finds one again after a broken connection. This holds for 64 places of each IPv4 /24 or IPv6 /48, those that have been there longest. The others of such a network can be taken like those of newcomers | `a_flood_does_not_push_miners_out`, `a_miner_finds_its_place_again`, `one_site_cannot_hold_all_places` in `remote.rs` |
| Silent connections from an address that a miner shares with others | If an address has 16 places, one of its own goes by the same rule | `a_shared_address_stays_open` in `remote.rs` |
| Connections that say nothing, or something else | 10 s for the first message, 150 s between two | `strangers_lose_their_places` |
| Messages that are too long, or come byte by byte | 1,024 bytes at most, refused by their length alone. 20 s for a whole message, whatever comes in between | `messages_have_a_limit`, `a_slow_transfer_ends` in `wire.rs` |
| Asking for much and reading nothing | Each connection has threads of its own. A message that is not taken in 20 s ends it | `a_deaf_connection_stops_nobody` |
| Asking for much and reading all | 10 MiB at once and 512 KiB a second for each connection. Each message counts as 1 KiB at least, also one without an answer. The next question is read only after that | `a_greedy_connection_waits_alone` |
| Having the log, blocks or transactions sent again and again over many connections | 64 MiB at once and 4 MiB a second for all together who have no counted share. Then each question waits for its turn. The network that has had the least goes next, counted in KiB (each turn as 16 at least, because it is also work for the pool's computer), where a network is what one customer can usually get (an IPv4 /24 or an IPv6 /48). Inside it, the addresses take turns (IPv6: /64), not the connections or questions. New jobs, and those who work, are not part of this limit. A connection that has not sent a counted share itself, but comes from an address that has, shares one budget of 10 MiB and 512 KiB a second with all that came from there before it | `strangers_share_one_budget`, `strangers_cannot_hide_the_log`, `a_new_miner_gets_its_turn`, `a_turn_is_not_blocked`, `strangers_take_turns`, `turns_count_what_is_sent` `new_networks_do_not_stay_ahead`, `an_address_has_one_budget` and `a_new_connection_has_no_new_budget` in `remote.rs` |
| Many wrong or repeated shares | Each costs one hash, and as much of the budget as 15 KiB. After 20 the connection ends. Late shares are not counted, because honest miners send them too | `a_stolen_share_pays_its_owner`, `a_greedy_connection_waits_alone` |
| Making the miner's side keep much | It hashes unconfirmed lines and reads nothing in them. It remembers the places of the last 64 jobs among them | `made_up_jobs_take_no_memory` in `proxy.rs` |
| Many payees | 16 for each connection. After a connection has ended, its payees are remembered until the next tip, so that a block of theirs still counts as a share: 100 from each network (IPv4 /24 or IPv6 /48), and 100,000 together. Miners on the pool's computer have a list of their own. Whoever has a share in the log is always known | `strangers_lose_their_places`, `a_program_has_few_payees`, `strangers_do_not_fill_the_list_of_those_who_left` |

**A dishonest pool** can do to remote miners what it can do to local ones ([sections 1 and 7](./mining-pool.md#1-what-the-operator-can-and-cannot-do)), and the same programs notice it. The signatures add one thing: a pool that shows two miners different logs has signed two jobs with one number, or two logs with one name. **Both signatures together prove it to everybody.** The miner's side reports it if both jobs reach the same miner. Two miners can notice it with [`continuon-pool compare`](./mining-pool.md#comparing-with-other-miners). No program collects the two signatures of different miners yet. The miner's side also limits what the pool can send: a message has at most 1 MiB, a block has the size that consensus allows, and the log 1 GiB.

## 4. Limits

| Limit | Value | Why |
| --- | --- | --- |
| Places | 500 | Many systems allow a program 1,024 open files, and the pool needs some of them |
| Places for one address (IPv4) or network (IPv6 /64) | 16 | Several machines behind one connection of a household or a small farm. `connect` needs only one for all machines at one place |
| Places that work keeps for one IPv4 /24 or IPv6 /48 | 64 | One customer can have so many addresses. If all 500 places are taken, the others of such a network can be taken away like those of newcomers |
| Time in which a counted share keeps a place | 1 hour | A miner chooses a level at which it sends a share every few minutes at most |
| Time in which a counted share keeps one place for the next connection from the same address | 1 hour, for 10,000 addresses | Otherwise a miner is a newcomer after each broken connection. The pool writes this down once a minute, in the file `worked-lately.json` that only its user can read, so it also holds after a new start. Such a connection also does not wait with the strangers for a part of the line, as soon as the pool has noticed that the old one is broken |
| Without a job for | 60 s | Then the miner's side connects again. An honest pool makes one every 15 seconds |
| Waiting time after a failed connection | 1 s, doubled up to 15 s, and up to twice that by chance | So that not all come back at the same moment |

## 5. What stays possible

- **Whoever controls the line can cut it.** The miner then earns nothing until it finds another way, but loses nothing that it has. If they only delay messages, or answer that a share came too late, `mine` can report that the pool refused too many shares, although the pool is honest. If they hold back the newest jobs and also change the pool's word for the latest one, the log ends too early, and `audit` can miss a block in it. `mine` and `audit` therefore say who can be the cause if the pool is on another computer: also somebody on the way if it is about time, refusals or missing answers, and only the pool if it is in what the pool has signed.
- **Before a pool's first share, each block pays its whole reward to the payee that the operator has named** when it opened the pool to other computers (section 6). A new log has nobody else to pay ([section 3 there](./mining-pool.md#3-sharing-the-reward)).
- **Whoever controls the line can make a miner work for others for a short time.** They change the payee that the miner names, so that the pool does not know whose blocks it finds. They keep its shares back and say that they count. The blocks then pay those whose shares are in the log, and the miner gets nothing for its work. In a new pool, one share of their own is enough to be the only one. In a pool with many miners, the thief gets only its usual part of these blocks. The miner's side stops this: it gives out no more work when an accepted share is still not in the log after eight more signed jobs, or after 80 seconds. The pool makes a job every 15 seconds, and one after each block. **A miner who does not have the pool's log yet gives a thief more time,** because an honest pool needs time to send it: one more job, and ten more seconds, for each 256 jobs that are missing, and 56 at most. In a pool that is a day old, that is about 5 minutes in all, and after three days or more almost 11. A log of a month with 100 miners is larger: at 512 KiB a second it takes about half an hour, and the miner has no work for a part of this time `[computed]`. The graphics card miner ends after ten minutes without a job, although the pool is honest. So start `connect` first, let it copy a long log to the end, and then start the miner. When the log has the share, the work goes on. If it does not come within 30 seconds, `mine` ends with a message. Who starts it again on the same line can lose the same time again. If the first copy of an honest pool's log takes longer, the miner waits once for the rest of it.
- **A listener sees who is paid, how much work they do, and from which address.** The published log shows the first two anyway. The address is new. The pool's computer also keeps the addresses of those who worked in the last hour, in a file. If the pool stops, the file stays as it is until the next start. Encryption that lasts against quantum computers needs a key exchange with lattices, and the project does not use those in the node ([first testnet, OPEN-1](./p2p-wire.md)). Who wants to hide the address can use a VPN or Tor.
- **A large flood can still fill the pool's line** before it can refuse anything. Only the operator's network can stop that. Section 3 protects the places, not the bandwidth.
- **A new miner has little time in a flood.** It gets a place, but keeps it only until enough others have come:

  | Flood | A newcomer keeps its place for (median) |
  | --- | --- |
  | 250 connections a second, random addresses | 1 s |
  | 25 a second, random addresses | 15 s |
  | 250 a second from 10,000 fixed addresses | 40 s |
  | 250 a second from 1,000 fixed addresses | 407 s |

  `[simulated in the review of this page, with 100 places held by miners who work]` With real difficulty a first share takes minutes, so nobody new can join during a large flood of the first kind. After a new start of the pool, everybody is new who has not worked in the hour before. Those who have worked in the last hour stay, and come back after a broken connection. In a test with the real programs and the first kind of flood, a miner that was there before and one that came in the middle both worked on, because shares are easy on the local test network. The pool used 506 files and 21 MB of memory `[measured, one run of 45 seconds]`. Somebody with addresses in eight networks (IPv4 /24 or IPv6 /48), and a little real work for each connection, can fill all places for good. At the easiest level, 500 shares an hour are half a block's worth of work, or 1.6% of what the network does in that time `[computed, two minutes for a block]`. They pay for it with that work, and are paid for it like all others.
- **Strangers can slow each other down.** If many ask for the log, blocks and transactions without working, a new miner waits longer for its first job. Each IPv4 /24 or IPv6 /48 gets the same part of the 4 MiB a second, however many connections and addresses it has, and whatever it asks for. So a new miner next to one other network gets half, and next to 100 it gets 40 KiB a second `[computed]`. A full block is 4 MiB on the line, because the bytes are sent as hex digits, and then takes almost the two minutes until the next one. With a node of its own, the miner needs much less than that. Next to more networks, nobody without a node can join until the flood ends.
- **Many honest miners can do the same if they come at once,** for example when a pool opens. If none of them had a node of its own, the pool could give a full block to about 120 miners before the next one `[computed]`. With more, most would have no work until their first counted share. After a new start this no longer holds for miners who worked in the hour before, for one connection from each address. A pool that was away for more than an hour has only newcomers. Miners with a node ask only for the few transactions that it does not have.
- **The first copy of a long log takes time.** At 512 KiB a second, a log of 45 MB takes a minute and a half `[computed]`, and until then `mine` and `audit` say that the log is still on its way. Only a signed job confirms it, and the first one that does is at its end. So a first copy starts anew after a broken connection. Later ones go on from the last confirmed line.
- **Traffic.** After each block a miner's side needs the transactions of the first job, at most about 2 MB of them. It asks the miner's own node for a block first (`getblocktemplate`, at most once a second) and the pool for the rest. A node without them, one that does not answer within two seconds, or none at all, only means more traffic: each transaction must have its digest, and all together the Merkle roots of the signed header. The log grows by about 28 MB a day with 100 payees `[estimate]`.
- **More than 500 connections** need a second pool, or a later version that does not use two threads for each.

## 6. Trying it

On the pool's computer, with a [node](./running-a-node.md) on port 19332:

```bash
target/release/continuon-pool run /tmp/continuon-pool 19333 19332 0.0.0.0:19335 <address>
```

The last address gets the reward of all blocks before the pool's first share, for example the operator's own. A new pool does not open without one. It prints the pool's name and where it listens. On the miner's computer, with a node of its own on the same network:

```bash
target/release/continuon-pool connect /tmp/continuon-far <name>@<host>:19335 19333 19332
target/release/continuon-pool mine <address> 200
target/release/continuon-pool audit
```

**On the local test network, ask for at most 40 shares at a time.** A block takes about 15 hashes there, so the time for a signature is longer than the time for a block. The miners wait for most of the time, and `mine` then blames the pool: after 5 seconds and half of its run without a job on the tip, it stops. With two minutes between blocks, the wait is 0.3% of the time.

`mine` and `audit` need up to 30 seconds longer than with a pool on the same computer. They wait for the next signed job, because only that one confirms the end of the log. `account` does not work this way: it is the pool's own word, and `audit` says the same with proof.
