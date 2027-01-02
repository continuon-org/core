# What a rewrite of the chain can do to a payment

A branch with more work can replace the newest blocks. This page says which payments in the lost blocks can be made valid again on the winning branch. The answer is proved in Lean from the [locked spending rules](../lean/consensus-rules/ConsensusRules/SpendSpec.lean) of Testnet v0, in [`Rewrite.lean`](../lean/consensus-rules/ConsensusRules/Rewrite.lean). It adds no rule, and the theorems are not locked. AI agents wrote and checked them; no person has reviewed them yet.

## The result

**Mining power alone cannot make an honest payment invalid, within the limits below.** If at most 720 blocks are lost, about a day, a payment can be put back unless somebody signed the same coin away twice: its payer, or someone earlier in its history since the split.

| Theorem | In plain words |
| --- | --- |
| `restore_all` | At most 720 blocks are lost, and no coin is spent by two different payments on the two branches. Then every payment of the lost blocks can be put back |
| `restore_short` | At most 720 blocks are lost, and some people did sign twice. Then every payment comes back whose own history since the split has no rival on the winning branch |
| `restore` | The same for a branch of any length, for payments that use no coin mined on the lost branch |
| `rival_takes_both` | Why the condition is needed: one rival payment takes the first payment away, and also the next one, whose payer signed only once |

The theorems give the blocks. They follow the winning branch one for one in the old order, each with the payments that are still missing and a coinbase that claims nothing. The one exception that the theorems name is two different transactions with the same `txid`, which is a SHA3-256 collision.

The 720 comes from coinbase maturity. A new coin can only be spent after 720 blocks, so on a shorter lost branch every payment uses coins from before the split. On a longer one, coins mined there disappear, and so do payments made with them.

## Limits

- **The last second.** No block may carry a time after second 2⁴⁰, about the year 36,800. The restored blocks need one more second for every six blocks. So "can be put back" fails on a winning branch whose clock is already next to that second, although nobody signed twice. The block rules alone allow such a branch today. Nodes hold back a block that is more than 15 minutes ahead of their own clock, so they do not follow one now.
- **Block numbers** end at 2⁶⁴ − 1. The theorems ask for room below that.
- **Headers are not covered.** The restored blocks also need proof of work and valid block times. They are no heavier than the old ones, because they hold the same payments or fewer and the smallest coinbase.
- **Valid does not mean mined.** A miner can leave a payment out for as long as it has the most work.
- **Raising a fee can break it.** A replacement is a second payment for the same coin. If the two end up on different branches, payments made onward from the lost one can die. A child payment that adds a fee avoids this.
- **Only `SingleSig` coins**, the only type in the rules today. In a swap or a shared coin, two honest people can each sign a payment for the same coin.

## What it means for the software

- **Nodes** put back the payments of at most 30 lost blocks ([mempool](./mempool.md)). That limit protects the node's memory and time. The rules would allow more.
- **Whoever was paid** can send the payment again, because a signature does not depend on the branch. They need the signed payment and the unconfirmed ones before it.

## Why payments must never expire

Every wait in the rules is a "not before". If a payment could also be too late, a rewrite could push it past its last block, and it would die with everything paid on from it. Nobody would have cheated. So an expiry date does not belong in the rules. Satoshi Nakamoto gave this reason [in 2010](https://satoshi.nakamotoinstitute.org/posts/bitcointalk/504/) for Bitcoin.

## What is new here

The idea is known. [Answers on Bitcoin Stack Exchange](https://bitcoin.stackexchange.com/questions/1991/what-is-the-block-maturation-time) say that a rewrite mostly delays payments and that the wait for mined coins prevents accidental losses. We have not found it proved against a chain's own rules before, but a search by AI agents cannot show that nobody did.
