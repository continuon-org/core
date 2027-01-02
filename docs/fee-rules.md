# Why Continuon has no special fee rule

Pre-launch: no coin exists yet.

The miner of a block may claim the whole fee of every payment in it. Rules that change this have been proposed for other coins: spread fees over later blocks, cap them, pool them or burn part of them. This page records why we recommend none of them for Continuon, so that the question does not have to be reopened before the rules freeze. It changes no rule. AI agents wrote and checked it; no person has reviewed it yet.

## The worry

New coins pay most of the mining reward for decades. Later, fees have to. If one block holds far more fees than the next one is likely to, a miner can gain by replacing it instead of building on it ([Carlsten and others, 2016](https://www.cs.princeton.edu/~arvindn/publications/mining_CCS.pdf)). Spreading the fees out looks like a cure.

## Why it does not work here

A payer can pay the miner without using the fee. Then a rule about fees has nothing to hold back.

1. **An output to the miner.** The payer adds an output to an address that a miner or pool has published. It costs 512 weight: 41 bytes, plus the surcharge of 471 for a new coin. An ordinary payment (one input, two outputs) weighs 8,970, so this is 0.057 of a payment.
2. **An output that any miner can take.** The payer adds an output to a fresh key and writes that key's 64-byte secret into the payment's own data field, which holds up to 80 bytes. Whoever builds the block takes the coin with a second payment in the same block. This needs no published address. It costs 512 for the output, 74 for the data and 8,458 for the input that takes it, together 9,044 weight, or 1.008 payments. A miner who already has a payment of their own to add the input to needs 8,516 for taking it.

Neither can be forbidden. The rules cannot tell an address of a miner from any other address. The second route would end only if payments could not carry data or could not spend coins made in the same block, and the first would remain. Our nodes' relay rules stop neither.

**When it pays.** Suppose a rule holds back a share β of the fee `f` from the miner who includes the payment, and the extra weight would have earned the miner `c`. Moving the value from the fee to an output costs the payer nothing and gives the miner more whenever

> β × f > c.

*Proof.* The payer lowers the fee by `c` plus the amount of the new output, so they pay the same in total. Before, the miner got (1 − β) × f. Now the miner gets at least f − c, and loses nothing else. That is more exactly when β × f > c. ∎

If a typical payment pays f₀ for 8,970 weight, `c` is about 0.057 f₀ on the first route and about f₀ on the second. So a rule that holds back half the fee is worth avoiding from about 0.11 and 2 typical fees upwards. The large fees that make a block worth replacing are far above that.

Here "fee rule" means a rule under which what the miner gets for a payment, now or later, depends on the payment only through its fee.

## What this does not show

- **A charge per unit of block space is a different rule.** In Ethereum's design every payment must burn a base price for its weight, set from how full earlier blocks were. Nobody avoids that by paying the miner on the side, because the charge is due whatever the fee is ([Roughgarden, 2020](https://arxiv.org/abs/2012.00854)). We advise against it for other reasons. It burns what must pay for security later, it puts a price controller into rules that can never be repaired, and it leaves large tips on top untouched, which are what makes a block worth replacing.
- **It does not show that mining on fees alone is safe.** Nobody knows that for any coin ([monetary policy](./monetary-policy.md)).
- **It does not show that miners and payers will do this**, only that they can, and when it pays.

## What we recommend

1. **Leave the coinbase rule as it is.**
2. **Keep block space scarce.** When more payments are waiting than fit, one block is worth about as much as the next, so replacing one gains little. This depends on demand, which no rule can promise.
3. **Between two blocks with equal work, a node should keep the one it stored first.** Our node does this by default ([`chain.rs`](../crates/node/src/chain.rs)); a pool can tell its own node to prefer the pool's block. A node should never choose the block that leaves more fees behind, because that rewards replacing blocks. It should not choose at random either, because that gives a late block an even chance. This is a setting of the software, not a rule of the chain, so it can still change after launch.

## What is known and what is new

That agreements outside the protocol defeat rules about fees is known: see Roughgarden above, [Chung and Shi, 2021](https://arxiv.org/abs/2111.03151), and [Lavi, Sattath and Zohar, 2017](https://arxiv.org/abs/1709.08881). Paying miners through an output that anyone can take is an old idea on the bitcoin-dev mailing list. We have not found the cost in block space worked out before, or the route through the payment's own data field. A search by AI agents cannot show that nobody did.
