# `lag-sim`: which block should set the difficulty?

Wave 2 [§3.3](../../rfcs/specs/wave2-tier1-consensus.md) takes the difficulty of a block from the block 30 before its parent. This tool compares that with the parent itself (lag 0, the rule before `v5.11`) and with a lag of 10. It uses the exact difficulty formula through [`hopping-sim`](../hopping-sim/README.md), only the Python standard library, no hashing and no network.

```bash
python3 tools/lag-sim/lag_sim.py            # the report, as JSON
python3 -m unittest discover -s tools/lag-sim -p 'test_*.py'
```

Every number here is `[computed]` by this model, and nobody outside has reviewed it.

## What the lag repairs

With lag 0, the timestamps in a branch set the work of its later blocks. Of two branches of equal length, the one that started earlier is usually heavier, and a miner who withholds blocks always started earlier.

| | Lag 0 | Lag 10 | Lag 30 |
| --- | --- | --- | --- |
| Withheld branch of 2 blocks is heavier, true timestamps | 74% | 0% | 0% |
| The same with 31 blocks | 82% | 73% | 0% |
| The same with false timestamps, 2 to 31 blocks | 99% to 100% | 0% up to 11 blocks | 0% |
| Hashrate from which withholding pays | 23.8% | 32.9% | 33.0% |
| Blocks won by a miner with 30%, best strategy | 36.4% | 30.0% | 30.0% |
| Payment undone: 10% of the hashrate, 6 confirmations | 0.059% | 0.011% | 0.011% |
| 30%, 10 confirmations | 6.5% | 4.8% | 3.8% |
| 30%, 30 confirmations | 0.13% | 0.13% | 0.10% |
| 40%, 60 confirmations | 2.7% | 2.7% | 2.7% |

Where the branches have the same work, a node keeps the one that it saw first. With a lag of `L`, branches of up to `L + 1` blocks do. `ForkTieStmt` in `ValidBlockSpec.lean` proves it for 31.

## What it costs

| | Lag 0 | Lag 10 | Lag 30 |
| --- | --- | --- | --- |
| Days to near-normal blocks after the hashrate falls to a tenth | 12.98 | 12.93 | 12.84 |
| The same after a fall to a hundredth | 19.9 | 19.8 | 19.6 |
| Overshoot after any jump between a hundredth and a hundredfold | none | none | none |
| Most extra coins per hash for a miner who switches on and off, as large as all others together | 0.01% | 0.2% | 0.6% |
| The same, ten times as large | 0.06% | 1.1% | 2.9% |
| Cost of a false chain that hides 20 of 30 days ([peer protocol §10.2](../../docs/p2p-wire.md#102-warnings-about-a-hidden-chain)), in real blocks | 3.0 | 13 | 33 |

A finer set of switching times gives up to 3.1% in the last case with lag 30, and 4.5% with a lag of 45. So 30 is a middle way: it covers payments with up to about 20 confirmations fully, and 30 in part, while the gain from switching stays under 5%, the margin that `hopping-sim` assumes a switching miner needs.

## Limits

- Blocks reach everybody at once, and honest miners keep the first block they see. With real delays the thresholds are lower for every lag.
- The strategies for withholding assume that the miner wins either every tie of a given length or none.
- The results for jumps in hashrate use average waiting times and not random ones.
