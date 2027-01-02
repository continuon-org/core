# RFC Proposal: Coins With a Short Signature and a Fallback

- **Target Open RFC:** `RFC-003`
- **Author(s):** Prepared for `@richardmentormatch`, who asked for it to be published and has not adopted it
- **Assisted-by:** `Claude Code (Claude Opus 5.6)`
- **Status:** Draft Proposal. Nothing in it is decided, and no person has reviewed it
- **Recognition Mode:** `Credit-Only (LEDGER.json credit_points; Base USDC paused during Testnet v0 sprint)`
- **Tracking:** [`#63`](https://github.com/continuon-org/core/issues/63) (signature sizes)

> **Nothing here is active.** Testnet v0 accepts only the two SLH-DSA schemes. This RFC changes no rule in the [wave 2 specification](../specs/wave2-tier1-consensus.md) and no locked Lean file. It can only be adopted before the Mainnet freeze. Pre-launch: no coin exists yet.

---

## 1. Summary, and the Danger First

Signatures fill about 87% of a full block today. A much shorter one exists, 530 bytes instead of 7,856, but its key may sign **only once**. A coin could carry both: a one-time key for everyday payments and an SLH-DSA key as the fallback. An ordinary payment would take a fifth of the block space.

**The danger.** If a one-time key signs two different payments, anyone who sees both can forge a third and take the coin. That typically takes about 2³⁹ hash tries, a few hours on one ordinary computer, and no mining power. Today the same mistake costs nothing. **Two wallets restored from one seed can make this mistake while each follows every rule.** They see the same coin, neither knows of the other, and the owner pays from both.

§5 has rules that stop most of these cases. **We know of none that stops them all while one seed restores everything**: a copied wallet file or a phone set back to an old backup still looks like the original. So adopting this trades some safety for room, and the maintainer has to decide if the trade is worth it. This RFC does not recommend adoption yet (§8).

It also needs two things that are not in the rules today: the draft [`0x01` shared-custody coin](./003-coin-types.md), and a signature scheme that is not a NIST standard.

## 2. Constitutional Compliance Check

- [x] Strictly 0% premine. Emission is untouched.
- [x] Hard, commodity-verifiable supply cap. Value rules are untouched.
- [x] Zero elliptic-curve / Shor-vulnerable assumptions. The scheme rests on hash functions alone, as §2.1 asks.
- [x] Zero trusted setup.
- [x] Safe for permanent L1 ossification. No upgrade path or admin key. A new scheme can never be added after launch, so this is now or never.
- [x] Permissive license compatibility. It would need an implementation of our own or one under a permitted license.

Two sections need a closer look:

- **§1.5, independent custody.** An owner needs no service and no renewal. A seed still restores every coin, through the fallback. But the short path asks the wallet to keep a record of what it signed.
- **§2.1, conservative primitives.** WOTS+C is a variant of the one-time signatures inside SLH-DSA, but the variant itself is younger and less studied.

## 3. Technical Specification

### 3.1 One more signature scheme

| Item | Value |
| --- | --- |
| `scheme_id` | `0x03`. Not to be confused with the draft swap, which has *template* tag `0x03` |
| Scheme | WOTS+C ([SPHINCS+C paper](https://eprint.iacr.org/2022/778)), 16-byte hash values, 32 chains of 16 steps, digits that add up to 240, with the tweaked hash functions of `SLH-DSA-SHAKE-128s` |
| Public key | 32 bytes: `pk_seed(16) ‖ root(16)`. Each coin has its own |
| Signature | 530 bytes: `randomizer(16) ‖ counter(2) ‖ 32 chain values(16 each)` |
| Message | `SHA3-256(SighashPreimage)`, as for every other key |
| Cost to check | about 250 Keccak permutations, 240 of them chain steps, against about 3,850 for SLH-DSA |

The randomizer comes from the signer's secret and the message. Without it, somebody who knows `pk_seed` and may choose the payment could search for two payments with one digest. These are the sizes that [BIP 363 (SHRINCS)](https://github.com/SHRINCS/shrincs-bip), a draft for Bitcoin, uses for its one-time keys. Its hash function is SHA-256, and the exact layout here would need its own specification and test vectors.

### 3.2 The coin

An ordinary `0x01` coin with two keys and two branches, both without a wait:

- keys, in the required order: `[slh_scheme ‖ slh_pk, 0x03 ‖ one_time_pk]`, where `slh_scheme` is `0x01` or `0x02`;
- branch 0: the SLH-DSA key alone. Branch 1: the one-time key alone.

No new coin type is needed, and the coin in the list stays as small as today. `0x00` must keep refusing scheme `0x03`: a coin with only a one-time key has no fallback.

### 3.3 Sizes

Computed by [`scripts/two_path_coins.py`](../../scripts/two_path_coins.py) for one input and two outputs. The last column is the time that 8.2 billion people would need to make one such payment each, if every block were full of them.

| Spend | Witness bytes | Weight | In a full block | Years for everyone |
| --- | --- | --- | --- | --- |
| Today, `0x00` with one SLH-DSA key | 7,890 | 8,970 | 233 | 133.8 |
| Two paths, short signature | 645 | 1,725 | 1,215 | 25.7 |
| Two paths, SLH-DSA signature | 7,971 | 9,051 | 231 | 135.0 |

The fallback costs 81 weight more than a payment today, 0.9%. So the gain depends on how often wallets need it:

| Payments on the fallback | Average weight | Years for everyone | Gain on today |
| --- | --- | --- | --- |
| 0% | 1,725 | 25.7 | 5.20 |
| 10% | 2,458 | 36.6 | 3.65 |
| 25% | 3,556 | 52.9 | 2.52 |
| 50% | 5,388 | 80.2 | 1.66 |
| 100% | 9,051 | 135.0 | 0.99 |

Exchanges, and anyone who runs copies of one key, stay on the fallback and gain nothing.

## 4. What the Short Path Keeps and What It Loses

- **Never used:** the coin is as safe as an SLH-DSA coin, if nobody can forge a WOTS+C signature from the public key alone. That rests on the same kind of hash assumption as SLH-DSA. *(Argued, not proved.)*
- **Used for one message:** the signature covers the whole payment, as today. A miner who rewrites the chain can only replay the owner's own payment. *(Argued.)*
- **Used for two messages:** the coin can be stolen. In 300 random pairs a forgery took between 2²⁹ and 2⁵⁵ tries, with a median of 2³⁹. *(Computed by the same script.)* The loss is limited to coins at that one address, because every address has its own keys.

## 5. Rules for Wallets

None of this is a consensus rule. Nodes cannot see any of it.

1. **Write before you sign.** The wallet stores the address and the message safely on disk before a short signature leaves it. For an address with an entry it signs that same message again or uses the fallback.
2. **A restored wallet uses only the fallback**, for old and new coins, until the owner has moved everything to a new seed. So restoring from a seed is safe, and costs a full signature for each coin. This is the most important rule. It is not enough to use the fallback for coins that are older than the restore: two restored wallets can also meet a coin that arrives later.
3. **One short signature for an address, not for a coin.** Anyone can send a second coin to a used address. That one takes the fallback. So does a second input with the same lock in one payment.
4. **Raise a fee with a child payment.** A replacement is a second message and takes the fallback.
5. **Give each device its own seed.** Keys that must sign in several places, keys for payments signed in advance, and signing devices that cannot store a record use only the fallback.

| Case | With these rules |
| --- | --- |
| Crash between writing and sending | Safe, if the write reached the disk |
| The old phone is lost and a new one is restored | Safe (rule 2) |
| The old phone is still in use beside the restored one | Safe: only the old one signs on the short path |
| Two restored phones | Safe (rule 2) |
| **The wallet's files are copied to a second device** | **Not safe.** Both copies believe they are the original |
| **A device or virtual machine is set back to an old backup** | **Not safe.** The record is gone, and nothing tells the wallet |

The last two need storage that cannot be copied or set back, such as a secure chip. BIP 363 has the same problem and [asks for such storage](https://github.com/SHRINCS/shrincs-bip/blob/main/docs/state.md).

**A tree of one-time keys** in each coin, one for each device, would lower the chance but not remove it. With 16 keys it costs 65 bytes more. If every restored wallet picks one of 15 at random, two of them pick the same one in 1 case of 15.

## 6. Adversarial Threat Model & Trade-Offs

- **Theft after a wallet mistake** is new. Today's design has no mistake of this kind.
- **Somebody may provoke it.** A dishonest computer can ask a signing device twice. The device needs its own record, or it must refuse the short path.
- **Not a standard.** SLH-DSA is a NIST standard with official test vectors. WOTS+C has a paper, a draft for Bitcoin and young implementations. We would freeze it for good.
- **Fuller blocks carry five times as many payments.** Each makes new coins for nodes to store and look up. The weight of a coin already limits how fast the list grows, but the work for each block must be measured.
- **Less scarce space means lower fees for each payment.** Fees must pay for security later. Whether more payments make up for it is unknown.
- **Once it is in the rules, it stays.** If wallets cannot be trusted with the record, nobody uses the short path and the code is dead weight.

## 7. Alternatives

| Alternative | Why not, or why not yet |
| --- | --- |
| **Do nothing** | The simplest rules and the safest wallets. About 233 payments a block for ever |
| A smaller signature without the one-time danger | The right answer if it exists. NIST's draft [SP 800-230](https://csrc.nist.gov/pubs/sp/800/230/ipd) has one of 3,856 bytes for up to 2²⁴ signatures, but it is a draft and signing is far too slow for small devices. The fallback of BIP 363 has 5,776 bytes. Both save much less |
| A coin type of its own for the two keys | It would save about 48 weight, 3%, for one more permanent type |
| Spends by commit and reveal, without signatures | Shorter still. But a miner who can rewrite the chain can steal the coin once the secret is out |
| One proof for all signatures of a block | RFC-003 rules out a proof checker in consensus |

## 8. What Must Happen Before Anyone Adopts This

1. The maintainer decides whether rule 2 of §5 and the two unsafe cases are acceptable for savings.
2. `0x01` is admitted. Without it there is no coin to carry the two keys.
3. A full specification of the scheme, test vectors, two independent implementations and a review by people who know hash-based signatures.
4. Lean statements for the scheme, for the new witness size and for the limits that assume 7,856 bytes, such as 264 inputs in a block.
5. A wallet that keeps the record through crashes, tested by killing it at each step.
6. A measurement of a full block of short payments on a cheap computer.

If any of these is missing at the freeze, it stays out for good.

## 9. Verification Artifacts

[`scripts/test_two_path_coins.py`](../../scripts/test_two_path_coins.py) runs in CI. It rebuilds published weights of wave 2 and of the draft coin types, requires the tables of §3.3 to be in this text word for word, and checks the count of digests against brute force on a small case. There is no implementation of the scheme here and no proof.
