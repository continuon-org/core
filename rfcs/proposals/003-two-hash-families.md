# RFC Proposal: Two Hash Families

- **Target Open RFC:** `RFC-003`, with changes to `RFC-001` in §4.5
- **Author(s):** Prepared for `@richardmentormatch`, who asked for it to be published and has not adopted it
- **Assisted-by:** `Claude Code (Claude Opus 5.6)`
- **Status:** Draft Proposal. Nothing in it is decided, and no person has reviewed it
- **Recognition Mode:** `Credit-Only (LEDGER.json credit_points; Base USDC paused during Testnet v0 sprint)`

> **Nothing here is active.** This RFC changes no rule in the [wave 2 specification](../specs/wave2-tier1-consensus.md) and no locked Lean file. §9 lists what a later pull request would have to change. It can only be adopted before the Mainnet freeze. Pre-launch: no coin exists yet.

---

## 1. Summary & Core Recommendation

**Today every coin depends on one hash function, SHA3-256.** If it breaks, nobody can repair the rules, because they freeze at launch. The second signature scheme does not help: a coin with a SHA-2 key is still locked, signed and named with SHA3-256. So that coin falls if *either* family breaks.

No break of either family is known, and none may ever come. This is insurance for a chain that cannot be changed.

| Part | What changes | Price | What it gives |
| --- | --- | --- | --- |
| **A** | Signed messages, coin locks and one of the two header roots can use SHA-256 | No more bytes in payments and headers. 32 more stored bytes for each coin with a SHA-2 lock, so a payment that makes two of them weighs 4% more. Coins as they are today cost the same | A coin depends on one family of the owner's choice |
| **B** | One new kind of coin with two locks | 32 more bytes in the payment and 64 more stored | With shared custody, theft needs a break of *both* families |

**If the maintainer wants this protection, take A, and take B together with shared custody (`0x01`).** Without A, B does not work. Without `0x01`, B gains little. Doing nothing is a fair choice too (§5).

The families are **SHA-3** (`SHA3-256`, and `SHAKE256` inside `SLH-DSA-SHAKE-128s`) and **SHA-2** (`SHA-256`, also inside `SLH-DSA-SHA2-128s`). `SHA3-256` and `SHAKE256` share one core function, so they count as one family.

**What this does not promise.** It protects ownership, if wallets follow §6, and the payments under a given newest header. It does not decide which newest header is real, because mining stays with SHA-3. It does not keep mining or the price healthy after a break (§8.3).

## 2. What Is Decided and What Is Proposed

Nothing is decided. Two points would reopen earlier decisions:

| Earlier decision | What this proposal changes |
| --- | --- |
| W2-B(2): `SHA3-256` for all Merkle trees, identifiers, signed messages, locks and `block_id` | SHA-256 joins it in the places of §4 |
| W2-C(2): `locking_digest` and the 228-byte message "are frozen now" | The message keeps its 228 bytes and layout. Two of its sub-digests get longer elements, and there are two more output tags |

## 3. Constitutional Compliance Check

- [x] Strictly 0% premine. Emission is untouched.
- [x] Hard, commodity-verifiable supply cap. Value rules are untouched.
- [x] Zero elliptic-curve / Shor-vulnerable assumptions. It uses only hash functions that are already inside consensus.
- [x] Zero trusted setup.
- [x] Safe for permanent L1 ossification. No upgrade path, switch or admin key.
- [x] Permissive license compatibility. No new dependency is expected: nodes already ship a SHA-256 for signatures.

Three sections need a closer look:

- **§1.3, no unnecessary features at genesis.** This is the best argument against the proposal. It adds rule code that must be proved and frozen.
- **§1.5, savings without renewal.** No coin needs more attention than today.
- **§1.6, spending authority.** It names two assumptions, and one is that nobody finds a SHA3-256 collision. The sentence would need to say which family each kind of coin rests on. Only the owner of the Constitution can change it.

## 4. Technical Specification

Integers are little-endian. `K(x) = SHA3-256(x)`. `S(x) = SHA-256(prefix ‖ x)`, where `prefix` is these 64 ASCII bytes:

```text
Continuon rules: second hash family, SHA-256, version 1 --------
```

`S` uses the tags of wave 2 §2.3 with the same meaning. The prefix keeps these inputs apart from all other uses of SHA-256 in the rules, which start differently: the secret of a draft `0x03` swap has 32 bytes, and inside `SLH-DSA-SHA2-128s` byte 48 of the input is zero, or the input comes from HMAC or from a digest. It fills exactly one block of SHA-256, so a node computes it once and not for each call.

### 4.1 The origin of a coin

A coin with output tag `0x02` or `0x03` (§4.3) is stored with 32 more bytes:

`origin = S(0x10 ‖ encode(BaseTx))`, where `BaseTx` is the payment or coinbase that made the coin.

The node already computes this value for the second header root (§4.5). It depends only on the payment, not on its block, so a signed payment stays valid after a rewrite of the chain.

**Why it is needed.** A coin's name is `txid`, a SHA3-256 digest. Once SHA-3 is broken, two payments can share a name. Without the origin, a SHA-2 key would sign for a name, and the signature would also fit another coin with that name. §8.1 shows the theft.

### 4.2 Signed message: the key's own family

| `scheme_id` of the key | Hash `H` for the message and all five sub-digests | Element of `0x21` for each coin spent |
| --- | --- | --- |
| `0x01`, `SLH-DSA-SHA2-128s` | `S` | `prev_txid ‖ prev_vout ‖ origin`, 68 bytes. For a `0x00` coin, which has no stored origin, 32 zero bytes stand in its place |
| `0x02`, `SLH-DSA-SHAKE-128s` | `K` | `prev_txid ‖ prev_vout`, 36 bytes, as today |

- The preimage keeps its 228 bytes and its layout (wave 2 §4.4). `spend_branch_tag` and `witness_form` keep the meaning that wave 2 and the [draft coin types](./003-coin-types.md) give them.
- Each element of `0x23` becomes `output_tag(1) ‖ lock bytes`, 33 or 65 bytes instead of 32. For a `0x03` coin the SHA-3 lock always comes first, whatever `H` is.
- `prev_txid` stays the SHA3-256 `txid`, in the payment and in the message. The origin is never sent in a payment. A wrong one only makes the signature invalid.
- `genesis_id` stays the `K`-based constant. The network settings also hold the 144 bytes of the genesis header, and nodes compare the whole header, because after a SHA-3 break another header could have the same `genesis_id`.
- A `Spend` with keys of both families needs both sets of sub-digests, once each.

### 4.3 Coin locks: three output tags

`body = 0x30 ‖ template_tag ‖ params`, as today. The lock bytes are `K(body)` for tag `0x00`, `S(body)` for `0x02` and `K(body) ‖ S(body)` for `0x03`.

| Output tag | In the payment | Stored | Weight |
| --- | --- | --- | --- |
| `0x00`, SHA-3 lock (today's) | 41 B | 89 B | 512 |
| `0x02`, SHA-2 lock | 41 B | 121 B | 697 |
| `0x03`, both locks | 73 B | 153 B | 881 |

- All three are `Spendable` outputs: they count in value sums, enter the coin list and may be coinbase outputs. Output tag `0x01` stays `BurnData`. These output tags are not the template tags `0x01` and `0x03` of the draft coin types.
- To spend, a node rebuilds `body` from the witness and compares **every** lock that the coin stores. The witness does not change. Any template may use any output tag.
- **Weight.** It is 512 × stored bytes / 89, rounded up. So a byte in the coin list costs the same as today, and nobody can grow the list faster. The stored sizes assume that the lock kind shares the byte that now marks coinbase coins.
- The minimum amount, waits, maturity and all value rules apply to each tag alike.

**Nodes must not reject a poor match,** such as a SHA-2 key behind a `0x00` lock. They cannot see it when the coin is made, and rejecting it later would trap the coin. Wallets avoid it (§6).

### 4.4 Shared custody across families

Part B adds no rule here. The draft `0x01` type already allows keys of both families in one coin. Its three-device example has the branches A1+B1, A2+B1 and A1+B2, where A is a SHA-2 key and B a SHAKE key, and says that the owner keeps the coin if one *signature* family breaks. That does not cover a break of SHA3-256 itself, because both signatures cover one `SHA3-256` message and one `SHA3-256` lock guards all keys. With §4.2 and a `0x03` output it does.

A branch **covers both families** if its threshold is larger than its number of SHA-2 keys and larger than its number of SHAKE keys. Then every group that can open it has a key of each.

### 4.5 Header: two roots over the whole block

The header stays at 144 bytes with the same fields. The two roots are built differently:

- `tx_merkle_root = K(0x03 ‖ tx_count_u64le ‖ T_K ‖ W_K)`
- `witness_commitment_root = S(0x04 ‖ tx_count_u64le ‖ T_S ‖ W_S ‖ parent_header)`

`T_H` is `domain_merkle_root` over the block's `H(0x10 ‖ encode(BaseTx))`, and `W_H` the same over its `H(0x11 ‖ encode(TxWitness))`, with `H` also used inside the tree. `parent_header` is the full 144-byte header of the previous block. At height 0 it is 144 zero bytes, which is no valid header, because `version` must be 1.

- **Each root covers every payment and every signature.** Today `tx_merkle_root` covers the payments only. If only the second root covered signatures, a break of SHA-2 alone could attach false signatures to an honest block.
- **The parent is named twice:** by `prev_hash` through SHA-3, and inside the second root through SHA-2.
- `txid`, `wtxid`, `block_id` and `pow_hash` stay as they are. `wtxid` remains a name for relay and is no longer hashed into a root.
- A Merkle proof for a payment grows by one 32-byte value and rests on SHA-3 alone. One that rests on both families needs a second path, `W_S` and the parent header.

### 4.6 Node behaviour

Not a consensus rule, like wave 2 §3.4.

- **Two headers can share a `block_id` after a SHA-3 break.** So a node names headers by `block_id` and a SHA-2 digest together. Otherwise a bad twin would make it refuse the good header and all that follows.
- If a body matches `tx_merkle_root` but not the second root, the node may hold the wrong twin of the parent. It asks for the parent again and does not disconnect the peer for this.
- The peer protocol asks for blocks by `block_id`. It needs the second digest too, or a way to answer with both twins. **This is not worked out here.**
- The mempool drops a payment whose `txid` it knows. It should compare the whole payment.
- A node that drops old signatures keeps `W_K` and `W_S` of each block, 64 bytes, and sends both with a block whose signatures are gone. Whoever receives it can then still check the payments against both roots.

## 5. Why These Shapes

| Alternative | Why not |
| --- | --- |
| **Do nothing** | The simplest rules. Everything then rests on SHA3-256 for as long as the chain lives |
| One 32-byte lock that mixes both hashes | No known way keeps full protection against collisions. Black-box constructions need about the length of both digests ([Boneh and Boyen 2006](https://doi.org/10.1007/11818175_34), [Pietrzak 2008](https://ir.cwi.nl/pub/13776/13776A.pdf)) |
| A SHA-2 lock without its own output tag, where the witness says which hash to use | Unsafe. A thief who can invert SHA-3 would present a SHAKE key whose SHA-3 digest equals somebody's SHA-2 lock. The coin itself must say which hash counts |
| A SHA-2 `txid` beside the SHA-3 one in each payment | The same protection as the origin, for 32 bytes in every input instead of 32 in the coin list. Payments stay longer than coins do |
| The block height in the message instead of the origin | A signed payment would die in a rewrite of the chain that moves the coin to another block |
| An origin that also covers the origins of the coins spent | It would also end the repeat of §8.2. But then every coin must store one, also those of people who use no SHA-2 key |
| Two locks on every coin | Every coin pays for it, and a single-key coin gains nothing over part A |
| BLAKE3 as the second family | No signature scheme in consensus uses it. A coin with a SHA-2 key would then depend on two functions again, as today |

## 6. Rules for Wallets and Signing Devices

None of this is a consensus rule.

1. **Keep the seeds apart. Without this rule the rest is worth little.** Today every key of a wallet, SHA-2 keys included, comes from one seed through `SHAKE256` ([wallet format](../../docs/wallet-format.md) §2). Part of the result is public once a coin is spent. Whoever can invert `SHAKE256` could work back to the seed. So SHA-2 keys must come from **a second, independent secret** through a SHA-2 function. A backup for both holds 64 bytes instead of 32. Policy codes of the draft `0x01` type also use `SHAKE256` alone: devices must compare one code in each family.
2. **Match the lock to the key.** A SHA-2 key gets a `0x02` lock, a SHAKE key a `0x00` lock. Today's default, a SHAKE key, stays as it is.
3. **Two-lock coins need branches that cover both families** (§4.4). If one branch does not, a device names it and says that the coin falls with that family once the branch's wait is over. A recovery branch with a single key is such a branch.
4. **Tell coins apart by origin, not only by name.** When a wallet looks up whether another payment spent its coin, it compares the origin too. Otherwise it can call a payment dead that is only waiting, and pay twice (§8.1).
5. **Use an address once, for change too, and do not count a coin that repeats.** If a coin arrives with the same name and origin as an earlier one, an old signature can move it (§8.2). It is not a payment.
6. **Address text.** Each tag needs its own version byte. A two-lock address holds 65 bytes, about 115 characters in today's format. That is longer than the 90 that [BIP 173](https://github.com/bitcoin/bips/blob/master/bip-0173.mediawiki) allows, so its error detection must be checked anew or the format changed.

## 7. What It Costs

Computed by [`scripts/two_hash_families.py`](../../scripts/two_hash_families.py), for payments with one input and two outputs:

| Payment | Size | Weight | In a full block |
| --- | --- | --- | --- |
| One key, `0x00` coins (today) | 8,028 B | 8,970 | 233 |
| One SHA-2 key, `0x02` coins | 8,028 B | 9,340 | 224 |
| Three devices, `0x00` coins | 16,037 B | 16,979 | 123 |
| Three devices, `0x03` coins | 16,101 B | 17,717 | 118 |

The header stays at 144 bytes. A node without old signatures keeps 64 bytes a block, 17 MB a year. A light client that checks both links between headers loads 72 bytes more for each header, 19 MB a year. Signing devices need the origin of each coin they spend with a SHA-2 key.

The larger cost is in rule code: a second hash in the block rules, three lock kinds instead of one, a new field in the coin list, new vectors, and new proofs for all of it before the freeze.

## 8. Adversarial Threat Model & Trade-Offs

"Broken" means the worst case: an attacker can find collisions, work back from a digest to an input, and forge signatures of that family.

| Target | SHA-3 breaks | SHA-2 breaks |
| --- | --- | --- |
| **Today:** coin with a SHAKE key | Lost | Safe |
| **Today:** coin with a SHA-2 key | Lost | Lost |
| **Today:** shared coin with keys of both families | Lost | Safe if every branch needs a SHAKE key |
| **Today:** old payments under the real headers | Can be replaced | Safe |
| **Proposed:** coin with a SHAKE key, `0x00` | Lost | Safe |
| **Proposed:** coin with a SHA-2 key, `0x02` | **Safe\*** | Lost |
| **Proposed:** shared coin, `0x03`, branches cover both | **Safe\*** | Safe |
| **Proposed:** old payments under the real headers | **Safe** | Safe |

**\* Only if wallets follow rules 1, 4 and 5 of §6.** The chain cannot enforce them.

"Safe" means safe from theft or forgery by that break alone. If the attacker also holds a key of the healthy family, a shared coin can fall. "Safe" is an argument here, not a proof (§10).

### 8.1 Two thefts that an earlier draft allowed

An adversarial review by a Gemini model found both. In each the attacker, Mallory, can break SHA-3, has no mining power, and Alice's wallet follows the earlier rules.

**A dead payment's child comes back.** Alice signs a payment P1 with change, and a second payment that spends the change and pays Mallory. Mallory keeps P1 from confirming (§8.2). Alice pays from another coin and later spends the first coin in a payment P2, to an address that Mallory gave her. Her change address was never on the chain, so her wallet uses it again. Mallory chose the bytes of his address so that P2 gets the `txid` of P1. Now the old child payment fits P2's change, and Mallory is paid twice. **With the origin in the signed message, the child stays dead**, because P1 and P2 have different origins.

**A false "not paid".** Mallory pays Alice with a payment whose `txid` equals that of a coin spent long ago. Alice signs a payment from it, and Mallory holds that up. Her wallet searches the chain for a payment that spent a coin of this name, finds the old one, and tells her to pay again. She does, from another coin, and then both payments confirm. The origin in the message does not help here, because both of her signatures are honest. **Rule 4 of §6 stops it.**

[`scripts/test_two_hash_families.py`](../../scripts/test_two_hash_families.py) replays both on a toy chain with a broken SHA-3, with and without the repair.

### 8.2 Other attacks tried

| Attack | Result |
| --- | --- |
| Show other conditions with the same lock | Needs one input that matches every stored lock. For `0x03` that is a break of both |
| Confuse the lock lists of two coins | The tag in each `0x23` element prevents it. Without the tag, three coins with locks of 64, 32 and 32 bytes could read as 32, 64 and 32 |
| Swap signatures under a header so that honest blocks look false, or give a new node another parent header | Needs both families |
| **Repeat a payment exactly.** Mallory pays Alice, she spends the coin, and Mallory repeats the same payment from new coins with the old names. Name and origin are then the same, and Alice's old signature moves the second coin to the same payee | **Works, and also today.** It moves only money that somebody paid in again. Rule 5 of §6: the second coin must not count as a payment |
| **Block a payment.** Someone first confirms a different payment with the same `txid`. The honest one is invalid while that coin exists | **Works, and also today.** An owner can sign a new payment **that spends the same coin**. A payment signed in advance can be stuck, and a swap whose claim is held up past its refund height can be lost |
| Work back from public keys to the wallet's seed | **Works after a SHA-3 break with today's wallet format.** Rule 1 of §6 stops it |

### 8.3 What stays exposed

- **Mining.** `pow_hash` ends in `SHA3-256`. A break might let some miners find blocks more cheaply. We have not worked out how much the `BLAKE3` inside it helps.
- **Single-key coins** fall with the family of their key. Nearly everyone would use those.
- **Draft swaps (`0x03` template)** use a SHA-256 secret and need it to be sound.
- **Two families are not twice as strong.** With both locks, a thief faces about the strength of the stronger hash, not the sum of the two ([Dinur 2016](https://eprint.iacr.org/2016/131)).
- **There is no third family.** After one break, every coin rests on what is left.

## 9. Changes Needed Later

| Where | Change |
| --- | --- |
| Constitution §1.6 | The named assumption (§3) |
| Wave 2 §1, §2.1, §2.3, §2.4 | The two decisions of §2, both roots, `S` with its prefix and tags |
| Wave 2 §3.4, §4.1, §4.4, §4.5, §8 | Node behaviour, output tags, origin, message hash, weights, all vectors |
| `ARCHITECTURE.md` §4.1, §8(b) | SHA-256 with test vectors and a second implementation |
| `CodecSpec.lean`, `SpendSpec.lean`, `ValidBlockSpec.lean`, `WeightSpec.lean` | Output kinds, message inputs, the origin in each coin, lock checks by tag, the parent header in the root check, the new weights |
| `crates/core-types`, `crates/node`, `crates/mining-pool`, `crates/node-rpc`, wallet | Codec, coin entries, roots, templates, coinbase proofs, addresses |
| `docs/p2p-wire.md`, `docs/mempool.md`, `docs/node-storage.md`, `docs/wallet-format.md`, `docs/threat-model.md` | Names with two digests, the second secret, the coin entry |
| `verification/rules-aeneas` | Proofs for the changed Rust code |
| [Draft coin types](./003-coin-types.md) §5, §6.1 | Its three-device example needs a `0x03` output, and policy codes in both families |

The genesis block changes, and with it every `block_id` and signed message. So this needs a new testnet round.

## 10. Verification Artifacts

**Nothing here is proved.** The script first rebuilds published vectors of wave 2 and then prints these. No second program has confirmed the new ones.

| Vector | Value |
| --- | --- |
| `G-0` `tx_merkle_root` | `9c7bcc6f48a181be265643ad6bfd211eb8dae47727d6d51def54f096521cafb1` |
| `G-0` `witness_commitment_root` | `ff5d03239ceb131883ff53c502036869e6b1de6c9d89185e302986636ae0d8a3` |
| `G-0` `block_id` | `8626c45e64ffc8a8a504561ae3c8dca1b2afb12006b912cfc5b5bf802db2fc9a` |
| `O-1` origin of a coinbase at height 1 without outputs or tag | `a01fc77bbbdd464cee9dadf8b51b683824a3de0f4cab402886a6834046bbc808` |
| `L-1` `0x02` lock of the key `01 ‖ [0xe1; 32]` | `ceca1c99ff45a4c79a2d5646eeb0ee1e66e242d0bbb2882805a885b3a08a4fb4` |
| `L-2` SHA-2 half of the `0x03` lock of the three devices | `0ccd57dd156e9994f4ad8d867026290c62436dee544be06b05ed9c13560649d9` |
| `S-2` message, SHA-2 key | `71993fee255f4343658e4410ffe3541f27320c36e8c85d75a93915f85261e598` |
| `S-2` message, SHAKE key | `d909855c29da9250ea2746df19b8c3a204b812a9349ef0a724ebfb18a71e0486` |

`S-2` has two inputs: `[0x11; 32]`, index 0, age 0, 5,000 atoms, the lock of `L-1` and origin `[0x33; 32]`; and `[0x22; 32]`, index 3, age 720, 7,000 atoms, the two locks of the three devices and origin `[0x44; 32]`. The outputs are a `0x03` coin of 9,000 atoms with the same two locks and a `BurnData` of 1,000 atoms with the payload `pqr`. It signs input 1, with `min_spend_height` 0 and branch 0. The three-device conditions are those of `C-1` in the draft coin types without its last branch.

## 11. Before Anyone Relies on This

1. Someone who did not write it attacks §4 and §8 again. The last attack found two thefts.
2. The message, the locks, the origin and the roots are specified in Lean at byte level, and "theft needs a break of both" is proved against them.
3. The peer protocol of §4.6 is worked out for two headers with one `block_id`.
4. An independent program confirms the vectors.
5. The wallet format gets its second secret, and the address format for 65 bytes is settled.
