# RFC Proposal: Coin Types for Shared Custody (`0x01`) and Swaps (`0x03`)

- **Target Open RFC:** `RFC-003`
- **Author(s):** `@richardmentormatch`
- **Assisted-by:** `Claude Code (Claude Opus 5.6)`
- **Status:** Draft Proposal. The two types and the points marked **decided** in §2 are the maintainer's decisions. The rest is a proposal.
- **Recognition Mode:** `Credit-Only (LEDGER.json credit_points; Base USDC paused during Testnet v0 sprint)`
- **Tracking:** [`#105`](https://github.com/continuon-org/core/issues/105) (coin types), [`#155`](https://github.com/continuon-org/core/issues/155) (conditional payments)

> **Nothing here is active.** Testnet v0 accepts only `0x00 SingleSig`. This RFC changes no rule in the [wave 2 specification](../specs/wave2-tier1-consensus.md) and no locked Lean file. §9 lists the changes that a later pull request must make. Each type needs its own admission under [`ARCHITECTURE.md`](../../ARCHITECTURE.md) §8(a), or it is left out before the Mainnet freeze.

---

## 1. Summary & Core Recommendation

Today one key controls a coin. Losing or leaking that key loses the coin, and two people cannot safely trade it against a coin on another chain. After launch the rules cannot change, so both gaps must be closed or accepted before then.

This RFC specifies two coin types:

- **`0x01` shared custody.** Up to 8 keys and up to 40 branches. Each branch reads "any `k` of these keys, after this wait".
- **`0x03` swap.** The claim key spends it with a secret, the refund key spends it from a fixed height, or both keys spend it together at any time.

Every condition is written out in the data that the address commits to. There is no script, no hidden branch and no condition on where the money goes.

A third type, the `0x04` payout list, is specified in §7 **only for a testnet trial**. It is dropped unless it passes four checks.

One signature for several coins of the same key (`#63`) is not part of this RFC. It is decided after Testnet v0 has run.

## 2. What Is Decided and What Is Proposed

| Point | Status |
| --- | --- |
| Two flat types, `0x01` and `0x03`. No type or rule for routed payments | [Decided](https://github.com/continuon-org/core/issues/105#issuecomment-7997488971), 2026-12-23 |
| `0x03` stays for the testnet, where three uses are tried: swaps, payments for data (`#155`) and routed payments together with `0x01`. Before the rule freeze the maintainer decides whether it becomes permanent | Decided, 2026-12-26 |
| Keys written out as `scheme_id ‖ pk` | Decided, 2026-12-24 |
| The swap's hash lock is SHA-256 of a secret of exactly 32 bytes, with no other choice. Tag `0x31` is never assigned | Proposed, from the [inputs for this RFC](https://github.com/continuon-org/core/issues/105#issuecomment-7994315359). The decision on `#105` names a hash lock, but not the hash or the length |
| Branches as "any `k` of these keys, after this wait", at most 40 of them, over at most 8 keys. Signing devices, not nodes, refuse useless branches | Decided, 2026-12-24. The limit was 16 until 2026-12-27 |
| Signing devices show a two-group rule as one sentence and refuse a policy that is too long to read (§6.1) | Decided, 2026-12-27. The limit of 16 sentences is proposed |
| A joint path in the swap, with the claim key different from the refund key | Decided, 2026-12-24. It may be dropped if it delays this RFC. It does not |
| Payout list `0x04`: specify now, try on the testnet, decide later | Decided, 2026-12-24 |
| Wallets refuse swaps with a short refund time | [Decided](https://github.com/continuon-org/core/issues/105#issuecomment-7999432108), 2026-12-23. The shortest time, which that decision asked this RFC to settle, moved to [#715](https://github.com/continuon-org/core/issues/715). Whether the fast swap of §6.2 gets an exception is open |
| A 32-byte salt in every `0x01` address (§4.4) | Decided, 2026-12-25, after a [second opinion](https://github.com/continuon-org/core/issues/629). The derivation is proposed |
| Byte layouts, branch order, error cases | Proposed |

## 3. Constitutional Compliance Check

- [x] Strictly 0% premine. Emission is untouched.
- [x] Hard, commodity-verifiable supply cap. Value rules (wave 2 §4.3) apply to every type unchanged.
- [x] Zero elliptic-curve / Shor-vulnerable assumptions. The rules use only SHA3-256, SHA-256 and SLH-DSA. Wallets also use SHAKE256, to derive salts and policy codes (§4.4, §6.1).
- [x] Zero trusted setup.
- [x] Safe for permanent L1 ossification. There is no upgrade path and no admin key. §8.2 states what a later SHA-256 break would cost.
- [x] Permissive license compatibility. No new dependency.

Three sections need a closer look:

- **§1.3, no general-purpose contracts.** Each type has a fixed list of conditions. None can read other coins, loop or, apart from the `0x04` trial, restrict where money goes.
- **§1.5, savings without renewal.** Single-key coins and `0x01` coins without a wait never need attention. A branch with a wait is a condition the owner chose. If a later branch is weaker than the first one, the owner must move the coin before the wait ends to keep the stronger protection. Wallets must say so.
- **§1.6, spending authority.** Every way to spend is in the original conditions, and the address commits to all of them.

## 4. Technical Specification

### 4.1 Rules common to both types

Integers are little-endian. `key = scheme_id(1) ‖ pk(32)` is 33 bytes, and `scheme_id` must be `0x01` or `0x02` (wave 2 §2.4). Two keys are equal if all 33 bytes are equal. Comparison is bytewise from the first byte.

1. **Address.** `locking_digest = SHA3-256(0x30 ‖ template_tag ‖ params)`. The output on chain stays the ordinary 41-byte `Spendable`.
2. **Witness.** The spender shows `params` in full, says which path is used, and gives the signatures that path needs. A node recomputes `locking_digest` and compares it with the coin.
3. **Signed message.** Each signature covers the 228-byte `SighashPreimage` of wave 2 §4.4, with:
   - `scheme_id`: the scheme of **that signer's own key**;
   - `spend_branch_tag`: the number of the path used;
   - `witness_form = 0x00`.
4. **One encoding.** Trailing bytes, unknown path numbers, wrong order and wrong counts are rejected.
5. **Other rules stay.** Coinbase maturity, `min_spend_height`, `min_input_age_blocks`, value conservation and weight apply as for `0x00`. They are checked in addition to the waits and heights below.

`locking_digests_digest` in the message already commits to the full conditions of every coin spent. So a signature made for one path, coin or type is not valid for another.

**A coin with invalid conditions is locked forever.** The address is only a hash, so nodes cannot see bad conditions when the coin is created. They reject every attempt to spend it. That is why nodes refuse only what is unclear or unsafe to check, and why a signing device must validate `params` before it shows an address.

### 4.2 `0x01` shared custody

`params`:

| Field | Bytes | Rule |
| --- | --- | --- |
| `salt` | 32 | Any value (§4.4) |
| `key_count` = `n` | 1 | `1..=8` |
| `keys` | `33 × n` | Strictly increasing, so no key repeats |
| `branch_count` = `m` | 1 | `1..=40` |
| `branches` | `6 × m` | Each is `key_mask(1) ‖ threshold(1) ‖ wait_blocks(4)` |

For each branch:

- Bit `i` of `key_mask` stands for `keys[i]`. The mask is not zero and has no bit at or above `n`.
- `1 ≤ threshold ≤ popcount(key_mask)`.
- The pairs `(key_mask, threshold)` are strictly increasing over the list. The wait is not part of the order. Two branches with the same keys and threshold but different waits are therefore invalid. Nothing is lost, because the longer wait would add nothing.

Witness:

`0x01 ‖ params ‖ branch_index(1) ‖ signer_mask(1) ‖ signatures(7,856 each)`

A spend at height `h` of a coin created at height `h_create` is authorized if all of these hold:

1. `SHA3-256(0x30 ‖ 0x01 ‖ params) == prevout.locking_digest`.
2. `branch_index < m`.
3. Every bit of `signer_mask` is also set in the branch's `key_mask`, and `popcount(signer_mask) == threshold`.
4. There are exactly `threshold` signatures, in increasing order of key position. There is no separate count byte.
5. `h ≥ h_create + wait_blocks`, as a checked addition. A wait of 0 means at once.
6. Each signature is valid for its key, over the message with `spend_branch_tag = branch_index`.

Checks 2, 3 and 4 and the rules for `params` need only the witness, so they belong to decoding. Checks 1, 5 and 6 need the coin.

The message does not name the other signers. A signer approves the payment and the branch, not the group. If three people sign a "2 of 3" payment, any two of the signatures are enough. Whoever relays a transaction can thus replace the witness by another valid one, but `txid` does not cover the witness and does not change.

**What 40 branches can express.** "Any 4 of 8 now, or any 3 of 8 after a year" takes 2 branches. A *two-group rule*, "any `a` of these keys and any `b` of those", has two groups without a common key, and each threshold is between 1 and the size of its group. It takes one branch for every choice of `a` keys from the first group and `b` from the second, and no shorter list says the same. "Any 3 of 5 owners and any 2 of 3 checkers" takes 30. With at most 8 keys there are 110 such rules, counted by group sizes and thresholds. 20 of them need more than 16 branches, and none needs more than 40. Only "any 3 of 6 and any 1 of 2" needs all 40, so it leaves no room for a recovery branch. Every other one leaves at least 4.

### 4.3 `0x03` swap

`params` is 106 bytes. With the two tag bytes, the hash input is 108 bytes and fits one Keccak block.

| Field | Bytes | Rule |
| --- | --- | --- |
| `hash_lock` | 32 | SHA-256 of the secret |
| `claim_key` | 33 | |
| `refund_key` | 33 | Different from `claim_key` |
| `refund_height` | 8 | A block height |

The keys are **not** sorted. Position gives each key its role.

| Path | `spend_branch_tag` | Witness after `0x03 ‖ params` | Condition |
| --- | --- | --- | --- |
| Claim | `0x00` | `0x00 ‖ secret(32) ‖ signature` | `SHA-256(secret) == hash_lock`, and `claim_key` signs |
| Refund | `0x01` | `0x01 ‖ signature` | `h ≥ refund_height`, and `refund_key` signs |
| Joint | `0x02` | `0x02 ‖ claim signature ‖ refund signature` | Both keys sign |

- The secret is exactly 32 bytes. The field has a fixed width, so no other length decodes.
- The claim path never expires. From `refund_height` on, claim and refund are both possible and the first one mined wins.
- `refund_height` is a height, not a wait. A wait would start when the funding confirms, so a late confirmation could push the refund past the other chain's deadline.
- The two keys must differ. Otherwise the holder of that one key could use the joint path without the secret and without waiting.
- The joint path can end a failed swap before `refund_height`. It is safe only in the order that §6.2 rule 3 gives. If the refund side made the secret, the claim side must first have its own coin on the other chain back.

### 4.4 The salt in `0x01`

Bitcoin signers can derive each other's future public keys from one shared code. SLH-DSA has no such derivation. Without a salt, every new address needs a new key from every device, and each device must check keys that it cannot derive. A dishonest computer could swap one at that point.

With a salt, the devices compare the policy once. Each later address uses the same policy with a new salt. A device derives that salt itself and computes the address, which takes two hashes and no new key.

- **Cost:** 32 bytes for each coin spent, about 0.2 % of a two-signature payment.
- **Benefit:** outsiders cannot link unspent coins of one policy. Spending shows the keys, so spent coins of one policy are linked.
- **Risk, loss:** a lost salt or policy is a lost coin. Wallets must derive salts from a backed-up secret, and every seed backup needs a copy of the policy and of that secret.
- **Risk, ransom:** a computer could choose a random salt, show the devices a correct address for it, and then withhold the salt. Nobody could spend the coin. Without a salt this attack does not exist. So a device must derive the salt itself and refuse any other.
- **Side effect:** a policy with one key and one branch is a single-key coin with a salt. `0x00` does not change.

**Leaving the field out would not remove salts.** Nodes accept a key that no branch names, and such a filler key already works as a salt. It costs 33 bytes and one of the 8 key places. The field does the same job in a form that a device can explain. It is always present, because an optional one would be a second form to specify and prove.

**One public derivation.** Recovery must not depend on one particular wallet, so all wallets use this one. It is built like the key derivation in [`docs/wallet-format.md`](../../docs/wallet-format.md) §2, with a label and a secret of its own:

```text
salt = SHAKE256("CTN-WALLET-SALT-V1" ‖ salt_secret ‖ network ‖ branch ‖ index), 32 bytes
```

- `salt_secret` is 32 random bytes that belong to the policy. Every device of the policy stores it. Whoever learns it can link the addresses if they also know the policy, but cannot spend.
- `network` (1 byte), `branch` (1 byte, `0x00` receive or `0x01` change) and `index` (4 bytes, little-endian) have the values of `docs/wallet-format.md`. A device refuses any other value.
- Recovery searches both branches from index 0 to 9,999, and does not stop early at unused addresses as the search for single keys does. An address takes two hashes and no new key, so all 20,000 take well under a second on a computer. A wallet for `0x01`, which does not exist yet, must test two cases: a single used address at index 20, and one at index 9,999.
- A device refuses an index above 9,999. So the search finds every coin at an address that a device accepted, even if a dishonest computer skipped ahead. A policy that has used them all gets a new salt secret, and the devices compare the policy again.

Nodes accept any salt, including zero, and do not check how it was made. The swap needs none: its secret and keys should be new for each swap.

### 4.5 Sizes and limits

Computed by [`scripts/coin_types.py`](../../scripts/coin_types.py) for one input and one `Spendable` output:

| Spend | Witness bytes | Weight |
| --- | --- | --- |
| `0x00` single key, for comparison | 7,890 | 8,458 |
| `0x01`, one key | 7,932 | 8,500 |
| `0x01`, 2 of 3 | 15,854 | 16,422 |
| `0x01`, three devices: 4 keys, 3 branches, 2 signatures | 15,899 | 16,467 |
| `0x01`, 3 of 5 | 23,776 | 24,344 |
| `0x03`, claim | 7,996 | 8,564 |
| `0x03`, refund | 7,964 | 8,532 |
| `0x03`, joint | 15,820 | 16,388 |

- A custody witness is `37 + 33n + 6m + 7,856 × threshold` bytes.
- The largest `0x01` hash input is 540 bytes, or 4 Keccak permutations. One signature check takes about 3,850.
- **`extra_sig_weight` must be charged once per signature**, not once per input.
- With `extra_sig_weight = 0`, a block can hold at most 265 signature checks, one more than today's 264. The extra one comes from inputs with several signatures, which share the 40-byte input. The `#65` benchmark should use 265.

### 4.6 Test vectors

The digests are computed. The keys are filler bytes, not real public keys.

**C-1**, custody. `salt = [0x5a; 32]`. Keys in order: `01 ‖ [0xa1; 32]`, `01 ‖ [0xa2; 32]`, `02 ‖ [0xb1; 32]`, `02 ‖ [0xb2; 32]`. Branches:

| Index | Bytes | Meaning |
| --- | --- | --- |
| 0 | `05 02 00000000` | keys 0 and 2, at once |
| 1 | `06 02 00000000` | keys 1 and 2, at once |
| 2 | `09 02 00000000` | keys 0 and 3, at once |
| 3 | `0a 01 44030400` | key 1 or key 3 alone, after 262,980 blocks (about a year) |

`locking_digest = b179a1a17323569f637a46c626b9dd2284dcee416df045d279b8fc1e4f6830a1`

**C-2**, custody with the longest list. The same salt. Keys in order: `01 ‖ [b; 32]` for `b` from `0xa1` to `0xa6`, `02 ‖ [0xb1; 32]`, `02 ‖ [0xb2; 32]`. The 40 branches of "any 3 of the first 6 and any 1 of the last 2", all with threshold 4 and no wait, in increasing order of their mask. The first is `47 04 00000000`, the last `b8 04 00000000`.

`locking_digest = 05a71c23d05ec627acb1ef8b6b50542faa95c11cb5c0dcaed342be38ffba6c46`

**X-1**, swap. `secret = [0x07; 32]`, `claim_key = 01 ‖ [0xc1; 32]`, `refund_key = 02 ‖ [0xd1; 32]`, `refund_height = 100,000`.

- `hash_lock = 4bb06f8e4e3a7715d201d573d0aa423762e55dabd61a2c02278fa56cc6d294e0`
- `locking_digest = 3e9609297545a1710f41c7e7a0103d613705bfeaed85ca2d8fadb66afb069d62`

**W-1**, wallet derivations (§4.4 and §6.1), not consensus. `salt_secret = [0x42; 32]`, testnet (`0x01`), receive (`0x00`), index 7, and the keys and branches of C-1.

- `salt = 67719bb8eb1678a17bde7895a4d2e1570f0eb5c606e66d0b4b82c064f91f5fc9`
- `policy_code = c273dd7e52f6b7c4ef84e0d6c16a7faf3c845f71ce952e7d1191180274795a95`

**Required cases that must be rejected**, unless marked valid:

- *Custody keys:* 0 or 9 keys; keys out of order; a repeated key; an unknown `scheme_id`; a key that no branch names (valid).
- *Custody branches:* 0 or 41 branches; an empty mask; a bit past the last key; threshold 0; a threshold above the number of keys in the mask; branches out of order; the same mask and threshold twice.
- *Custody witness:* a branch number that does not exist; a signer outside the branch; one signer too few or too many; one signature too few or too many; signatures in the wrong order; a spend on the last branch (valid).
- *Waits:* one block early (reject) and exactly on time (valid); a wait of 65,536 blocks, which catches a 16-bit field; a branch with more keys and a shorter wait (valid).
- *Messages:* a signature moved to another branch, input, coin or type; a message carrying another signer's `scheme_id`.
- *Swap:* equal keys; an unknown `scheme_id` in either key; secrets of 31 and 33 bytes; a wrong secret; a refund one block early (reject) and on time (valid); a claim before, at and after the refund height (valid); an unknown path number; a joint spend with one signature, or with the two in the wrong order.
- *Both types:* trailing bytes; `params` that do not match the coin; a payment without a fee whose child pays the fee (valid).

## 5. Why These Shapes

| Alternative | Why not |
| --- | --- |
| One unified type with branches that carry a wait, a height or a hash lock | It allows 83 of 111 two-key shapes that nobody asked for, each of them permanent. In a draft Lean model it also took 21 % more lines ([#105](https://github.com/continuon-org/core/issues/105#issuecomment-7997488971)) |
| Flat "k of n" only | It cannot say "device 1 with device 2 or 3". On three devices it needs 4 signatures to survive a loss, a theft or a broken signature family. The branch list needs 2 |
| Listing every exact group of signers | "4 of 8 now, or 3 of 8 after a year" takes 126 branches instead of 2 |
| A Merkle tree of branches | It hides unused branches from the other party, who must see them all. It saves 16 bytes on the three-device policy |
| A separate `0x02` delay type | The wait in each `0x01` branch does this. `0x02` is not used and stays invalid |
| A choice of hash, or SHA3-256 for the swap | Bitcoin can check SHA-256 but not SHA3-256 |
| A single "cancel" key in the swap | Its holder could cancel a payment that is still valid |
| Nodes that refuse useless branches | Every extra reason to reject is another way to lock money forever |

**Three devices, two signature families.** Device 1 holds a SHA-2 key A1, device 2 a SHAKE key B1, and device 3 holds A2 and B2. The branches are A1+B1, A2+B1 and A1+B2. The owner keeps the coin after any one of these: one device lost, one device stolen, or one signature family broken. "Broken" means that others can forge its signatures. Every branch needs a key from each family, so forging one family is not enough. If a family could no longer be used at all, this policy would lock the coin. The tests (§10) check each of these cases. They treat devices and families as whole units. A2+B2 is left out because device 3 could then spend alone. C-1 above adds a recovery branch to this policy, which device 3 could use alone after a year.

**Routed payments.** They work in two steps with these types: a `0x01` coin holds the payment first, and a pre-signed move takes it into a `0x03` coin. Locks get longer at each hop ([#105](https://github.com/continuon-org/core/issues/105#issuecomment-7997488971)). There are two things these types can never do: channels in which the newest state simply replaces older ones, and locks based on elliptic-curve points.

## 6. Rules for Wallets and Signing Devices

**None of this is a consensus rule.** Nodes do not check it.

### 6.1 Shared custody

1. **Validate before receiving.** Check every rule of §4.2 before showing an address. Warn about a key that no branch names: it is valid, but it can never sign. Warn too about a wait of more than ten years (2,629,800 blocks). A mistake there can lock a coin forever, and nodes accept it.
2. **Refuse useless branches.** A branch is useless if every group of keys that can use it can also use some other branch with an equal or shorter wait. With 8 keys there are 255 groups, so a device can check them all. Comparing branches in pairs is not enough: "2 of A, B, C" is useless next to the branches A+B, A+C and B+C, though no single one of them covers it.
3. **Show every branch in words**, with its keys, families and wait, and name the weakest one. A device marks its own keys and warns if fewer devices than signatures can use a branch, because one of them holds several of its keys. Up to 40 branches cannot be read one by one, so a device follows these rules:
   - It shows all the branches of a two-group rule (§4.2) with one wait as **one sentence**, such as "any 3 of these 5 keys and any 2 of those 3, at once". Any other branch is a sentence of its own.
   - Before it shows anything, it rebuilds the branches from its sentences, puts them in order without dropping repeats, and compares them **byte for byte** with those of the policy. So every branch comes from exactly one sentence, and a wallet must not write sentences that overlap. It refuses the policy if one byte differs, and any sentence that is not a single branch or a two-group rule as §4.2 defines them. So it does not matter who found the sentences, and one changed branch cannot hide behind a sentence that is almost right.
   - It refuses a policy with more than 16 sentences, even if the policy is valid for nodes.
   - **A wallet writes the branches from the sentences, not the other way round,** and passes the sentences on with the policy. One rule can have several branch lists, and the shortest is not always the easiest to read. "Any two of: the chair, one of two auditors, two of five directors" fits in 22 branches that need 21 sentences, but also in 32 branches that need two. If a device relied only on its own search, a replacement device could refuse a policy that already holds coins.
   - **A device also searches for sentences itself** and shows the shorter list, its own if both are equally long. Otherwise a dishonest computer could split two sentences into 15 true ones and bury the dangerous one among them. The limit of 16 applies to the list it shows. It refuses the policy if the sentences it got are wrong.
   - The warning about one device with several keys looks at every branch behind a sentence.
4. **Compare the policy once, in full.** The screens of all devices show the same 256-bit code, as 64 hexadecimal digits. A shorter code is weaker: whoever passes the keys between devices can search for two policies with the same code, and 64 bits fall to about 2³² tries. The code covers the salt secret, the network, the keys and the branches (`params` after the salt). Without the network, devices set to different networks would show the same code but different addresses:

   ```text
   policy_code = SHAKE256("CTN-WALLET-POLICY-V1" ‖ salt_secret ‖ network ‖ n ‖ keys ‖ m ‖ branches), 32 bytes
   ```
5. **Say what a wait does not do.** It starts when the coin is created. It does not stop a thief who holds a branch without a wait.
6. **Derive the salt on the device,** from the stored salt secret and an address number (§4.4). Refuse an address with any other salt, whoever asks. This holds for receive addresses and for change.
7. **Back up the whole policy.** Every backup holds the keys, the branches, their sentences and the salt secret. The sentences are not needed to spend. A seed alone does not recover the coins.

### 6.2 Swaps

> **Wallets must not offer swaps with real value yet.** [#715](https://github.com/continuon-org/core/issues/715#issuecomment-8087693405) has a first answer to how long each side must wait. It holds against one stated attacker, comes from a search and not a proof, and was reviewed only by the model family that made it. The layouts and spending rules of `0x03` do not depend on the answer, because the wallets choose `refund_height` and nodes accept any.

1. **Use a new secret and new keys for every swap.**
2. **Check the secret's length on the Bitcoin side** with `OP_SIZE 32 OP_EQUALVERIFY`. Otherwise a 33-byte secret could claim the bitcoins while our side rejects it, and one party could take both.
3. **A joint signature counts as used once you hand it over.** Nothing on the chain shows that the other side holds it.
   - Give up the claim only if you made the secret, nobody else knows it and you will never show it, or after your own coin on the other chain is back and buried.
   - Give up the refund only after the other coin is yours and buried.
4. **Save several signed refunds with rising fees** before funding. The signature fixes the fee, so a single refund could get stuck.
5. **Show the terms on the signing device:** both roles, the amount and `refund_height`. It warns if that height is more than ten years (2,629,800 blocks) above the current one, because a mistake there can lock a coin forever. The device recomputes the digest from the terms.
6. **Do not use swaps for savings** (§8.2).

**Why timing matters.** Someone who can outmine the public chain for a while can mine a private branch, hold it back and publish it later. Cost gives no safe number against this, since the attacker also earns the block rewards. The other side can lose both coins in three ways:

- *Removing the funding.* The branch starts before the funding and spends the same money elsewhere. It is published once the secret is shown. The claim is then worthless, and the secret still opens the other coin.
- *Blocking the claim.* The branch leaves the claim out until the refund opens. The attacker takes the refund here and uses the secret on the other chain. More confirmations of the funding do not help, because the refund height is fixed.
- *Replacing the refund by a late claim.* A claim never expires. The side that made the secret takes back its coin on the other chain when the lock there ends. It then publishes a branch in which its claim replaces the refund. This attack exists only if the side that claims our coin made the secret.

So the funding must be buried before the secret is shown, and enough time must be left before the refund. If the side that claims our coin made the secret, the lock on the other chain must also outlast three things in a row: the time until our refund is buried, the time in which the refunding side may not notice that a late claim won instead, and the time until its own claim on the other chain is final. A late claim can win just before the refund is buried. With a lock that covers only the burial, the refunding side then loses both coins. How much waiting is enough depends on hashrate, difficulty and luck. Earlier drafts of this RFC gave numbers, and reviews found states of the chain in which each version fails. So the numbers stand in [#715](https://github.com/continuon-org/core/issues/715#issuecomment-8087693405) and not here.

**Which coin is locked first.** `0x03` allows both orders. In both, the side that does not know the secret locks second, after it has seen the other lock. Otherwise the other side can claim at once and lock nothing. That needs no hashrate at all. Each order suits one case:

- *Slow swap between two strangers.* The holder of our coin locks first, makes the secret and gets the longer lock. The buyer locks the other coin only after the funding here is buried, and only if enough blocks are left before the refund. The third attack then does not exist. In the answer of #715 this takes about 7.5 days, in which the buyer can walk away for free. It is a fallback, not a product.
- *Fast swap with a market maker,* for example over Lightning. Whoever claims our coin makes the secret, so the payment on the other side comes first, for example as a Lightning payment that is held. Our coin is locked only then, with the short lock. A user waits minutes. The waits are too short to stop the three attacks above. The maker carries most of that risk and must cap all the coins it has at risk, including those it has just taken back by a refund. A user who buys our coin shows the secret first and carries the risk that the maker removes the funding, so the wallet caps the amount of one swap. This is a design that nobody has simulated or reviewed. It also needs an exception from the decided rule against short refund times (§2), which the maintainer has not decided.

Block times vary without any attacker, so the lock that should end later can end first. In both orders, wallets must compare the expected clock times of both locks, with a margin, before each step.

**Where rule 3 comes from.** [`scripts/coin_swap_search.py`](../../scripts/coin_swap_search.py) tries every order of moves in a small model of both chains. An earlier form of the rule only forbade joint signatures once the secret was known. It loses both coins in all four cases (each side honest, each side as maker of the secret). With the rule above, the search finds no loss. The search starts when both coins are locked. It leaves out who locks first, reorganizations, blocked claims and fees.

## 7. Trial Type: `0x04` Payout List

**Specified for a testnet trial only.** It is kept for Mainnet only if it passes the four checks in §7.4 before the single re-lock pass. If it is dropped, no tag is reserved for it.

### 7.1 Purpose

A payout-list coin can be spent without a signature, but only into the outputs that were fixed when it was made. From a set height on, one named key can take what is left. One coin can then stand for a tree of many users, each of whom can leave without anyone's permission. It is a much reduced form of [BIP 119](https://github.com/bitcoin/bips/blob/master/bip-0119.mediawiki): no script and no choice between outcomes. A list cannot contain its own hash, so every tree ends.

### 7.2 Rules

`params` is 73 bytes: `outputs_digest(32) ‖ sweep_key(33) ‖ sweep_height(8)`. `outputs_digest` has the form of the `0x25` digest (wave 2 §4.4.1) of a list of outputs. For the empty list, which no `Spend` can have, that is a new hash input (§9). A `sweep_height` of `2⁶⁴ − 1` is never reached in practice, so it switches the sweep off. It needs no rule of its own.

The witness starts with `0x04 ‖ path(1) ‖ sweep_key(33) ‖ sweep_height(8)`, which is 43 bytes. Only the sweep adds more. The node rebuilds `params` with the digest in the last column and compares the hash with the coin.

| Path | Number | Conditions | `outputs_digest` used |
| --- | --- | --- | --- |
| Unfold | `0x00` | The transaction has exactly one input, `min_spend_height == 0` and `min_input_age_blocks == 0`. No signature | The transaction's own |
| Open | `0x01` | None beyond those of every `Spend` (1 to 1,024 inputs and outputs). No signature | That of an empty list |
| Sweep | `0x02` | `h ≥ sweep_height`, and `sweep_key` signs with `spend_branch_tag = 0x02` | Given in the witness (32 bytes), followed by the signature |

- **An unfold has exactly one input.** Otherwise two coins with the same list could be spent together into one set of outputs, and the value of the second would go to the spender or the miner. An open spend and a sweep may have more inputs, because their outputs do not come from a list. The three conditions of the unfold also make the transaction's `txid` predictable, so later payments can be signed before the tree unfolds.
- **The open path** exists because an unfold cannot add a fee input. The last list can hold a small open coin, and anyone can spend that to pay the fee for both. This needs nodes that relay a parent without a fee together with the child that pays for it, and that relay the small coin. The current [relay rules](../../docs/mempool.md) refuse both. Without such relay, each list must pay its own fee in advance, by holding more than it pays out.
- **An open coin belongs to nobody.** Anyone can take it for themselves, not only to pay the fee. So it must never hold more than a fee.
- **Nodes do not compare the coin's own amount with the list.** The digest covers the amount of every output on the list, but not what the coin holds. If the coin holds less than its list pays out, it can never unfold. If it holds more, the rest is a fee. Wallets must check this.

The digest of the empty list is `eed2545078b627e612d6f58033d7433229902a799af2ca5bbaef94d2b4dec0e5`. It changes if the empty list gets a tag of its own (§9).

**Vector L-1.** One output, `Spendable { amount: 9,000, locking_digest: [0xcc; 32] }`, `sweep_key = 01 ‖ [0xe1; 32]`, `sweep_height = 200,000`.

- `outputs_digest = f4ff877d5e261b07d884664d2fa469ea79f80e44e509c7f379f56e05b951bc6d`
- `locking_digest = 9165eaef9362c78aed126cdb6b68e4def3b35f1d8bd23e01d70737ec5ae5fa8a`

**Must be rejected:** an unknown `scheme_id` in the sweep key; an unknown path number; an unfold or open spend that carries a digest or a signature; a sweep without its digest or with a signature too few or too many; trailing bytes; an unfold with two inputs, with another output order, with another output, or with a height or age lock; a sweep one block early; an open spend of a coin whose list is not empty.

### 7.3 Known costs

- An open input weighs 83. A block could hold about 25,255 of them, against 264 inputs today. Each is one database lookup and one deletion, and this has not been measured.
- A sweep weighs 8,499. In a tree of 7 levels with 8 branches at each, one user who leaves alone can force the operator to sweep 49 coins one by one, about eleven times the user's own cost `[estimate]`.
- Coins inside a list with a sweep height must be renewed before that height. Wallets must never present them as savings (Constitution §1.5).
- "No unnecessary features at genesis" (Constitution §1.3) is the best argument against this type. It mainly serves payment services built on top.

### 7.4 The four checks

1. An independent team runs a payment service on it on the testnet with at least 10,000 test users, and says why trees of pre-signed transactions were not enough.
2. A forced exit of all users finishes inside the exit window, with the operator switched off and blocks half full. Before that test, the testnet nodes either relay a parent without a fee together with its child, or the lists pay their fees in advance (§7.2).
3. The worst block of open inputs validates within 500 ms on ordinary hardware. The test starts with a cold disk cache and a coin database of realistic size, because each input is a random read from disk.
4. The one-input rule of the unfold is proved in Lean and reviewed by two outsiders. In addition, either one signature for several coins (`#63`) is admitted, or the operator's cost above is shown to be acceptable.

## 8. Adversarial Threat Model & Trade-Offs

### 8.1 Attacks and what stops them

| Attack | Defence | What remains |
| --- | --- | --- |
| A hidden third way to spend | Every condition is in the hash input, which has one encoding. Two different sets of conditions with one address are a SHA3-256 collision | The other party must recompute the digest |
| One key counted twice | Keys strictly increase, and `signer_mask` names positions | Two keys can still belong to one person |
| A branch that needs nobody | Empty masks and threshold 0 are invalid | — |
| Moving a signature to another path, coin or type | The message covers the path number and every coin's conditions | — |
| A computer that swaps a cosigner's key | Devices compare the policy once, in full, and store it | Setup is the critical moment |
| A changed branch in a long list | Devices rebuild the list from the sentences they show and compare every byte (§6.1) | A user who does not read the sentences |
| A computer that withholds a salt | The device derives every salt itself (§6.1) | A device that skips this rule |
| Removing a swap's funding with majority hashrate | A deep funding (§6.2) | The fast swap has none of the defences in this row and the next two. Only caps limit the loss: the maker's on all the coins it has at risk, and the wallet's on a single swap. For the slow swap, an attacker stronger than the one in [#715](https://github.com/continuon-org/core/issues/715#issuecomment-8087693405) |
| Blocking a swap claim with majority hashrate | A long refund time (§6.2) | The same |
| Replacing a swap's refund by a late claim with majority hashrate | The holder of our coin makes the secret, or the lock on the other chain outlasts the burial of the refund plus the time to answer a late claim (§6.2) | The same |
| A coin that nobody can ever spend | Devices check the policy and warn about far waits (§6.1) and refund heights (§6.2) | Nodes accept a height that is never reached, a hash lock whose 32-byte secret nobody knows, and key bytes that belong to no key |
| A block full of costly signature checks | Weight. At most 265 checks | The `#65` benchmark is still open |
| Larger unspent-coin set | None needed: every type is a 41-byte output with the same surcharge | — |

A quantum attacker who sees the unused public keys in a witness gains nothing known against hash-based signatures.

### 8.2 What the swap assumes about SHA-256

The swap is the only rule in which consensus uses SHA-256 directly. `SLH-DSA-SHA2-128s` also depends on it, but a holder can choose the SHAKE family instead.

| If this fails | Swap with another chain | Payment for data on our chain (`#155`) |
| --- | --- | --- |
| An outsider finds the secret from `hash_lock` | No theft: the claim also needs the claim key | The same |
| The claimant finds a secret nobody gave them | They can take that one coin before the refund | They can take that one payment without delivering |
| The claimant prepares two secrets with one hash | Harmless if both chains use SHA-256 and check for 32 bytes | The seller can publish the wrong one. The recipe for `#155` must prevent this outside consensus |

The loss is limited to coins that are locked in a swap at that time. Supply rules and other coins do not depend on it. After such a break, swaps could no longer be used safely, and no replacement could be added. Swaps should therefore be short-lived and never hold savings.

### 8.3 What this design gives up

- Policies that need more than 8 keys or 40 branches. Three groups, such as "any 2 of 3, any 2 of 3 and 1 of 2", fit only if their list does, and a device shows them as several sentences.
- Privacy of unused branches once a coin is spent.
- Small transactions: each signature is 7,856 bytes, so a "3 of 5" spend weighs almost three times a single-key one.
- Recovery from a mistake: a wrong policy or a lost salt secret cannot be repaired.

## 9. Changes Needed Later

This RFC makes none of these changes. They come in one re-lock. The whole-block spec that it had to wait for (`#528`) is locked. They need new versions of the wave 2 file and the `spec-lock-approved` label.

**This RFC is not a rule.** RFCs are not in the specification manifest. The rules of an admitted type must stand in full in wave 2 and in a locked Lean file.

| Where | Change |
| --- | --- |
| Wave 2 §1 W2-C(2), §4.2, §4.4 | Admit the template tags, their witnesses and their `spend_branch_tag` values. Say that `scheme_id` in the message is the signer's own |
| Wave 2 §6.1 | If a type gets a Lean spec of its own, add it to the eight specs that the registry must list, and register that spec and its vectors in `lean/consensus-registry.yaml` |
| Wave 2 §2.4, `ARCHITECTURE.md` §8(b) | List SHA-256 as a direct use, with test vectors and a second implementation |
| Wave 2 §4.5 | Charge `extra_sig_weight` per signature. Raise the limit from 264 to 265 signature checks. The limit of 264 inputs stays |
| `CodecSpec.lean` | New witness and lock constructors, layouts and limits. The statement that every lock is `SingleSig` changes |
| `SpendSpec.lean` | `authorized`, `InputRules` and the key-binding statement cover several signers, waits, heights and the secret. `Env` gains SHA-256 |
| `WeightSpec.lean` | One entry in `schemes` per signature, not per input, and the new limit |
| `ValidBlockSpec.lean` | `txMeasure` and `encodedWeight` read one scheme from each witness. They need one per signature. `BlockLimitsStmt` counts witnesses, one per input, so its 264 stays. Its comment calls them signatures, whose limit becomes 265 and needs a statement of its own |
| `docs/wallet-format.md` | A backup format that holds the policy, its sentences (§6.1) and its `salt_secret` (§4.4) |
| `crates/core-types`, `crates/node`, wallet | Decoder, rules and signing. The stored coin entry already holds what is needed |
| `verification/rules-aeneas`, [`docs/rust-rule-coverage.md`](../../docs/rust-rule-coverage.md) | Proofs that the new Rust rule code matches the locked specs, for every input (`ARCHITECTURE.md` §8) |
| **Only if `0x04` is kept or tried** | An input without a signature breaks four stated facts: the limit of 264 inputs, the limit of 4,049 new `Spendable` outputs (`SpendableBoundStmt`, `BlockLimitsStmt`; with three open inputs such a block can create 4,095), "every `Spend` has at least one signed input" (wave 2 §4.2), and "at most `80 B` of burn payload per signature" (wave 2 §4.2). `BurnBytesStmt` itself still holds, because it counts witnesses, but its comment and its figure of 21,120 bytes per block do not. The open path also needs the `0x25` digest of an empty list. `CodecSpec.lean` allows that digest only for 1 to 1,024 outputs, so either `HashInput.outputs` allows 0 outputs, which also changes `IdentifiersStmt` and wave 2 §4.4.1, or the empty list gets a tag of its own, which also changes `HashInputStmt` and wave 2 §2.3. `HashLayoutStmt` must state the bytes in both cases |

**Trial on the testnet.** Testnet v0 admits only `0x00`. A later testnet build has to admit `0x01` and `0x03`, with `0x04` behind its own switch. The trial of `0x03` covers its three uses: swaps, payments for data (`#155`) and routed payments together with `0x01`.

### 9.1 Proposed Testnet v0 admission priority: shared custody first

Before the public v0 opening, prioritize actual `0x01` custody and delayed
recovery. Do not make the shared-custody milestone depend on the swap or payout
trial. This changes the proposed rollout order, **not** the current node rules.
No public network is activated here. The owner should not need to reserve a
pre-signed transaction, renew an existing coin or contact a maintainer to spend.

Use the following concrete acceptance fixture, distinct from a consensus
requirement to use that particular wallet policy:

- Three ordinary, independently backed-up keys A/B/C; any two authorize a
  payment at once. A separately backed-up recovery key D can authorize a
  newly prepared payment after 262,980 blocks from creation of the funding
  output. At nominal 120-second blocks this is about a year, not a
  calendar-time guarantee. A/B/C retain their original path after the wait.
- On an isolated network, create an ordinary non-coinbase output with these
  committed conditions. Restore the full policy, including salt information,
  from backups independently of the funding machine and original software
  session. For each of A/B/C, simulate losing that one key and freshly
  authorize a spend with the remaining two. Independently verify serialized
  transaction, whole-bill display, signature checks, confirmation and value
  conservation against real node validation on separate rehearsals.
- For D, verify refusal one block before eligibility and acceptance at the
  first eligible block using a fresh authorization. Repeat with the funding
  transaction included one block later on a replacement history; read its
  creation height from that history. Check the ordinary threshold remains
  valid regardless of the delay. Account for all fees and other ordinary
  transaction constraints (including maturity if using coinbase outputs).
- The recovery path is deliberately weaker once its wait has elapsed.
  Backup D must therefore be protected; it is not a maintainer or emergency
  authority. A wait is not an expiry or proof of death. No migration or
  renewal is required merely to retain a spendable output, but the owner
  would have to move funds to renew the original stronger protection.

**Admission gate.** The fixture in `scripts/test_coin_types.py` checks the
draft codec and branch selection, including all one-key-loss cases and
height boundaries on two histories. Its signature bytes are placeholders;
they are not actual approvals and the reference check does not implement
a blockchain reorganization. Before calling this a v0 feature, complete
the corresponding changes in §9 with a separate approved specification
re-lock, real SLH-DSA witness verification for both supported schemes,
full-bill signing on the selected branch, canonical witness and weight
vectors, Rust/Lean correspondence as required by the launch gates,
independent reviews and the real-node rehearsals above. No real funds.
Do not accept mixed rules on an already-open network. If this work misses
the release-readiness gate, report the missing evidence rather than silently
claiming the feature exists.

**Statements to lock for the two types.** Each needs a proof, a refutation of a plausible wrong rule, and vectors:

1. A coin with custody conditions is spent only along a listed branch, after its wait, with valid signatures from `threshold` different keys of that branch. The only alternative is a named SHA3-256 collision.
2. A coin with swap terms is spent only by the claim, the refund or the joint path as in §4.3, or by a named collision.
3. Equal digests mean equal conditions, or a named collision.
4. Each witness and each set of conditions has exactly one encoding.
5. Every spend that meets the listed conditions is accepted. No unlisted rule can lock a coin.

## 10. Verification Artifacts

- [`scripts/coin_types.py`](../../scripts/coin_types.py) is a small reference model of the layouts and conditions, with signature checks left abstract. It computes the digests, sizes and weights.
- [`scripts/test_coin_types.py`](../../scripts/test_coin_types.py) runs in CI. It requires the table rows and sentences that hold those values to be in this text word for word. It builds the four address digests from bytes written out by hand, tests the reject cases that need no real signature, and tries every mask and threshold of 1- and 2-branch policies over three keys, with waits of 0 and 5 blocks, just before the second wait ends and when it ends. Signatures in the wrong order, or moved to another branch or coin, need real signatures, so the model cannot reject them. Other numbers here, such as the branch counts in §4.2 and §5, are not checked by CI.
- [`scripts/coin_swap_search.py`](../../scripts/coin_swap_search.py) is the search behind §6.2 rule 3. The same tests run it.

**These are tests, not proofs.** The draft Lean model mentioned in §5 covered an earlier form that listed exact groups of signers and had no joint path. It does not cover this version. There is no Rust code yet.

## 11. Open Question

**Does `0x03` become permanent?** The maintainer decides before the rule freeze, from the testnet trial of its three uses (§9). How long a swap must wait is one part of that. A slow swap between strangers takes days ([#715](https://github.com/continuon-org/core/issues/715#issuecomment-8087693405)) and would hardly justify a permanent rule by itself. The fast swap, payments for data and routed payments have to show their worth in the trial. The waiting times are advice for wallets, so they can change at any time, also after launch.
