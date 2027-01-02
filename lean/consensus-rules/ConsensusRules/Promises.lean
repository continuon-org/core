import ConsensusRules.ValidBlockProofs
import ConsensusRules.SpendNonvacuity
import ConsensusRules.WireBridge

/-!
What the locked block rules give an ordinary holder, as theorems. Nothing here
changes a rule, and these statements are not locked.

* `no_seizure`: an unspent coin stays unspent, unchanged, in every extension of
  the chain, until a payment names it with a matching key and a signature that
  verifies.
* `no_trap`: at every valid state a mature coin can be moved, by one block with
  two transactions, to any destination, given a signature that verifies and a
  proof of work. The exceptions are in its hypotheses and its last line.
* `heavy_scheme_traps`: the one network parameter that can trap coins. The locked
  `TestnetExtraWeightRoomStmt` keeps the Testnet v0 profile away from it.
* `chain_ends`: every valid chain is finite.
* `block_rule_unique`, `genesis_rule_unique`: the locked statements leave no
  freedom in the block rule.

Scope: one chain. A branch with more work can drop the block that created a coin,
and a miner can leave a payment out. Only `SingleSig` coins exist in these rules.
That signatures cannot be forged and that hashes do not collide is not proved
here: a collision is a stated alternative, and a forged signature would count as
the owner's.
-/

namespace ConsensusRules.Promises

open WireCodec
open ConsensusRules ConsensusRules.Spend

/-! ## No seizure -/

/-- `t`, applied at height `h`, spends the coin `e` at `op` on its own terms:
the key is the one the coin commits to, the waits are over, and a signature
under that key verifies on a message that covers the whole payment. -/
def Moves (env : Env) (h : Nat) (op : OutPoint) (e : UtxoEntry) (t : Transaction) : Prop :=
  ∃ (s : WireCodec.Spend) (i : Nat) (inp : TxIn) (w : InputWitness) (x : SignedSpend),
    t.base = .spend s ∧ s.inputs.1[i]? = some inp ∧ inp.prevout = op ∧
    t.witness.1[i]? = some w ∧
    singleSigLockingDigest env.hash w.scheme w.pubkey = e.output.lockingDigest ∧
    e.createHeight + inp.minAge.1 ≤ h ∧ (e.isCoinbase = true → e.createHeight + 720 ≤ h) ∧
    x.genesisId = env.genesisId ∧ x.spend = s ∧ x.inputIndex.1 = i ∧ x.scheme = w.scheme ∧
    x.spent.1[i]? = some e.output ∧
    env.verify w.scheme w.pubkey (x.message env.hash) w.signature = true

theorem spend_keeps {env : Env} {h : Nat} {u u' : Utxo} {t : Transaction} {s : WireCodec.Spend}
    {fee : Nat} {op : OutPoint} {e : UtxoEntry} (hb : t.base = .spend s)
    (ha : applySpend env h u s t.witness.1 = some (u', fee)) (hl : lookup u op = some e) :
    lookup u' op = some e ∨ Moves env h op e t := by
  obtain ⟨prev, _, r, rfl⟩ := spend_accept ha
  by_cases hm : op ∈ prevouts s
  · right
    obtain ⟨inp, hin, hop⟩ := List.mem_map.mp hm
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hin
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    have he : prev[i]? = some (prev[i]'(by rw [r.prev_count]; exact hlt)) := by simp
    have hw : t.witness.1[i]? = some (t.witness.1[i]'(by rw [r.witness_count]; exact hlt)) := by simp
    have ir := r.inputs i inp _ _ hi he hw
    have hee := ir.unspent
    rw [hop, hl] at hee
    have hee := Option.some.inj hee
    rw [← hee] at ir he
    obtain ⟨x, h1, h2, h3, _, _, h4, h5, h6⟩ := ir.signature
    exact ⟨s, i, inp, _, x, hb, hi, hop, hw, ir.key_commitment, ir.relative_lock, ir.maturity,
      h1, h2, h4, h5, by rw [h3, List.getElem?_map, he]; rfl, h6⟩
  · left
    rw [lookup_append, lookup_removeSpent, ite_eq_right hm, hl]; rfl

theorem spends_keep {env : Env} {h : Nat} {txs : BlockTxs} {u u' : Utxo} {fee : Nat}
    {op : OutPoint} {e : UtxoEntry} (hr : runSpends env h u txs = some (u', fee))
    (hl : lookup u op = some e) : lookup u' op = some e ∨ ∃ t ∈ txs, Moves env h op e t := by
  induction txs generalizing u fee with
  | nil => simp only [runSpends, Option.some.injEq, Prod.mk.injEq] at hr; exact .inl (hr.1 ▸ hl)
  | cons t rest ih =>
    obtain ⟨s, u₁, f, fs, hb, h1, h2, _⟩ := runSpends_cons hr
    rcases spend_keeps hb h1 hl with h3 | h3
    · rcases ih h2 h3 with h4 | ⟨t', h4, h5⟩
      · exact .inl h4
      · exact .inr ⟨t', List.mem_cons_of_mem _ h4, h5⟩
    · exact .inr ⟨t, List.mem_cons_self, h3⟩

theorem block_keeps {env : Env} {h : Nat} {b : BlockTxs} {u u' : Utxo}
    {op : OutPoint} {e : UtxoEntry} (hr : connectBlock env h u b = some u')
    (hl : lookup u op = some e) : lookup u' op = some e ∨ ∃ t ∈ b, Moves env h op e t := by
  obtain ⟨t, rest, c, mid, fees, rfl, _, _, _, hrun, _, _, _, rfl⟩ :=
    (Spend.block_exact env h u b u').mp hr
  rcases spends_keep hrun hl with h1 | ⟨t', h1, h2⟩
  · left; rw [lookup_append, h1]; rfl
  · exact .inr ⟨t', List.mem_cons_of_mem _ h1, h2⟩

/-- **No seizure**, over any number of blocks after any state. The coin that
remains is the same entry: same amount, same lock, same age. -/
theorem no_seizure {env : Env} {blocks : List BlockTxs} {h : Nat} {u u' : Utxo}
    {op : OutPoint} {e : UtxoEntry} (hc : connectFrom rules env h u blocks = some u')
    (hl : lookup u op = some e) :
    lookup u' op = some e ∨
      ∃ n b, blocks[n]? = some b ∧ ∃ t ∈ b, Moves env (h + n) op e t := by
  induction blocks generalizing h u with
  | nil => simp only [connectFrom, Option.some.injEq] at hc; exact .inl (hc ▸ hl)
  | cons b rest ih =>
    simp only [connectFrom] at hc
    split at hc
    · simp at hc
    · next u₁ h1 =>
      rcases block_keeps h1 hl with h2 | h2
      · rcases ih hc h2 with h3 | ⟨n, b', h3, h4⟩
        · exact .inl h3
        · exact .inr ⟨n + 1, b', by simpa using h3, by rw [show h + (n + 1) = h + 1 + n by omega]; exact h4⟩
      · exact .inr ⟨0, b, rfl, h2⟩

/-- With the key: only the owner's own key and signature can move the coin, or
someone shows two different locks with one digest. -/
theorem moves_needs_key {env : Env} {h : Nat} {op : OutPoint} {e : UtxoEntry} {t : Transaction}
    {scheme : SchemeId} {pk : FixedBytes 32} (hm : Moves env h op e t)
    (hk : e.output.lockingDigest = singleSigLockingDigest env.hash scheme pk) :
    (∃ (x : SignedSpend) (sig : FixedBytes SIGNATURE_BYTES), t.base = .spend x.spend ∧
        x.genesisId = env.genesisId ∧ e.output ∈ x.spent.1 ∧
        env.verify scheme pk (x.message env.hash) sig = true) ∨
      ∃ (s' : SchemeId) (pk' : FixedBytes 32), (s', pk') ≠ (scheme, pk) ∧
        singleSigLockingDigest env.hash s' pk' = singleSigLockingDigest env.hash scheme pk := by
  obtain ⟨s, i, inp, w, x, h1, _, _, _, h5, _, _, h8, h9, _, _, h12, h13⟩ := hm
  by_cases hp : (w.scheme, w.pubkey) = (scheme, pk)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact .inl ⟨x, w.signature, by rw [h9]; exact h1, h8, List.mem_of_getElem? h12, h13⟩
  · exact .inr ⟨w.scheme, w.pubkey, hp, h5.trans hk⟩

/-! ## No trap -/

/-- One input, the coin at `op`, and one output, `o`. -/
def rescueSpend (op : OutPoint) (o : Spendable) : WireCodec.Spend :=
  ⟨toU64 0, ⟨[⟨op, toU32 0⟩], by simp only [List.length_cons, List.length_nil]; decide⟩,
    ⟨[.spendable o], by simp only [List.length_cons, List.length_nil]; decide⟩⟩

/-- What the owner of `e` signs to move it to `o`. -/
def rescueMessage (env : Env) (op : OutPoint) (e : UtxoEntry) (o : Spendable) (scheme : SchemeId) :
    Hash32 :=
  inputMessage env (rescueSpend op o) ⟨[e.output], rfl⟩ 0 scheme

def rescueTx (op : OutPoint) (o : Spendable) (w : InputWitness) : Transaction :=
  ⟨.spend (rescueSpend op o), ⟨[w], by simp only [List.length_cons, List.length_nil]; decide⟩, rfl⟩

/-- An empty coinbase at height `h`. It claims nothing, which is valid. -/
def emptyCoinbase (h : U64) : Transaction :=
  ⟨.coinbase ⟨h, ⟨[], by decide⟩, ⟨[], by decide⟩, by simp [coinbaseOutputsOk]⟩, ⟨[], by decide⟩, rfl⟩

theorem amount_le (a : Amount) : 1000 ≤ a.1.1 ∧ a.1.1 ≤ MAX_SUPPLY_ATOMS := by
  exact of_decide_eq_true a.2

theorem rescue_applies {env : Env} {h : Nat} {u : Utxo} {op : OutPoint} {e : UtxoEntry}
    {o : Spendable} {w : InputWitness} (hl : lookup u op = some e)
    (hh : e.createHeight ≤ h) (hm : e.isCoinbase = true → e.createHeight + 720 ≤ h)
    (hk : singleSigLockingDigest env.hash w.scheme w.pubkey = e.output.lockingDigest)
    (ho : o.amount.1.1 ≤ e.output.amount.1.1)
    (hs : env.verify w.scheme w.pubkey (rescueMessage env op e o w.scheme) w.signature = true)
    (hf : ∀ n, lookup u ⟨txid env.hash (.spend (rescueSpend op o)), n⟩ = none) :
    ∃ u' fee, applySpend env h u (rescueSpend op o) [w] = some (u', fee) ∧
      lookup u' ⟨txid env.hash (.spend (rescueSpend op o)), toU32 0⟩ = some ⟨o, h, false⟩ := by
  have hr : resolve u (rescueSpend op o).inputs.1 = some [e] := by
    simp [rescueSpend, resolve, hl]
  have h1 := amount_le e.output.amount
  have h2 := amount_le o.amount
  have hok : spendOk env h (rescueSpend op o) [w] [e] = true := by
    rw [spendOk_iff]
    refine ⟨rfl, by simp [prevouts, rescueSpend], ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · simpa [totalIn, UtxoEntry.atoms] using h1.2
    · simpa [totalOut, rescueSpend, outAtoms] using h2.2
    · simpa [totalIn, UtxoEntry.atoms, totalOut, rescueSpend, outAtoms] using ho
    · simp [rescueSpend, toU64]
    · simp [rescueSpend, burnCount]
    · intro i inp e' hi he
      match i with
      | 0 =>
        simp only [rescueSpend, List.getElem?_cons_zero, Option.some.injEq] at hi he
        subst hi; subst he
        exact (ageOk_iff ..).mpr ⟨by simpa [toU32] using hh, hm⟩
      | i + 1 => simp at he
    · intro i e' w' he hw
      match i with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he hw
        subst he; subst hw
        simp only [authorized, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hk, hs⟩
      | i + 1 => simp at he
  have hfr : allFresh (removeSpent u (prevouts (rescueSpend op o)))
      (created env h (.spend (rescueSpend op o))) = true := by
    rw [allFresh_iff]
    intro kv hkv
    have hid := (mem_created hkv).1
    have := hf kv.1.vout
    rw [← hid] at this
    rw [lookup_removeSpent]
    split
    · rfl
    · exact this
  refine ⟨_, _, by simp only [applySpend, hr, hok, hfr, Bool.and_self, ite_true]; rfl, ?_⟩
  rw [lookup_append, lookup_removeSpent]
  have := hf (toU32 0)
  rw [this, ite_self, Option.none_or]
  show lookup [(⟨_, toU32 0⟩, _)] _ = _
  simp [lookup, isCoinbaseTx]

theorem createHeight_le {env : Env} {bs : List BlockTxs} {u : Utxo} {op : OutPoint}
    {e : UtxoEntry} (hc : connectChain rules env bs = some u) (hl : lookup u op = some e) :
    e.createHeight ≤ bs.length := by
  obtain ⟨p, hp, _, _, h1, _⟩ := (chain_inv bs u hc).inv.origin _ (mem_of_lookup hl)
  have := hist_height_le p hp
  simp only at h1
  omega

/-- **No trap, body.** On every valid chain, a mature coin whose key signs can
be moved to any destination by a block of two transactions. Or the chain and
the new payment show two different transactions with one `txid`. -/
theorem no_trap_body {env : Env} {bs : List BlockTxs} {u : Utxo} {op : OutPoint}
    {e : UtxoEntry} {o : Spendable} {w : InputWitness} {ht : U64}
    (hc : connectChain rules env bs = some u) (hl : lookup u op = some e)
    (hht : ht.1 = bs.length + 1)
    (hm : e.isCoinbase = true → e.createHeight + 720 ≤ bs.length + 1)
    (hk : singleSigLockingDigest env.hash w.scheme w.pubkey = e.output.lockingDigest)
    (ho : o.amount.1.1 ≤ e.output.amount.1.1)
    (hs : env.verify w.scheme w.pubkey (rescueMessage env op e o w.scheme) w.signature = true) :
    (∃ u', connectBlock env (bs.length + 1) u [emptyCoinbase ht, rescueTx op o w] = some u' ∧
      lookup u' ⟨txid env.hash (.spend (rescueSpend op o)), toU32 0⟩ =
        some ⟨o, bs.length + 1, false⟩) ∨
      TxidCollision env (basesOf bs ++ [.spend (rescueSpend op o)]) := by
  have hf := created_fresh env bs u [] u 0 hc rfl (.spend (rescueSpend op o)) (by
    intro i hi
    simp only [rescueSpend, List.mem_singleton] at hi
    subst hi; simp [hl])
  rcases hf with hf | hf
  · left
    obtain ⟨u', fee, h1, h2⟩ := rescue_applies (h := bs.length + 1) hl
      (by have := createHeight_le hc hl; omega) hm hk ho hs hf
    refine ⟨u', ?_, h2⟩
    have hrun : runSpends env (bs.length + 1) u [rescueTx op o w] = some (u', fee) := by
      simp only [runSpends, rescueTx]
      rw [h1]; rfl
    have := (Spend.block_exact env (bs.length + 1) u [emptyCoinbase ht, rescueTx op o w] u').mpr
      ⟨emptyCoinbase ht, [rescueTx op o w], _, u', fee, rfl, rfl, by omega, hht, hrun, by
        simp [blockSpent, txSpent, rescueTx, prevouts, rescueSpend], by simp [totalOut], by
        simp [created, createdFrom, outputsOf], by simp [created, createdFrom, outputsOf]⟩
    exact this
  · right
    simpa using hf

/-! ## No trap, with the header -/

open ConsensusRules.ValidBlock (Network ChainState validBlock validChain validGenesis HeaderRules
  RootRules powDigest encodedWeight)

/-- The header that a miner would try for the body `txs` on top of `chain`, at
the last second the rules allow. Only the nonce is free. -/
def rescueHeader (net : Network) (genesis parent : BlockHeader) (height : Nat)
    (txs : Vec Transaction 1 MAX_BLOCK_TXS) (nonce : Hash32) : BlockHeader where
  nonce := nonce
  prevHash := net.env.hash (0x06 :: headerCodec.encode parent)
  txMerkleRoot := txMerkleRoot net.env.hash (txs.map fun t => txid net.env.hash t.base)
  witnessCommitmentRoot := witnessCommitmentRoot net.env.hash (txs.map (wtxid net.env.hash))
  timestamp := ⟨⟨2 ^ 40, by decide⟩, by decide⟩
  nBits :=
    let n := ConsensusRules.compress (asertNextTarget (ConsensusRules.expand genesis.nBits.1.1) (height - 1)
      ((parent.timestamp.1.1 : Int) - (genesis.timestamp.1.1 : Int)))
    have hc : ConsensusRules.canonicalNBits n = true := expected_nbits_canonical genesis.nBits.1.1
      genesis.timestamp.1.1 parent.timestamp.1.1 height
    ⟨⟨n, by
      have := hc
      unfold ConsensusRules.canonicalNBits at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact Nat.lt_of_lt_of_eq this.1.1.1.1.1.1 (by decide)⟩,
      by rw [wire_canonicalNBits_eq]; exact hc⟩

def rescueBody (ht : U64) (op : OutPoint) (o : Spendable) (w : InputWitness) :
    Vec Transaction 1 MAX_BLOCK_TXS :=
  ⟨[emptyCoinbase ht, rescueTx op o w], by simp only [List.length_cons, List.length_nil]; decide⟩

def extraOf (net : Network) : SchemeId → Nat
  | .sha2_128s => net.extraSigWeight .slhDsaSha2_128s
  | .shake_128s => net.extraSigWeight .slhDsaShake_128s

/-- A profile that meets the locked limit meets the condition of `no_trap`. -/
theorem room_extraOf {net : Network} (h : Weight.ExtraWeightRoomFor net.extraSigWeight)
    (scheme : SchemeId) : extraOf net scheme ≤ 2088537 := by
  cases scheme <;> exact h _

/-- The rescue block weighs 8,615 plus the extra weight of one signature. -/
theorem rescue_weight (net : Network) (hd : BlockHeader) (ht : U64) (op : OutPoint)
    (o : Spendable) (w : InputWitness) :
    encodedWeight net.extraSigWeight ⟨hd, rescueBody ht op o w⟩ = 8615 + extraOf net w.scheme := by
  obtain ⟨l1, _, l3, _, l5, l6, l7, l8, _⟩ := lengths_stmt
  have hc : (baseTxCodec.encode (emptyCoinbase ht).base).length = 11 := by
    rw [show (emptyCoinbase ht).base = .coinbase _ from rfl]
    exact (l5 _).trans (by simp [compactSizeLength])
  have hs : (baseTxCodec.encode (rescueTx op o w).base).length = 96 := by
    rw [show (rescueTx op o w).base = .spend (rescueSpend op o) from rfl]
    exact (l6 _).trans (by simp [rescueSpend, compactSizeLength, TxOut.wireLength])
  have hw0 : (txWitnessCodec.encode (emptyCoinbase ht).witness).length = 1 :=
    (l8 _).trans (by simp [emptyCoinbase, compactSizeLength])
  have hw1 : (txWitnessCodec.encode (rescueTx op o w).witness).length = 7891 :=
    (l8 _).trans (by simp [rescueTx, compactSizeLength])
  have e1 : (transactionCodec.encode (emptyCoinbase ht)).length = 12 := by
    show (baseTxCodec.encode _ ++ txWitnessCodec.encode _).length = 12
    rw [List.length_append, hc, hw0]
  have e2 : (transactionCodec.encode (rescueTx op o w)).length = 7987 := by
    show (baseTxCodec.encode _ ++ txWitnessCodec.encode _).length = 7987
    rw [List.length_append, hs, hw1]
  simp only [encodedWeight, rescueBody, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    e1, e2, compactSizeBytes_length, List.length_cons, List.length_nil]
  cases hsc : w.scheme <;>
    simp [emptyCoinbase, rescueTx, rescueSpend, outputsOf, compactSizeLength, extraOf, hsc] <;> omega

/-! ## Every chain ends -/

theorem six_later {ts : List Nat} (hv : timestampsValid ts = true) {i : Nat}
    (h : i + 6 < ts.length) : ts.getD i 0 < ts.getD (i + 6) 0 := by
  have h1 := (timestampsValid_at hv (i := i + 6) (by omega) h).2
  exact Nat.lt_of_le_of_lt (timestamps_monotone ts hv i _ (by omega) (by omega)) h1

/-- **Every valid chain is finite.** At most six blocks share a second, and no
block is later than second `2⁴⁰`. After that no coin can move. -/
theorem chain_ends {net : Network} {blocks : List Bytes} {st : ChainState}
    (hv : validChain net blocks = some st) : blocks.length ≤ 6 * (2 ^ 40 + 1) := by
  obtain ⟨bs, hb, _, hts, _⟩ := ValidBlock.chain_parts net blocks st hv
  generalize hT : bs.map (fun b => b.header.timestamp.1.1) = T at hts
  have hTl : T.length = blocks.length := by rw [← hT, hb]; simp
  have grow : ∀ k, 6 * k < T.length → k ≤ T.getD (6 * k) 0 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have h2 := six_later hts (i := 6 * k) (by omega)
      rw [show 6 * (k + 1) = 6 * k + 6 by omega]
      omega
  refine Classical.byContradiction fun hlt => ?_
  have h1 := grow (2 ^ 40 + 1) (by omega)
  have h2 : T.getD (6 * (2 ^ 40 + 1)) 0 ≤ 2 ^ 40 := by
    rw [← hT]
    have hi : 6 * (2 ^ 40 + 1) < bs.length := by rw [← hT] at hTl; simp at hTl; omega
    have := of_decide_eq_true (bs[6 * (2 ^ 40 + 1)]'hi).header.timestamp.2
    simpa [List.getD, List.getElem?_eq_getElem hi, WireCodec.MAX_CONSENSUS_TIMESTAMP] using this
  omega

/-- **No trap.** Take any valid chain whose tip is before the last second, any
mature unspent coin on it, any destination, and a signature by the coin's key.
There is a block template, with only the nonce open, such that every nonce that
meets the difficulty gives a valid next block that moves the coin there. The
exceptions are explicit: a `txid` collision that the chain and the payment
show, or a signature scheme that the network made too heavy for any block. -/
theorem no_trap {net : Network} {blocks : List Bytes} {st : ChainState} {op : OutPoint}
    {e : UtxoEntry} {o : Spendable} {w : InputWitness}
    (hv : validChain net blocks = some st) (hl : lookup st.utxo op = some e)
    (htip : ∀ p, st.headers.getLast? = some p → p.timestamp.1.1 < 2 ^ 40)
    (hm : e.isCoinbase = true → e.createHeight + 720 ≤ st.headers.length)
    (hx : extraOf net w.scheme ≤ 2088537)
    (hk : singleSigLockingDigest net.env.hash w.scheme w.pubkey = e.output.lockingDigest)
    (ho : o.amount.1.1 ≤ e.output.amount.1.1)
    (hs : net.env.verify w.scheme w.pubkey (rescueMessage net.env op e o w.scheme) w.signature =
      true) :
    (∃ (body : Vec Transaction 1 MAX_BLOCK_TXS) (header : Hash32 → BlockHeader),
      ∀ nonce, (header nonce).nonce = nonce ∧
        (beNat (powDigest net (header nonce)).1 ≤ ConsensusRules.expand (header nonce).nBits.1.1 →
          ∃ st', validBlock net st (blockCodec.encode ⟨header nonce, body⟩) = some st' ∧
            lookup st'.utxo ⟨txid net.env.hash (.spend (rescueSpend op o)), toU32 0⟩ =
              some ⟨o, st.headers.length, false⟩)) ∨
      ∃ bs : List Block, blocks = bs.map blockCodec.encode ∧
        TxidCollision net.env (basesOf (bs.tail.map (·.txs.1)) ++ [.spend (rescueSpend op o)]) := by
  obtain ⟨bs, hb, hh, hts, _, hc, _, _⟩ := ValidBlock.chain_parts net blocks st hv
  have hne : bs ≠ [] := by
    intro h0; subst h0
    simp only [List.map_nil] at hb; subst hb
    simp [validChain] at hv
  have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
  have hlen : st.headers.length = bs.length := by rw [hh]; simp
  have hlen' : (bs.tail.map (·.txs.1)).length + 1 = st.headers.length := by
    rw [hlen]; simp; omega
  have hsize : st.headers.length < 256 ^ 8 := by
    have := chain_ends hv
    rw [hb, List.length_map, ← hlen] at this
    omega
  let ht : U64 := ⟨st.headers.length, hsize⟩
  have key := no_trap_body (ht := ht) (o := o) hc hl (by simp only [ht]; omega)
    (by rw [hlen']; exact hm) hk ho hs
  rcases key with ⟨u', h1, h2⟩ | h1
  · left
    rw [hlen'] at h1 h2
    obtain ⟨g, hg⟩ : ∃ g, st.headers[0]? = some g := ⟨st.headers[0]'(by omega), by simp⟩
    obtain ⟨p, hp⟩ : ∃ p, st.headers[st.headers.length - 1]? = some p :=
      ⟨st.headers[st.headers.length - 1]'(by omega), by simp⟩
    have hpt := htip p (by rw [List.getLast?_eq_getElem?]; exact hp)
    refine ⟨rescueBody ht op o w, rescueHeader net g p st.headers.length (rescueBody ht op o w),
      fun nonce => ⟨rfl, fun hpow => ⟨⟨st.headers ++
        [rescueHeader net g p st.headers.length (rescueBody ht op o w) nonce], u'⟩, ?_, h2⟩⟩⟩
    refine (ValidBlock.block_exact net st _ _).mpr ⟨_, u', rfl, by omega, ?_, ⟨rfl, rfl⟩, ?_, h1, rfl⟩
    · refine ⟨?_, ?_, ?_, Nat.le_refl (2 ^ 40), ?_, hpow⟩
      · intro q hq; rw [hp] at hq; cases hq; rfl
      · intro q hq; rw [hp] at hq; cases hq; exact Nat.le_of_lt hpt
      · show mtp11 _ < 2 ^ 40
        have hts' : timestampsValid (st.headers.map (·.timestamp.1.1)) = true := by
          rw [hh, List.map_map]; exact hts
        generalize hT : st.headers.map (·.timestamp.1.1) = T at hts' ⊢
        have hTl : T.length = st.headers.length := by rw [← hT]; simp
        have hle : mtp11 T ≤ T.getD (T.length - 1) 0 := by
          unfold mtp11
          exact timestamps_monotone T hts' _ _ (by omega) (by omega)
        have hlast : T.getD (T.length - 1) 0 = p.timestamp.1.1 := by
          rw [hTl, ← hT]; simp [List.getD, hp]
        omega
      · intro g' q hg' hq; rw [hg] at hg'; rw [hp] at hq; cases hg'; cases hq; rfl
    · rw [rescue_weight]; omega
  · right; exact ⟨bs, hb, h1⟩

/-! ## The parameter that can trap coins -/

theorem le_sum_of_mem {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- If a network charges more than a whole block for one signature of a scheme,
no valid block ever holds such a signature. Every coin locked to a key of that
scheme is stuck for good, and every locked statement still holds. -/
theorem heavy_scheme_traps {net : Network} {st st' : ChainState} {b : Block} {scheme : SchemeId}
    (hx : 2097152 < extraOf net scheme)
    (hv : validBlock net st (blockCodec.encode b) = some st') :
    ∀ t ∈ b.txs.1, ∀ w ∈ t.witness.1, w.scheme ≠ scheme := by
  intro t ht w hw hsc
  obtain ⟨b', _, he, _, _, _, hwt, _, _⟩ := (ValidBlock.block_exact net st _ st').mp hv
  obtain rfl := ValidBlock.encode_inj he
  have h1 := le_sum_of_mem (List.mem_map_of_mem (f := fun t : Transaction =>
    (transactionCodec.encode t).length +
      (t.witness.1.map fun w => match w.scheme with
        | .sha2_128s => net.extraSigWeight .slhDsaSha2_128s
        | .shake_128s => net.extraSigWeight .slhDsaShake_128s).sum +
      471 * ((outputsOf t.base).countP fun
        | .spendable _ => true
        | .burnData _ => false)) ht)
  have h2 := le_sum_of_mem (List.mem_map_of_mem (f := fun w : InputWitness => match w.scheme with
        | .sha2_128s => net.extraSigWeight .slhDsaSha2_128s
        | .shake_128s => net.extraSigWeight .slhDsaShake_128s) hw)
  have h3 : (match w.scheme with
        | .sha2_128s => net.extraSigWeight .slhDsaSha2_128s
        | .shake_128s => net.extraSigWeight .slhDsaShake_128s) = extraOf net scheme := by
    subst hsc; unfold extraOf; cases w.scheme <;> rfl
  have h4 := Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left _ _) hwt)
  have h5 := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) h4
  have h6 := Nat.le_trans (Nat.le_trans (Nat.le_of_eq h3.symm) h2) h5
  omega

/-! ## The block rule is the only one -/

/-- Any rule that meets the locked statement about blocks is the block rule. -/
theorem block_rule_unique {v : Network → ChainState → Bytes → Option ChainState}
    (h : ValidBlock.BlockExactFor v) : v = validBlock := by
  funext net st bytes
  exact Option.ext fun st' => (h net st bytes st').trans (ValidBlock.block_exact net st bytes st').symm

theorem genesis_rule_unique {v : Network → Bytes → Option ChainState}
    (h : ValidBlock.GenesisExactFor v) : v = validGenesis := by
  funext net bytes
  exact Option.ext fun st => (h net bytes st).trans (ValidBlock.genesis_exact net bytes st).symm

/-! ## The conditions can be met -/

section Witness
open ConsensusRules.Spend.Vectors

/-- The first 720 blocks of `matureChain`: `cbFirst`, then empty coinbases. -/
def waitedChain : List BlockTxs := (matureChain 721).take 720

/-- The coin that `cbFirst` creates. -/
def waitedOp : OutPoint := ⟨txid toyHash cbFirst.base, toU32 0⟩
def waitedCoin : UtxoEntry := ⟨coinA, 1, true⟩

/-- Every condition of `no_trap_body` holds at once on a real 720-block chain, for
a coinbase output that matures in the next block. -/
theorem no_trap_body_reached : ∃ u, connectChain rules toyEnv waitedChain = some u ∧
    lookup u waitedOp = some waitedCoin ∧
    waitedCoin.createHeight + 720 ≤ waitedChain.length + 1 ∧
    singleSigLockingDigest toyHash keyA.scheme keyA.pubkey = waitedCoin.output.lockingDigest ∧
    (amt 4000).1.1 ≤ waitedCoin.output.amount.1.1 ∧
    toyVerify keyA.scheme keyA.pubkey
      (rescueMessage toyEnv waitedOp waitedCoin (payTo keyB (amt 4000)) keyA.scheme)
      (toySign keyA.scheme keyA.pubkey
        (rescueMessage toyEnv waitedOp waitedCoin (payTo keyB (amt 4000)) keyA.scheme)) = true := by
  have h : ((connectChain rules toyEnv waitedChain).bind (lookup · waitedOp)) =
      some waitedCoin := by decide +kernel
  obtain ⟨u, hu, hl⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨u, hu, hl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Witness

end ConsensusRules.Promises
