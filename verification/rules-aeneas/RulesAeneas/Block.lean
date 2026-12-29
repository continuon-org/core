import RulesAeneas.Merkle
import RulesAeneas.Write

/-!
`read_block` of `block.rs`: the transaction identifiers and the two block commitments of `codec.rs`,
and the function that ties them together.
-/

open Aeneas Aeneas.Std Result
open core_types

namespace RulesAeneas

section
variable {H : Type} {inst : HashFn H} {h : H} {M : WireCodec.Bytes → WireCodec.Hash32}

/-! ## Identifiers -/

theorem txid_spec (hh : Hashes inst h (fun t s => (M (t :: s)).1)) {b : WireCodec.BaseTx}
    {v : codec.BaseTx} (hv : SameBaseTx b v)
    (hl : (WireCodec.baseTxCodec.encode b).length ≤ Std.Usize.max) :
    codec.txid inst h v ⦃ d => bytes d.val = (WireCodec.txid M b).1 ⦄ := by
  unfold codec.txid
  step with encode_spec (inst := codec.BaseTx.Insts.Core_typesCodecWire) base_tx_writes hv hl as ⟨e, he⟩
  refine WP.spec_mono (hh.step _ _) fun d hd => ?_
  rw [hd, deref_val, he]
  unfold codec.tag.TXID
  rfl

theorem witness_hash_spec (hh : Hashes inst h (fun t s => (M (t :: s)).1)) {w : WireCodec.TxWitness}
    {v : alloc.vec.Vec codec.InputWitness} (hv : List.Forall₂ SameWitness w.1 v.val)
    (hl : (WireCodec.txWitnessCodec.encode w).length ≤ Std.Usize.max) :
    codec.witness_hash inst h v ⦃ d => bytes d.val = (WireCodec.witnessHash M w).1 ⦄ := by
  unfold codec.witness_hash
  step with encode_spec (inst := codec.BoundedVec.Insts.Core_typesCodecWire 0#usize 1024#usize
    codec.InputWitness.Insts.Core_typesCodecWire) tx_witness_writes (a := w) hv hl as ⟨e, he⟩
  refine WP.spec_mono (hh.step _ _) fun d hd => ?_
  rw [hd, deref_val, he]
  unfold codec.tag.WITNESS_HASH
  rfl

theorem small_le_max {n : Nat} (hn : n ≤ 4096) : n ≤ Std.Usize.max := by scalar_tac

theorem wtxid_spec (hh : Hashes inst h (fun t s => (M (t :: s)).1)) {t : WireCodec.Transaction}
    {v : codec.Transaction} (hv : SameTransaction t v)
    (hl : (WireCodec.transactionCodec.encode t).length ≤ Std.Usize.max) :
    codec.wtxid inst h v ⦃ d => bytes d.val = (WireCodec.wtxid M t).1 ⦄ := by
  have he : WireCodec.transactionCodec.encode t =
    WireCodec.baseTxCodec.encode t.base ++ WireCodec.txWitnessCodec.encode t.witness := rfl
  rw [he, List.length_append] at hl
  unfold codec.wtxid
  step with txid_spec hh hv.base (by omega) as ⟨a, ha⟩
  simp only [lift, bind_ok]
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ (fun _ _ => rfl) as ⟨x, hx⟩
  step with witness_hash_spec hh hv.witness (by omega) as ⟨b, hb⟩
  have hx' : bytes x.val = (WireCodec.txid M t.base).1 := by
    rw [← ha, ← to_slice_val a, hx]; rfl
  step with extend_appends b.to_slice _ (by rw [to_slice_val, hb]) x (by
    rw [← bytes_length, hx', (WireCodec.txid M t.base).2, (WireCodec.witnessHash M t.witness).2]
    exact small_le_max (by decide)) as ⟨y, hy⟩
  refine WP.spec_mono (hh.step _ _) fun d hd => ?_
  rw [hd, deref_val, hy, hx']
  unfold codec.tag.WTXID
  rfl

/-! ## Commitments -/

theorem as_ref_reads : Reads (Array.Insts.CoreConvertAsRefSlice Std.U8 32#usize)
    (fun d : Digest32 => bytes d.val) := by
  intro l
  obtain ⟨s, e, hs⟩ := returns (Array.Insts.CoreConvertAsRefSlice.as_ref.spec l)
  exact ⟨s, e, by rw [hs]⟩

theorem counted_root_spec (hh : Hashes inst h (fun t s => (M (t :: s)).1)) (tag : Std.U8)
    {ids : Slice Digest32} {L : List WireCodec.Hash32} (hL : digests ids.val = L.map (·.1))
    (h0 : 1 ≤ L.length) (h1 : L.length ≤ WireCodec.MAX_BLOCK_TXS) :
    codec.counted_root inst h tag ids ⦃ o => ∃ d, o = .Ok d ∧ bytes d.val =
      (M (byte tag :: (WireCodec.leBytes 8 L.length ++ (WireCodec.domainRoot M L).1))).1 ⦄ := by
  have hlen : ids.val.length = L.length := by
    have := congrArg List.length hL
    simpa [digests] using this
  have hroot : (WireCodec.domainRoot M L).1 =
      DomainMerkle.root (fun t s => (M (t :: s)).1) (ids.val.map fun d => bytes d.val) := by
    rw [WireCodec.domain_root_stmt M L, ← hL]; rfl
  unfold codec.counted_root codec.MAX_BLOCK_TXS
  have hb : L.length ≤ 4096 := h1
  rw [ite_eq_right (by simp only [gt_iff_lt, not_lt]; scalar_tac)]
  step with padded_root_spec hh as_ref_reads ids as ⟨o, ho⟩
  rw [ite_eq_right (by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega)] at ho
  obtain ⟨r, rfl, hr⟩ := ho
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
  have hn : (UScalar.cast .U64 ids.len).val = L.length := by
    rw [cast_usize, ← hlen]; exact Slice.len_val ids
  step with encode_spec (inst := U64.Insts.Core_typesCodecWire) u64_writes
    (a := ⟨L.length, Nat.lt_of_le_of_lt hb (by decide)⟩) hn
    (by rw [show WireCodec.u64Codec.encode _ = WireCodec.leBytes 8 L.length from rfl,
      WireCodec.leBytes_length]; exact small_le_max (by decide)) as ⟨x, hx⟩
  have hx' : bytes x.val = WireCodec.leBytes 8 L.length := hx
  step with extend_appends r.to_slice _ (by rw [to_slice_val, hr, ← hroot]) x (by
    rw [← bytes_length, hx', WireCodec.leBytes_length, (WireCodec.domainRoot M L).2]
    exact small_le_max (by decide)) as ⟨y, hy⟩
  step with Hashes.step hh as ⟨d, hd⟩
  exact ⟨d, rfl, by rw [hd, deref_val, hy, hx']⟩

theorem tx_merkle_root_spec (hh : Hashes inst h (fun t s => (M (t :: s)).1)) {ids : Slice Digest32}
    (L : WireCodec.Vec WireCodec.Hash32 1 WireCodec.MAX_BLOCK_TXS)
    (hL : digests ids.val = L.1.map (·.1)) :
    codec.tx_merkle_root inst h ids ⦃ o =>
      ∃ d, o = .Ok d ∧ bytes d.val = (WireCodec.txMerkleRoot M L).1 ⦄ := by
  unfold codec.tx_merkle_root codec.tag.TX_ROOT
  exact counted_root_spec hh 3#u8 hL L.2.1 L.2.2

theorem witness_commitment_root_spec (hh : Hashes inst h (fun t s => (M (t :: s)).1))
    {ids : Slice Digest32} (L : WireCodec.Vec WireCodec.Hash32 1 WireCodec.MAX_BLOCK_TXS)
    (hL : digests ids.val = L.1.map (·.1)) :
    codec.witness_commitment_root inst h ids ⦃ o =>
      ∃ d, o = .Ok d ∧ bytes d.val = (WireCodec.witnessCommitmentRoot M L).1 ⦄ := by
  unfold codec.witness_commitment_root codec.tag.WITNESS_ROOT
  exact counted_root_spec hh 4#u8 hL L.2.1 L.2.2

/-! ## The block -/

theorem id_loop_spec (hh : Hashes inst h (fun t s => (M (t :: s)).1)) (sl : Slice codec.Transaction) :
    ∀ (xs : List WireCodec.Transaction) (i : Nat) (ts ws : alloc.vec.Vec Digest32),
      List.Forall₂ SameTransaction xs (sl.val.drop i) →
      (∀ t ∈ xs, (WireCodec.transactionCodec.encode t).length ≤ Std.Usize.max) →
      ts.val.length + xs.length ≤ 4096 → ws.val.length + xs.length ≤ 4096 →
      block.read_block_loop inst ⟨sl, i⟩ h ts ws ⦃ ts' ws' =>
        digests ts'.val = digests ts.val ++ (xs.map fun t => WireCodec.txid M t.base).map (·.1) ∧
        digests ws'.val = digests ws.val ++ (xs.map (WireCodec.wtxid M)).map (·.1) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro i ts ws hf _ _ _
    have hd : sl.val.length ≤ i := by simpa using (List.forall₂_nil_left_iff.mp hf)
    unfold block.read_block_loop
    rw [loop]
    have hb : block.read_block_loop.body inst h ⟨sl, i⟩ ts ws ⦃ res => res = .done (ts, ws) ⦄ := by
      unfold block.read_block_loop.body
      step with slice_next_spec as ⟨o, it, hx, _⟩
      rw [hx, List.getElem?_eq_none hd]
      exact (WP.spec_ok _).mpr rfl
    refine WP.spec_bind hb ?_
    rintro _ rfl
    exact (WP.spec_ok _).mpr (by simp)
  | cons x xs ih =>
    intro i ts ws hf hl ht hw
    simp only [List.length_cons] at ht hw
    have hlt : i < sl.val.length := by
      by_contra hc
      rw [List.drop_of_length_le (by omega)] at hf
      cases hf
    rw [List.drop_eq_getElem_cons hlt] at hf
    obtain ⟨hx, hxs⟩ := List.forall₂_cons.mp hf
    have hl1 := hl x (List.mem_cons_self ..)
    have hl2 : (WireCodec.baseTxCodec.encode x.base).length ≤ Std.Usize.max := by
      rw [show WireCodec.transactionCodec.encode x = WireCodec.baseTxCodec.encode x.base ++
        WireCodec.txWitnessCodec.encode x.witness from rfl, List.length_append] at hl1
      omega
    have htx := txid_spec hh hx.base hl2
    have hwtx := wtxid_spec hh hx hl1
    unfold block.read_block_loop
    rw [loop]
    have hb : block.read_block_loop.body inst h ⟨sl, i⟩ ts ws ⦃ res => ∃ ts' ws' a b,
        res = .cont (⟨sl, i + 1⟩, ts', ws') ∧ ts'.val = ts.val ++ [a] ∧ ws'.val = ws.val ++ [b] ∧
        bytes a.val = (WireCodec.txid M x.base).1 ∧ bytes b.val = (WireCodec.wtxid M x).1 ⦄ := by
      unfold block.read_block_loop.body codec.Transaction.impl.base
      step with slice_next_spec as ⟨o, it, ho, hit⟩
      rw [ho, List.getElem?_eq_getElem hlt, hit hlt]
      simp only
      refine WP.spec_bind htx fun a ha => ?_
      refine WP.spec_bind (alloc.vec.Vec.push_spec ts a (Nat.lt_of_lt_of_le (by omega)
        (small_le_max (Nat.le_refl _)))) fun ts' hts => ?_
      refine WP.spec_bind hwtx fun b hb => ?_
      refine WP.spec_bind (alloc.vec.Vec.push_spec ws b (Nat.lt_of_lt_of_le (by omega)
        (small_le_max (Nat.le_refl _)))) fun ws' hws => ?_
      exact (WP.spec_ok _).mpr ⟨ts', ws', a, b, rfl, hts, hws, ha, hb⟩
    refine WP.spec_bind hb ?_
    rintro _ ⟨ts', ws', a, b, rfl, hts, hws, ha, hb⟩
    refine WP.spec_mono (ih (i + 1) ts' ws' hxs (fun t m => hl t (List.mem_cons_of_mem _ m))
      (by rw [hts]; simp; omega) (by rw [hws]; simp; omega)) ?_
    rintro ⟨ts2, ws2⟩ ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1, hts]; simp [digests, ha]
    · rw [h2, hws]; simp [digests, hb]

theorem digest_eq_spec (a b : Digest32) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ x => x = true ↔ a = b ⦄ := by
  have e : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    unfold core.array.equality.PartialEqArray.eq core.slice.cmp.PartialEqSlice.eq
    simp only [to_slice_val, Array.length, Slice.length]
  rw [e]
  step with core.slice.cmp.PartialEqSlice.eq_homo_spec as ⟨x, hx⟩
  rw [hx]
  refine ⟨fun h => (Array.eq_iff _ _).mpr ?_, fun h => by rw [h]⟩
  rw [← to_slice_val a, ← to_slice_val b, h]

theorem listBytes_mem {α : Type} (c : WireCodec.Codec α) {x : α} {xs : List α} (hx : x ∈ xs) :
    (c.encode x).length ≤ (WireCodec.listBytes c xs).length := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [WireCodec.listBytes, List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · have := ih hm; rw [WireCodec.listBytes] at this; omega

@[step]
theorem read_block_spec (hh : Hashes inst h (fun t s => (M (t :: s)).1)) (s : Slice Std.U8) :
    block.read_block inst h s ⦃ o =>
      match WireCodec.blockCodec.decodeAll (bytes s.val) with
      | some b =>
        if s.val.length ≤ ConsensusRules.Weight.W_MAX ∧ b.rootsMatch M = true then
          ∃ v, o = .Ok v ∧ SameBlock b v
        else ∃ e, o = .Err e
      | none => ∃ e, o = .Err e ⦄ := by
  unfold block.read_block weight.W_MAX
  have hc : (UScalar.cast .U64 s.len).val = s.val.length := by
    rw [cast_usize]; exact Slice.len_val s
  simp only [lift, bind_ok]
  by_cases hl : (2097152 : Nat) < s.val.length
  · rw [ite_eq_left (by scalar_tac)]
    refine (WP.spec_ok _).mpr ?_
    cases WireCodec.blockCodec.decodeAll (bytes s.val) with
    | none => exact ⟨_, rfl⟩
    | some b =>
      simp only
      rw [ite_eq_right (fun hc => absurd hc.1 (by simp only [ConsensusRules.Weight.W_MAX]; omega))]
      exact ⟨_, rfl⟩
  rw [ite_eq_right (by scalar_tac)]
  step with block_decode_spec as ⟨x, hx⟩
  cases hd : WireCodec.blockCodec.decodeAll (bytes s.val) with
  | none =>
    rw [hd] at hx
    obtain ⟨e, rfl⟩ := hx
    exact (WP.spec_ok _).mpr ⟨_, rfl⟩
  | some b =>
    rw [hd] at hx
    obtain ⟨v, rfl, hv⟩ := hx
    simp only
    have henc := (WireCodec.bijection_stmt _ inferInstance _ _).mp hd
    have hall : ∀ t ∈ b.txs.1, (WireCodec.transactionCodec.encode t).length ≤ Std.Usize.max := by
      intro t ht
      have h1 := listBytes_mem WireCodec.transactionCodec ht
      have h2 := congrArg List.length henc
      rw [show WireCodec.blockCodec.encode b = WireCodec.headerCodec.encode b.header ++
        (WireCodec.compactSizeBytes b.txs.1.length ++
          WireCodec.listBytes WireCodec.transactionCodec b.txs.1) from rfl,
        List.length_append, List.length_append, bytes_length] at h2
      have h3 := s.property
      omega
    unfold codec.BoundedVec.as_slice
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
    simp only [bind_ok]
    have hloop := id_loop_spec hh (alloc.vec.Vec.deref v.txs) b.txs.1 0
      (alloc.vec.Vec.new Digest32) (alloc.vec.Vec.new Digest32)
      (by rw [deref_val, List.drop_zero]; exact hv.txs) hall
      (by have := b.txs.2.2; simpa [WireCodec.MAX_BLOCK_TXS] using this) (by have := b.txs.2.2; simpa [WireCodec.MAX_BLOCK_TXS] using this)
    refine WP.spec_bind hloop ?_
    rintro ⟨ts, ws⟩ ⟨hts, hws⟩
    step with tx_merkle_root_spec hh (b.txids M) (by
      rw [deref_val, hts]; simp [digests, WireCodec.Block.txids, WireCodec.Vec.map]) as ⟨o, d, ho, hdv⟩
    subst ho
    simp only
    step with digest_eq_spec as ⟨x, hx⟩
    have h1 : d = v.header.tx_merkle_root ↔
        b.header.txMerkleRoot = WireCodec.txMerkleRoot M (b.txids M) := by
      rw [Subtype.ext_iff, ← hv.header.txMerkleRoot, ← hdv]
      exact ⟨fun e => by rw [e], fun e => Std.Array.ext _ _ (bytes_inj e.symm)⟩
    by_cases hr : d = v.header.tx_merkle_root
    · rw [ite_eq_left (hx.mpr hr)]
      step with witness_commitment_root_spec hh (b.wtxids M) (by
        rw [deref_val, hws]; simp [digests, WireCodec.Block.wtxids, WireCodec.Vec.map]) as ⟨o, d', ho, hdv'⟩
      subst ho
      simp only
      step with digest_eq_spec as ⟨y, hy⟩
      have h2 : d' = v.header.witness_commitment_root ↔
          b.header.witnessCommitmentRoot = WireCodec.witnessCommitmentRoot M (b.wtxids M) := by
        rw [Subtype.ext_iff, ← hv.header.witnessCommitmentRoot, ← hdv']
        exact ⟨fun e => by rw [e], fun e => Std.Array.ext _ _ (bytes_inj e.symm)⟩
      by_cases hw : d' = v.header.witness_commitment_root
      · have hc : s.val.length ≤ ConsensusRules.Weight.W_MAX ∧
            WireCodec.Block.rootsMatch M b = true :=
          ⟨by simp only [ConsensusRules.Weight.W_MAX]; omega,
            by simp [WireCodec.Block.rootsMatch, h1.mp hr, h2.mp hw]⟩
        rw [ite_eq_left (hy.mpr hw)]
        simp only [ite_eq_left hc]
        exact (WP.spec_ok _).mpr ⟨v, rfl, hv⟩
      · have hc : ¬ (s.val.length ≤ ConsensusRules.Weight.W_MAX ∧
            WireCodec.Block.rootsMatch M b = true) := fun hc => hw (h2.mpr (by
          have := hc.2
          simp only [WireCodec.Block.rootsMatch, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.2))
        rw [ite_eq_right (mt hy.mp hw)]
        simp only [ite_eq_right hc]
        exact (WP.spec_ok _).mpr ⟨_, rfl⟩
    · have hc : ¬ (s.val.length ≤ ConsensusRules.Weight.W_MAX ∧
          WireCodec.Block.rootsMatch M b = true) := fun hc => hr (h1.mpr (by
        have := hc.2
        simp only [WireCodec.Block.rootsMatch, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1))
      rw [ite_eq_right (mt hx.mp hr)]
      simp only [ite_eq_right hc]
      exact (WP.spec_ok _).mpr ⟨_, rfl⟩

end

end RulesAeneas
