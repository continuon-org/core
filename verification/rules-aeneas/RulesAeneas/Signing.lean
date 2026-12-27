import RulesAeneas.Block

/-!
The rest of `codec.rs` and `merkle.rs`: writing a block, the identifiers of a header and of an
output's key, the digests and the preimage that a signature covers, and the Merkle proof check.
-/

open Aeneas Aeneas.Std Result ControlFlow
open core_types

namespace RulesAeneas

/-! ## Lengths

The encodings that are hashed always fit in memory, also with 32-bit addresses. -/

theorem wire_length_le (o : WireCodec.TxOut) : o.wireLength ≤ 90 := by
  cases o with
  | spendable _ => simp only [WireCodec.TxOut.wireLength]; omega
  | burnData b =>
    have h : b.payload.1.length ≤ 80 := b.payload.2.2
    simp only [WireCodec.TxOut.wireLength]; omega

theorem compact_size_length_le (n : Nat) : WireCodec.compactSizeLength n ≤ 9 := by
  unfold WireCodec.compactSizeLength; split_ifs <;> omega

theorem outputs_length_le {lo : Nat} (v : WireCodec.Vec WireCodec.TxOut lo WireCodec.MAX_TX_OUTPUTS) :
    (v.1.map WireCodec.TxOut.wireLength).sum ≤ 92160 := by
  have h : v.1.length ≤ 1024 := v.2.2
  have := List.sum_le_length_nsmul (v.1.map WireCodec.TxOut.wireLength) 90 (by
    intro x hx
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hx
    exact wire_length_le o)
  simp only [List.length_map, smul_eq_mul] at this
  omega

theorem base_tx_length_le (b : WireCodec.BaseTx) :
    (WireCodec.baseTxCodec.encode b).length ≤ 200000 := by
  obtain ⟨-, -, -, -, hc, hs, -⟩ := WireCodec.lengths_stmt
  cases b with
  | coinbase c =>
    have h := hc c
    have h1 : c.minerTag.1.length ≤ 100 := c.minerTag.2.2
    have h2 := compact_size_length_le c.outputs.1.length
    have h3 := outputs_length_le c.outputs
    change (WireCodec.baseTxCodec.encode (.coinbase c)).length = _ at h
    omega
  | spend s =>
    have h := hs s
    have h1 : s.inputs.1.length ≤ 1024 := s.inputs.2.2
    have h2 := compact_size_length_le s.inputs.1.length
    have h3 := compact_size_length_le s.outputs.1.length
    have h4 := outputs_length_le s.outputs
    change (WireCodec.baseTxCodec.encode (.spend s)).length = _ at h
    omega

theorem transaction_length_le (t : WireCodec.Transaction) :
    (WireCodec.transactionCodec.encode t).length ≤ 9000000 := by
  obtain ⟨-, -, -, -, -, -, -, hw, -⟩ := WireCodec.lengths_stmt
  have h := hw t.witness
  change (WireCodec.txWitnessCodec.encode t.witness).length = _ at h
  have h1 : t.witness.1.length ≤ 1024 := t.witness.2.2
  have h2 := compact_size_length_le t.witness.1.length
  have h3 := base_tx_length_le t.base
  rw [show WireCodec.transactionCodec.encode t = WireCodec.baseTxCodec.encode t.base ++
    WireCodec.txWitnessCodec.encode t.witness from rfl, List.length_append]
  omega

theorem le_max {n : Nat} (h : n ≤ 9000000) : n ≤ Std.Usize.max := by scalar_tac

/-! ## Writing a header and a block -/

theorem header_writes : WritesAs codec.BlockHeader.Insts.Core_typesCodecWire.write
    WireCodec.headerCodec SameHeader := by
  intro a v h
  unfold codec.BlockHeader.Insts.Core_typesCodecWire.write
    codec.Timestamp.Insts.Core_typesCodecWire.write codec.NBits.Insts.Core_typesCodecWire.write
  simp only [lift, bind_ok]
  have he : WireCodec.headerCodec.encode a = a.nonce.1 ++ (a.prevHash.1 ++ (a.txMerkleRoot.1 ++
      (a.witnessCommitmentRoot.1 ++ (WireCodec.u64Codec.encode a.timestamp.1 ++
        (WireCodec.u32Codec.encode a.nBits.1 ++ WireCodec.versionOne))))) := by
    rw [show WireCodec.headerCodec.encode a = (a.nonce.1 ++ (a.prevHash.1 ++ (a.txMerkleRoot.1 ++
      (a.witnessCommitmentRoot.1 ++ (WireCodec.u64Codec.encode a.timestamp.1 ++
        WireCodec.u32Codec.encode a.nBits.1))))) ++ WireCodec.versionOne from rfl]
    simp only [List.append_assoc]
  rw [he]
  exact (array_appends _ _ h.nonce).then ((array_appends _ _ h.prevHash).then
    ((array_appends _ _ h.txMerkleRoot).then ((array_appends _ _ h.witnessCommitmentRoot).then
      ((u64_writes _ _ h.timestamp).then ((u32_writes _ _ h.nBits).then
        (extend_appends _ _ version_one))))))

theorem transaction_writes : WritesAs codec.Transaction.Insts.Core_typesCodecWire.write
    WireCodec.transactionCodec SameTransaction := by
  intro a v h
  unfold codec.Transaction.Insts.Core_typesCodecWire.write
  exact (base_tx_writes _ _ h.base).then (tx_witness_writes _ _ h.witness)

theorem block_writes : WritesAs codec.Block.Insts.Core_typesCodecWire.write
    WireCodec.blockCodec SameBlock := by
  intro a v h
  unfold codec.Block.Insts.Core_typesCodecWire.write
  exact (header_writes _ _ h.header).then (vec_writes transaction_writes _ _ _ _ _ _ h.txs)

section
variable {H : Type} {inst : HashFn H} {h : H} {M : WireCodec.Bytes → WireCodec.Hash32}

/-! ## Identifiers -/

theorem block_id_spec (hh : TaggedHash inst h M) {x : WireCodec.BlockHeader} {v : codec.BlockHeader}
    (hv : SameHeader x v) :
    codec.block_id inst h v ⦃ d => bytes d.val = (WireCodec.blockId M x).1 ⦄ := by
  unfold codec.block_id
  step with encode_spec (inst := codec.BlockHeader.Insts.Core_typesCodecWire) header_writes hv
    (by rw [WireCodec.header_length]; exact le_max (by decide)) as ⟨e, he⟩
  refine WP.spec_mono (hh.step _ _) fun d hd => ?_
  rw [hd, deref_val, he]
  unfold codec.tag.BLOCK_ID
  rfl

theorem three_parts {buf buf1 buf2 buf3 a b c : List Std.U8} (hb : buf.length = 96)
    (ha : a.length = 32) (hb' : b.length = 32) (hc : c.length = 32) (h1 : buf1 = buf.setSlice! 0 a)
    (h2 : buf2 = buf1.setSlice! 32 b) (h3 : buf3 = buf2.setSlice! 64 c) : buf3 = a ++ b ++ c := by
  subst h1 h2 h3
  apply List.ext_getElem (by simp [ha, hb', hc, hb])
  intro i hi hi'
  have hi96 : i < 96 := by simpa [ha, hb', hc] using hi'
  rw [← getElem!_pos (List.setSlice! _ _ _)]
  rcases Nat.lt_or_ge i 64 with h | h
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ h, List.getElem_append_left (by simp [ha, hb']; omega)]
    rcases Nat.lt_or_ge i 32 with h' | h'
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ h',
        List.getElem!_setSlice!_middle _ _ _ _ ⟨Nat.zero_le _, by omega, by omega⟩,
        List.getElem_append_left (by omega), getElem!_pos a _ (by omega)]
      rfl
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨h', by omega, by simp; omega⟩,
        List.getElem_append_right (by omega), getElem!_pos b _ (by omega)]
      simp [ha]
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨h, by omega, by simp; omega⟩,
      List.getElem_append_right (by simp; omega), getElem!_pos c _ (by omega)]
    simp [ha, hb']

theorem pow_context_spec (hh : TaggedHash inst h M) {x : WireCodec.BlockHeader}
    {v : codec.BlockHeader} (hv : SameHeader x v) :
    codec.pow_context inst h v ⦃ d =>
      bytes d.val = (WireCodec.hashInput M (WireCodec.powContextOf x)).1 ⦄ := by
  unfold codec.pow_context
  step with encode_spec (inst := codec.BlockHeader.Insts.Core_typesCodecWire) header_writes hv
    (by rw [WireCodec.header_length]; exact le_max (by decide)) as ⟨e, he⟩
  have hl : e.val.length = 144 := by rw [← bytes_length, he, WireCodec.header_length]
  step as ⟨s, hs⟩
  refine WP.spec_mono (hh.step _ _) fun d hd => ?_
  rw [hd, hs, WireCodec.hashInput, WireCodec.powContext_bytes, ← he]
  unfold codec.tag.POW_CONTEXT
  simp [bytes, List.map_drop]
  rfl

theorem pow_outer_spec (hh : TaggedHash inst h M) {i n c : WireCodec.Hash32} {vi vn vc : Digest32}
    (hi : bytes vi.val = i.1) (hn : bytes vn.val = n.1) (hc : bytes vc.val = c.1) :
    codec.pow_outer inst h vi vn vc ⦃ d =>
      bytes d.val = (WireCodec.hashInput M (.powOuter i n c)).1 ⦄ := by
  unfold codec.pow_outer
  simp only [lift]
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, back1, hs3, hsl3, hback1⟩
  step as ⟨s5, hs5⟩
  step as ⟨s6, back2, hs6, hsl6, hback2⟩
  step as ⟨s8, hs8⟩
  have hbuf := three_parts (buf := (Array.repeat 96#usize 0#u8).val) (a := vi.val) (b := vn.val)
    (c := vc.val) (by simp) (by simp) (by simp) (by simp) (hback s2 |>.trans (by rw [hs2]; simp))
    (hback1 s5 |>.trans (by rw [hs5]; simp)) (hback2 s8 |>.trans (by rw [hs8]; simp))
  refine WP.spec_mono (hh.step _ _) fun d hd => ?_
  rw [hd, Array.val_to_slice, hbuf, bytes_append, bytes_append, hi, hn, hc]
  unfold codec.tag.POW_OUTER
  rfl

theorem pow_hash_spec {F : Type} {inst' : core.ops.function.Fn F (Slice Std.U8) Digest32} {b : F}
    {B : WireCodec.Bytes → WireCodec.Hash32} (hh : TaggedHash inst h M) (hb : PlainHash inst' b B)
    {x : WireCodec.BlockHeader} {v : codec.BlockHeader} (hv : SameHeader x v) :
    block.pow_hash inst inst' h b v ⦃ d => bytes d.val = (WireCodec.powHash M B x).1 ⦄ := by
  unfold block.pow_hash
  step with encode_spec (inst := codec.BlockHeader.Insts.Core_typesCodecWire) header_writes hv
    (by rw [WireCodec.header_length]; exact le_max (by decide)) as ⟨e, he⟩
  obtain ⟨d, hd, hd'⟩ := hb (alloc.vec.Vec.deref e)
  rw [hd]
  simp only [bind_ok]
  rw [deref_val, he] at hd'
  step with pow_context_spec hh hv as ⟨c, hc⟩
  exact pow_outer_spec hh hd' hv.nonce hc

theorem scheme_byte_spec {s : WireCodec.SchemeId} {v : codec.SchemeId} (hs : SameScheme s v) :
    codec.SchemeId.byte v ⦃ b => byte b = s.byte ⦄ := by
  unfold codec.SchemeId.byte
  cases s <;> cases v <;> simp only [SameScheme] at hs <;> exact (WP.spec_ok _).mpr rfl

theorem locking_digest_spec (hh : TaggedHash inst h M) {s : WireCodec.SchemeId} {v : codec.SchemeId}
    (hs : SameScheme s v) {k : WireCodec.FixedBytes 32} {key : Digest32} (hk : bytes key.val = k.1) :
    codec.single_sig_locking_digest inst h v key ⦃ d =>
      bytes d.val = (WireCodec.singleSigLockingDigest M s k).1 ⦄ := by
  unfold codec.single_sig_locking_digest
  step with scheme_byte_spec hs as ⟨b, hb⟩
  simp only [lift, bind_ok]
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ (fun _ _ => rfl) as ⟨x, hx⟩
  have hx' : bytes x.val = [0x00, s.byte] := by
    rw [← hb, show x.val = [0#u8, b] from (congrArg Slice.val hx).symm.trans (by simp)]; rfl
  step with extend_appends key.to_slice _ (by rw [to_slice_val, hk]) x (by
    rw [← bytes_length, hx', k.2]; exact small_le_max (n := 34) (by decide)) as ⟨y, hy⟩
  refine WP.spec_mono (hh.step _ _) fun d hd => ?_
  rw [hd, deref_val, hy, hx']
  unfold codec.tag.LOCKING_DIGEST
  rfl

/-! ## Commitments -/

/-- `counted_root` refuses an empty list and more than 4,096 identifiers. -/
theorem counted_root_error (hh : TaggedHash inst h M) (tag : Std.U8) {ids : Slice Digest32}
    (hn : ¬ (1 ≤ ids.val.length ∧ ids.val.length ≤ 4096)) :
    codec.counted_root inst h tag ids ⦃ o => ∃ e, o = .Err e ⦄ := by
  unfold codec.counted_root codec.MAX_BLOCK_TXS
  by_cases hb : 4096 < ids.val.length
  · rw [ite_eq_left (by simp only [gt_iff_lt]; scalar_tac)]
    exact (WP.spec_ok (core.result.Result.Err codec.CodecError.CountOutOfRange)).mpr ⟨_, rfl⟩
  rw [ite_eq_right (by simp only [gt_iff_lt, not_lt]; scalar_tac)]
  step with padded_root_spec hh as_ref_reads ids as ⟨o, ho⟩
  rw [ite_eq_left (Or.inl (by omega))] at ho
  subst ho
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
  exact WP.spec_mono (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    _ _ _ _ rfl) fun _ e => ⟨_, e⟩

theorem commitment_spec (hh : TaggedHash inst h M) (tag : Std.U8)
    (c : WireCodec.Vec WireCodec.Hash32 1 WireCodec.MAX_BLOCK_TXS → WireCodec.Hash32)
    (hc : ∀ L, c L = M (byte tag :: (WireCodec.leBytes 8 L.1.length ++ (WireCodec.domainRoot M L.1).1)))
    (ids : List WireCodec.Hash32) (v : Slice Digest32) (hv : digests v.val = ids.map (·.1)) :
    codec.counted_root inst h tag v ⦃ o =>
      if hl : 1 ≤ ids.length ∧ ids.length ≤ WireCodec.MAX_BLOCK_TXS then
        ∃ d, o = .Ok d ∧ bytes d.val = (c ⟨ids, hl⟩).1
      else ∃ e, o = .Err e ⦄ := by
  have hlen : v.val.length = ids.length := by
    have := congrArg List.length hv
    simpa [digests] using this
  by_cases hl : 1 ≤ ids.length ∧ ids.length ≤ WireCodec.MAX_BLOCK_TXS
  · simp only [dite_eq_left hl, hc]
    exact counted_root_spec hh tag hv hl.1 hl.2
  · simp only [dite_eq_right hl]
    exact counted_root_error hh tag (by rw [hlen]; exact hl)

/-! ## The digests of a `Spend` -/

theorem counted_loop_spec {E T F α : Type} {wire : codec.Wire T} {c : WireCodec.Codec α}
    {R : α → T → Prop} (hW : WritesAs wire.write c R) {fn : core.ops.function.Fn F E T} {field : F}
    (sl : Slice E) :
    ∀ (xs : List α) (i : Nat),
      List.Forall₂ (fun x e => ∃ t, fn.call field e = ok t ∧ R x t) xs (sl.val.drop i) →
      Appends (codec.counted_loop wire fn ⟨sl, i⟩ field) (WireCodec.listBytes c xs) := by
  intro xs
  induction xs with
  | nil =>
    intro i hf out hl
    have hd : sl.val.length ≤ i := by simpa using (List.forall₂_nil_left_iff.mp hf)
    unfold codec.counted_loop
    rw [loop]
    have hb : codec.counted_loop.body wire fn field ⟨sl, i⟩ out ⦃ res => res = .done out ⦄ := by
      unfold codec.counted_loop.body
      step with slice_next_spec as ⟨o, it, hx, _⟩
      rw [hx, List.getElem?_eq_none hd]
      exact (WP.spec_ok _).mpr rfl
    refine WP.spec_bind hb ?_
    rintro _ rfl
    exact (WP.spec_ok _).mpr (by simp [WireCodec.listBytes])
  | cons x xs ih =>
    intro i hf out hl
    have hlt : i < sl.val.length := by
      by_contra hc
      rw [List.drop_of_length_le (by omega)] at hf
      cases hf
    rw [List.drop_eq_getElem_cons hlt] at hf
    obtain ⟨⟨t, ht, hx⟩, hxs⟩ := List.forall₂_cons.mp hf
    rw [WireCodec.listBytes, List.flatMap_cons, List.length_append] at hl
    unfold codec.counted_loop
    rw [loop]
    have hb : codec.counted_loop.body wire fn field ⟨sl, i⟩ out
        ⦃ res => ∃ o, res = .cont (⟨sl, i + 1⟩, o) ∧ bytes o.val = bytes out.val ++ c.encode x ⦄ := by
      unfold codec.counted_loop.body
      step with slice_next_spec as ⟨o, it, ho, hit⟩
      rw [ho, List.getElem?_eq_getElem hlt, hit hlt]
      simp only [ht, bind_ok]
      step with hW x _ hx out (by omega) as ⟨o1, ho1⟩
      exact ⟨o1, rfl, ho1⟩
    refine WP.spec_bind hb ?_
    rintro _ ⟨o, rfl, ho⟩
    have hlen := congrArg List.length ho
    rw [bytes_length, List.length_append, bytes_length] at hlen
    refine WP.spec_mono (ih (i + 1) hxs o (by rw [WireCodec.listBytes]; omega)) fun o' ho' => ?_
    rw [ho', ho, List.append_assoc]; rfl

theorem counted_spec {E T F α : Type} {wire : codec.Wire T} {c : WireCodec.Codec α}
    {R : α → T → Prop} (hW : WritesAs wire.write c R) {fn : core.ops.function.Fn F E T} {field : F}
    {sl : Slice E} {xs : List α}
    (hf : List.Forall₂ (fun x e => ∃ t, fn.call field e = ok t ∧ R x t) xs sl.val)
    (hn : xs.length ≤ 1024) (hl : (WireCodec.listBytes c xs).length ≤ 200000) :
    codec.counted wire fn sl field ⦃ o => bytes o.val = WireCodec.countedBytes c xs ⦄ := by
  unfold codec.counted SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [lift, bind_ok]
  have hv : (UScalar.cast .U32 sl.len).val = xs.length := by
    have : sl.len.val = xs.length := by rw [Slice.len_val, hf.length_eq]
    rw [UScalar.cast_val_eq, this]
    exact Nat.mod_eq_of_lt (by simp; omega)
  step with encode_spec (inst := U32.Insts.Core_typesCodecWire) u32_writes
    (a := ⟨xs.length, by omega⟩) hv (by
      rw [show WireCodec.u32Codec.encode _ = WireCodec.leBytes 4 xs.length from rfl,
        WireCodec.leBytes_length]; exact small_le_max (by decide)) as ⟨o, ho⟩
  have ho' : bytes o.val = WireCodec.leBytes 4 xs.length := ho
  have hlen := congrArg List.length ho'
  rw [bytes_length, WireCodec.leBytes_length] at hlen
  refine WP.spec_mono (counted_loop_spec hW sl xs 0 (by rw [List.drop_zero]; exact hf) o
    (le_max (by omega))) fun y hy => ?_
  rw [hy, ho']; rfl

/-- A clone of an output is the same output. -/
theorem tx_out_clone (v : codec.TxOut) : codec.TxOut.Insts.CoreCloneClone.clone v = ok v := by
  cases v with
  | Spendable o =>
    unfold codec.TxOut.Insts.CoreCloneClone.clone codec.Spendable.Insts.CoreCloneClone.clone
    simp only [bind_ok]
  | BurnData b =>
    obtain ⟨s, hs, e⟩ := returns (Slice.clone_spec (clone := core.clone.CloneU8.clone)
      (s := b.payload.slice) fun _ _ => rfl)
    subst e
    unfold codec.TxOut.Insts.CoreCloneClone.clone codec.Burn.Insts.CoreCloneClone.clone
      codec.BurnAmount.Insts.CoreCloneClone.clone codec.BoundedVec.Insts.CoreCloneClone.clone
      alloc.vec.CloneVec.clone
    simp only [hs, bind_ok, bind_tc_ok]

theorem list_bytes_length_le {α : Type} (c : WireCodec.Codec α) {k : Nat}
    (hc : ∀ x, (c.encode x).length ≤ k) (xs : List α) (hn : xs.length ≤ 1024) :
    (WireCodec.listBytes c xs).length ≤ k * 1024 := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left k hn)
  clear hn
  induction xs with
  | nil => simp [WireCodec.listBytes]
  | cons x xs ih =>
    rw [WireCodec.listBytes, List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := hc x
    rw [WireCodec.listBytes] at ih
    omega

theorem amount_writes : WritesAs codec.Amount.Insts.Core_typesCodecWire.write
    WireCodec.amountCodec (fun a v => v.val = a.1.1) := by
  intro a v h
  unfold codec.Amount.Insts.Core_typesCodecWire.write
  exact u64_writes _ _ h

theorem hash_writes : WritesAs (ArrayU8N.Insts.Core_typesCodecWire 32#usize).write
    WireCodec.hashCodec (fun a v => bytes v.val = a.1) :=
  fun _ _ h => array_appends _ _ h

theorem spend_digests_spec (hh : TaggedHash inst h M) {s : WireCodec.Spend} {v : codec.Spend}
    {spent : List WireCodec.Spendable} {w : Slice codec.Spendable} (hs : SameSpend s v)
    (hw : List.Forall₂ SameSpendable spent w.val) :
    codec.SpendDigests.compute inst h v w ⦃ o =>
      if hl : spent.length = s.inputs.1.length then
        ∃ d, o = .Ok d ∧ SameDigests (WireCodec.spendDigests M s ⟨spent, hl⟩) d
      else ∃ e, o = .Err e ⦄ := by
  unfold codec.SpendDigests.compute codec.BoundedVec.as_slice
  simp only [bind_ok]
  have hi : s.inputs.1.length ≤ 1024 := s.inputs.2.2
  have ho : s.outputs.1.length ≤ 1024 := s.outputs.2.2
  have hvi : (alloc.vec.Vec.deref v.inputs).len.val = s.inputs.1.length := by
    rw [Slice.len_val, hs.inputs.length_eq, ← deref_val]
  have hvw : w.len.val = spent.length := by rw [Slice.len_val, hw.length_eq]
  by_cases hl : spent.length = s.inputs.1.length
  · have hn : spent.length ≤ 1024 := hl ▸ hi
    rw [ite_eq_right (by simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by omega))]
    simp only [dite_eq_left hl]
    refine WP.spec_bind (counted_spec out_point_writes (xs := s.inputs.1.map WireCodec.TxIn.prevout)
      (by
        rw [deref_val]
        exact List.forall₂_map_left_iff.mpr (hs.inputs.imp fun _ _ h => ⟨_, rfl, h.prevout⟩))
      (by simpa using hi) ((list_bytes_length_le (k := 36) _ (fun x => ?_) _ (by simpa using hi)).trans
        (by decide))) fun b1 h1 => ?_
    · change (x.txid.1 ++ WireCodec.leBytes 4 x.vout.1).length ≤ 36
      rw [List.length_append, WireCodec.leBytes_length, x.txid.2]
    refine WP.spec_bind (hh.step _ _) fun d1 g1 => ?_
    refine WP.spec_bind (counted_spec amount_writes (xs := spent.map WireCodec.Spendable.amount)
      (List.forall₂_map_left_iff.mpr (hw.imp fun _ _ h => ⟨_, rfl, h.amount⟩))
      (by simpa using hn) ((list_bytes_length_le (k := 8) _ (fun x => ?_) _ (by simpa using hn)).trans
        (by decide))) fun b2 h2 => ?_
    · exact (WireCodec.leBytes_length 8 _).le
    refine WP.spec_bind (hh.step _ _) fun d2 g2 => ?_
    refine WP.spec_bind (counted_spec hash_writes (xs := spent.map WireCodec.Spendable.lockingDigest)
      (List.forall₂_map_left_iff.mpr (hw.imp fun _ _ h => ⟨_, rfl, h.lockingDigest⟩))
      (by simpa using hn) ((list_bytes_length_le (k := 32) _ (fun x => ?_) _ (by simpa using hn)).trans
        (by decide))) fun b3 h3 => ?_
    · exact x.2.le
    refine WP.spec_bind (hh.step _ _) fun d3 g3 => ?_
    refine WP.spec_bind (counted_spec u32_writes (xs := s.inputs.1.map WireCodec.TxIn.minAge)
      (by
        rw [deref_val]
        exact List.forall₂_map_left_iff.mpr (hs.inputs.imp fun _ _ h => ⟨_, rfl, h.minAge⟩))
      (by simpa using hi) ((list_bytes_length_le (k := 4) _ (fun x => ?_) _ (by simpa using hi)).trans
        (by decide))) fun b4 h4 => ?_
    · exact (WireCodec.leBytes_length 4 _).le
    refine WP.spec_bind (hh.step _ _) fun d4 g4 => ?_
    refine WP.spec_bind (counted_spec tx_out_writes (xs := s.outputs.1)
      (by rw [deref_val]; exact hs.outputs.imp fun _ e h => ⟨e, tx_out_clone e, h⟩)
      ho ((list_bytes_length_le (k := 90) _ (fun x => ?_) _ ho).trans (by decide))) fun b5 h5 => ?_
    · rw [WireCodec.txOut_length]; exact wire_length_le x
    refine WP.spec_bind (hh.step _ _) fun d5 g5 => ?_
    refine (WP.spec_ok _).mpr ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g1, deref_val, h1]; unfold codec.tag.PREVOUTS; rfl
    · rw [g2, deref_val, h2]; unfold codec.tag.AMOUNTS; rfl
    · rw [g3, deref_val, h3]; unfold codec.tag.LOCKING_DIGESTS; rfl
    · rw [g4, deref_val, h4]; unfold codec.tag.INPUT_AGES; rfl
    · rw [g5, deref_val, h5]; unfold codec.tag.OUTPUTS; rfl
  · rw [ite_eq_left (by
      simp only [bne_iff_ne, ne_eq]; intro e; exact hl (by rw [← hvw, e, hvi]))]
    simp only [dite_eq_right hl]
    exact (WP.spec_ok _).mpr ⟨_, rfl⟩

theorem digests_writes : WritesAs codec.SpendDigests.Insts.Core_typesCodecWire.write
    WireCodec.spendDigestsCodec SameDigests := by
  intro a v h
  unfold codec.SpendDigests.Insts.Core_typesCodecWire.write
  exact (array_appends _ _ h.prevouts).then ((array_appends _ _ h.amounts).then
    ((array_appends _ _ h.lockingDigests).then ((array_appends _ _ h.inputAges).then
      (array_appends _ _ h.outputs))))

theorem preimage_writes : WritesAs codec.SighashPreimage.Insts.Core_typesCodecWire.write
    WireCodec.sighashCodec SamePreimage := by
  intro a v h
  unfold codec.SighashPreimage.Insts.Core_typesCodecWire.write
  simp only [lift, bind_ok]
  exact (push_appends codec.tag.SIGHASH 0x20 (by unfold codec.tag.SIGHASH; rfl)).then
    ((array_appends _ _ h.genesisId).then ((extend_appends _ _ version_one).then
      ((u64_writes _ _ h.minSpendHeight).then ((digests_writes _ _ h.digests).then
        ((u64_writes _ _ h.totalInputAtoms).then ((u64_writes _ _ h.feeAtoms).then
          ((u32_writes _ _ h.inputIndex).then ((scheme_writes _ _ h.scheme).then
            (extend_appends _ [0x00, 0x00] rfl)))))))))

theorem message_spec (hh : TaggedHash inst h M) {x : WireCodec.SighashPreimage}
    {v : codec.SighashPreimage} (hv : SamePreimage x v) :
    codec.SighashPreimage.message inst v h ⦃ d =>
      bytes d.val = (WireCodec.hashInput M (.sighash x)).1 ⦄ := by
  unfold codec.SighashPreimage.message
  have hl := WireCodec.lengths_stmt.2.2.2.2.2.2.2.2 x
  change (WireCodec.sighashCodec.encode x).length = 228 at hl
  step with encode_spec (inst := codec.SighashPreimage.Insts.Core_typesCodecWire) preimage_writes hv
    (by rw [hl]; exact small_le_max (by decide)) as ⟨e, he⟩
  have hlen : e.val.length = 228 := by rw [← bytes_length, he, hl]
  step as ⟨s, hs⟩
  refine WP.spec_mono (hh.step _ _) fun d hd => ?_
  have h20 : WireCodec.sighashCodec.encode x =
    0x20 :: (WireCodec.sighashCodec.encode x).drop 1 := rfl
  have hb : bytes s.val = (WireCodec.sighashCodec.encode x).drop 1 := by
    rw [hs, ← he]; simp [bytes]
  rw [hd, hb]
  unfold codec.tag.SIGHASH
  exact congrArg (fun l => (M l).1) h20.symm

end

/-! ## The Merkle proof check -/

section
variable {H : Type} {inst : HashFn H} {h : H} {M : UInt8 → List UInt8 → List UInt8}

theorem proof_loop_spec (hh : Hashes inst h M) (sl : Slice Digest32) :
    ∀ (xs : List Digest32) (i : Nat) (cur : Digest32) (idx : Std.U64), sl.val.drop i = xs →
      merkle.verify_domain_merkle_proof_loop inst ⟨sl, i⟩ h cur idx ⦃ d =>
        bytes d.val = DomainMerkle.foldProof M (bytes cur.val) idx.val (digests xs) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro i cur idx hd
    have hd : sl.val.length ≤ i := List.drop_eq_nil_iff.mp hd
    unfold merkle.verify_domain_merkle_proof_loop
    rw [loop]
    have hb : merkle.verify_domain_merkle_proof_loop.body inst h ⟨sl, i⟩ cur idx
        ⦃ res => res = .done cur ⦄ := by
      unfold merkle.verify_domain_merkle_proof_loop.body
      step with slice_next_spec as ⟨o, it, hx, _⟩
      rw [hx, List.getElem?_eq_none hd]
      exact (WP.spec_ok _).mpr rfl
    refine WP.spec_bind hb ?_
    rintro _ rfl
    exact (WP.spec_ok _).mpr rfl
  | cons x xs ih =>
    intro i cur idx hd
    have hlt : i < sl.val.length := by
      by_contra hc
      rw [List.drop_of_length_le (by omega)] at hd
      cases hd
    rw [List.drop_eq_getElem_cons hlt] at hd
    obtain ⟨hx, hxs⟩ := List.cons.inj hd
    unfold merkle.verify_domain_merkle_proof_loop
    rw [loop]
    have hb : merkle.verify_domain_merkle_proof_loop.body inst h ⟨sl, i⟩ cur idx
        ⦃ res => ∃ c j, res = .cont (⟨sl, i + 1⟩, c, j) ∧ j.val = idx.val / 2 ∧
          bytes c.val = DomainMerkle.combine M (bytes cur.val) (bytes x.val) idx.val ⦄ := by
      unfold merkle.verify_domain_merkle_proof_loop.body
      step with slice_next_spec as ⟨o, it, ho, hit⟩
      rw [ho, List.getElem?_eq_getElem hlt, hit hlt, hx]
      simp only [lift, bind_ok]
      have hand : (idx &&& 1#u64) = 0#u64 ↔ idx.val % 2 = 0 := by
        rw [← Nat.and_one_is_mod]
        exact ⟨fun e => by simpa using congrArg UScalar.val e,
          fun e => UScalar.eq_of_val_eq (by simpa using e)⟩
      unfold DomainMerkle.combine
      by_cases he : idx.val % 2 = 0
      · rw [ite_eq_left (hand.mpr he), ite_eq_left he]
        refine WP.spec_bind (node_spec hh _ _) fun c hc => ?_
        step as ⟨j, hj, _⟩
        exact ⟨c, j, rfl, by rw [hj, Nat.shiftRight_eq_div_pow], hc⟩
      · rw [ite_eq_right (mt hand.mp he), ite_eq_right he]
        refine WP.spec_bind (node_spec hh _ _) fun c hc => ?_
        step as ⟨j, hj, _⟩
        exact ⟨c, j, rfl, by rw [hj, Nat.shiftRight_eq_div_pow], hc⟩
    refine WP.spec_bind hb ?_
    rintro _ ⟨c, j, rfl, hj, hc⟩
    refine WP.spec_mono (ih (i + 1) c j hxs) fun d hdv => ?_
    rw [hdv, hj, hc]; rfl

theorem verify_proof_spec (hh : Hashes inst h M) (leaf : Slice Std.U8) (index count : Std.U64)
    (proof : Slice Digest32) (root : Digest32) :
    merkle.verify_domain_merkle_proof inst h leaf index count proof root ⦃ b =>
      b = DomainMerkle.verify M (bytes leaf.val) index.val count.val (digests proof.val)
        (bytes root.val) ⦄ := by
  have h32 : ∀ d ∈ digests proof.val, d.length = 32 := by
    intro d hd
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hd
    rw [bytes_length]; simp
  unfold merkle.verify_domain_merkle_proof DomainMerkle.verify
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  refine WP.spec_bind (depth_spec count) fun o ho => ?_
  by_cases h0 : count.val = 0
  · rw [ite_eq_left h0] at ho
    subst ho
    exact (WP.spec_ok _).mpr (by simp [h0])
  rw [ite_eq_right h0] at ho
  obtain ⟨depth, rfl, hdep⟩ := ho
  simp only
  by_cases hi : index.val < count.val
  swap
  · rw [ite_eq_left (by scalar_tac)]
    exact (WP.spec_ok _).mpr (by simp [hi])
  rw [ite_eq_right (by scalar_tac)]
  have hlen : (digests proof.val).length = proof.len.val := by
    rw [Slice.len_val]; simp [digests]
  by_cases hd : proof.len = depth
  swap
  · rw [ite_eq_left (by simp only [bne_iff_ne, ne_eq]; exact hd)]
    refine (WP.spec_ok _).mpr ?_
    have : ¬ (digests proof.val).length = DomainMerkle.depth count.val := by
      rw [hlen, ← hdep]; exact fun e => hd (UScalar.eq_of_val_eq e)
    simp [this]
  rw [ite_eq_right (by simp only [bne_iff_ne, ne_eq, not_not]; exact hd)]
  refine WP.spec_bind (hh.step _ _) fun cur hcur => ?_
  simp only [bind_ok]
  refine WP.spec_bind (proof_loop_spec hh proof proof.val 0 cur index List.drop_zero) fun c hc => ?_
  refine WP.spec_mono (digest_eq_spec c root) fun b hb => ?_
  have hleaf : bytes cur.val = DomainMerkle.leafDigest M (bytes leaf.val) := by
    rw [hcur]; unfold merkle.LEAF_DOMAIN_TAG; rfl
  rw [hleaf] at hc
  rw [Bool.eq_iff_iff, hb, decide_eq_true_eq, ← hc]
  exact ⟨fun e => ⟨hi, by rw [hlen, hd, hdep], h32, by rw [e]⟩,
    fun e => Std.Array.ext _ _ (bytes_inj e.2.2.2)⟩

end

end RulesAeneas
