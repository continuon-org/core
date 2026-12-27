import RulesAeneas.Read

/-!
The writers of `codec.rs` against the encoders of `CodecSpec.lean`.

Every writer has one theorem that says `Writes`: it appends the locked encoding of the value, as long
as the result fits in memory. The encoding of a type is the encodings of its fields one after the
other, and `Appends.then` joins two of them.
-/

open Aeneas Aeneas.Std Result
open core_types

namespace RulesAeneas

/-- `m` appends the bytes `x`, if there is room for them. -/
def Appends (m : alloc.vec.Vec Std.U8 → Result (alloc.vec.Vec Std.U8)) (x : WireCodec.Bytes) :
    Prop :=
  ∀ out, out.val.length + x.length ≤ Std.Usize.max → m out ⦃ o => bytes o.val = bytes out.val ++ x ⦄

/-- The writer `write` of `T` follows the encoder `c`. -/
def WritesAs {T α : Type} (write : T → alloc.vec.Vec Std.U8 → Result (alloc.vec.Vec Std.U8))
    (c : WireCodec.Codec α) (R : α → T → Prop) : Prop :=
  ∀ a v, R a v → Appends (write v) (c.encode a)

theorem Appends.then {m k : alloc.vec.Vec Std.U8 → Result (alloc.vec.Vec Std.U8)}
    {x y : WireCodec.Bytes} (hm : Appends m x) (hk : Appends k y) :
    Appends (fun out => Std.bind (m out) k) (x ++ y) := by
  intro out hl
  rw [List.length_append] at hl
  refine WP.spec_bind (hm out (by omega)) fun o ho => ?_
  have hlen : o.val.length = out.val.length + x.length := by
    rw [← bytes_length, ho, List.length_append, bytes_length]
  refine WP.spec_mono (hk o (by omega)) fun o' ho' => ?_
  rw [ho', ho, List.append_assoc]

theorem push_appends (b : Std.U8) (x : UInt8) (h : byte b = x) :
    Appends (fun out => alloc.vec.Vec.push out b) [x] := by
  intro out hl
  simp only [List.length_cons, List.length_nil] at hl
  step with alloc.vec.Vec.push_spec as ⟨o, ho⟩
  rw [ho]; simp [bytes, h]

theorem extend_appends (s : Slice Std.U8) (x : WireCodec.Bytes) (h : bytes s.val = x) :
    Appends (fun out => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) x := by
  subst h
  intro out hl
  rw [bytes_length] at hl
  show alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s ⦃ _ ⦄
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left hl]
  step with List.clone_spec (clone := core.clone.CloneU8.clone) (fun _ _ => rfl) as ⟨l, hl', _⟩
  simp [bytes, hl']

/-! ## Integers -/

theorem take_leBytes : ∀ (k m n : Nat), k ≤ m →
    (WireCodec.leBytes m n).take k = WireCodec.leBytes k n
  | 0, _, _, _ => rfl
  | k + 1, m + 1, n, h => by
    simp only [WireCodec.leBytes, List.take_succ_cons, take_leBytes k m _ (Nat.le_of_succ_le_succ h)]

theorem to_le (w : Nat) (hw : w % 8 = 0) (x : BitVec w) (l : List Std.U8)
    (hl : l = x.toLEBytes.map (@UScalar.mk UScalarTy.U8)) :
    bytes l = WireCodec.leBytes (w / 8) x.toNat := by
  have hm : l.map U8.bv = x.toLEBytes := by
    rw [hl, List.map_map]; exact List.map_id _
  have h := WireCodec.leBytes_leValue (bytes l)
  rw [← leVal_eq, ← fromLEBytes_toNat, hm, bytes_length] at h
  have hlen : l.length = w / 8 := by
    rw [hl, List.length_map, BitVec.toLEBytes_length]; omega
  rw [BitVec.fromLEBytes_toLEBytes hw, BitVec.toNat_cast, hlen] at h
  exact h.symm

theorem u32_to_le (x : Std.U32) :
    bytes (core.num.U32.to_le_bytes x).val = WireCodec.leBytes 4 x.val :=
  to_le 32 rfl x.bv _ (by simp [core.num.U32.to_le_bytes])

theorem u64_to_le (x : Std.U64) :
    bytes (core.num.U64.to_le_bytes x).val = WireCodec.leBytes 8 x.val :=
  to_le 64 rfl x.bv _ (by simp [core.num.U64.to_le_bytes])

theorem to_slice_val {N : Std.Usize} (a : Std.Array Std.U8 N) : a.to_slice.val = a.val := by simp

theorem u32_writes : WritesAs U32.Insts.Core_typesCodecWire.write WireCodec.u32Codec
    (fun a v => v.val = a.1) := by
  intro a v h
  unfold U32.Insts.Core_typesCodecWire.write
  simp only [lift, bind_ok]
  exact extend_appends _ _ (by rw [to_slice_val, u32_to_le, h]; rfl)

theorem u64_writes : WritesAs U64.Insts.Core_typesCodecWire.write WireCodec.u64Codec
    (fun a v => v.val = a.1) := by
  intro a v h
  unfold U64.Insts.Core_typesCodecWire.write
  simp only [lift, bind_ok]
  exact extend_appends _ _ (by rw [to_slice_val, u64_to_le, h]; rfl)

theorem u8_writes : WritesAs U8.Insts.Core_typesCodecWire.write WireCodec.byteCodec
    (fun a v => byte v = a) := by
  intro a v h
  unfold U8.Insts.Core_typesCodecWire.write
  exact push_appends v a h

theorem array_appends {N : Std.Usize} (v : Std.Array Std.U8 N) (x : WireCodec.Bytes)
    (h : bytes v.val = x) : Appends (ArrayU8N.Insts.Core_typesCodecWire.write v) x := by
  unfold ArrayU8N.Insts.Core_typesCodecWire.write
  simp only [lift, bind_ok]
  exact extend_appends _ _ (by rw [to_slice_val, h])

/-! ## Lists -/

theorem prefix_appends (v : Std.U64) (k : Std.Usize) (hk : k.val ≤ 8) :
    Appends (fun out => Std.bind (core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (core.num.U64.to_le_bytes v)
        { «end» := k }) fun s => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s)
      (WireCodec.leBytes k.val v.val) := by
  intro out hl
  unfold core.array.Array.index
  have hlen : (core.num.U64.to_le_bytes v).to_slice.val.length = 8 := by
    rw [to_slice_val, ← bytes_length, u64_to_le, WireCodec.leBytes_length]
  refine WP.spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _
    (by simp only [Slice.length, hlen]; exact hk)) ?_
  rintro s ⟨hs, _⟩
  refine extend_appends s _ ?_ out hl
  rw [hs, to_slice_val, ← take_leBytes _ 8 _ hk, ← u64_to_le]
  simp [bytes, List.slice]

theorem compact_size_writes : WritesAs codec.CompactSize.Insts.Core_typesCodecWire.write
    WireCodec.compactSizeCodec (fun a v => v.val = a.1) := by
  intro a v h
  unfold codec.CompactSize.Insts.Core_typesCodecWire.write
  simp only [lift, bind_ok]
  show Appends _ (WireCodec.compactSizeBytes a.1)
  rw [← h, WireCodec.compactSizeBytes]
  by_cases h1 : v < 253#u64
  · rw [ite_eq_left (by scalar_tac)]
    simp only [h1, ↓reduceIte]
    have hb := u64_to_le v
    obtain ⟨x, e, hx⟩ := returns (Array.index_usize_spec (core.num.U64.to_le_bytes v) 0#usize (by simp))
    simp only [e, bind_ok]
    refine push_appends x _ ?_
    rw [hx]
    have h0 := congrArg (fun l => l[0]?) hb
    simpa [bytes, WireCodec.leBytes] using h0
  rw [ite_eq_right (by scalar_tac)]
  simp only [h1, ↓reduceIte]
  by_cases h2 : v ≤ 65535#u64
  · rw [ite_eq_left (by scalar_tac)]
    simp only [h2, ↓reduceIte]
    exact (push_appends 253#u8 0xfd rfl).then (prefix_appends v 2#usize (by decide))
  rw [ite_eq_right (by scalar_tac)]
  simp only [h2, ↓reduceIte]
  by_cases h3 : v ≤ 4294967295#u64
  · rw [ite_eq_left (by scalar_tac)]
    simp only [h3, ↓reduceIte]
    exact (push_appends 254#u8 0xfe rfl).then (prefix_appends v 4#usize (by decide))
  rw [ite_eq_right (by scalar_tac)]
  simp only [h3, ↓reduceIte]
  exact (push_appends 255#u8 0xff rfl).then
    (extend_appends _ (WireCodec.leBytes 8 v.val) (by rw [to_slice_val, u64_to_le]))

theorem write_loop_spec {T α : Type} {inst : codec.Wire T} {c : WireCodec.Codec α}
    {R : α → T → Prop} (hW : WritesAs inst.write c R) (sl : Slice T) :
    ∀ (xs : List α) (i : Nat), List.Forall₂ R xs (sl.val.drop i) →
      Appends (codec.BoundedVec.Insts.Core_typesCodecWire.write_loop inst ⟨sl, i⟩)
        (WireCodec.listBytes c xs) := by
  intro xs
  induction xs with
  | nil =>
    intro i hf out hl
    have hd : sl.val.length ≤ i := by simpa using (List.forall₂_nil_left_iff.mp hf)
    unfold codec.BoundedVec.Insts.Core_typesCodecWire.write_loop
    rw [loop]
    have hb : codec.BoundedVec.Insts.Core_typesCodecWire.write_loop.body inst ⟨sl, i⟩ out
        ⦃ res => res = .done out ⦄ := by
      unfold codec.BoundedVec.Insts.Core_typesCodecWire.write_loop.body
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
    obtain ⟨hx, hxs⟩ := List.forall₂_cons.mp hf
    rw [WireCodec.listBytes, List.flatMap_cons, List.length_append] at hl
    unfold codec.BoundedVec.Insts.Core_typesCodecWire.write_loop
    rw [loop]
    have hb : codec.BoundedVec.Insts.Core_typesCodecWire.write_loop.body inst ⟨sl, i⟩ out
        ⦃ res => ∃ o, res = .cont (⟨sl, i + 1⟩, o) ∧ bytes o.val = bytes out.val ++ c.encode x ⦄ := by
      unfold codec.BoundedVec.Insts.Core_typesCodecWire.write_loop.body
      step with slice_next_spec as ⟨o, it, ho, hit⟩
      rw [ho, List.getElem?_eq_getElem hlt, hit hlt]
      simp only
      step with hW x _ hx out (by omega) as ⟨o1, ho1⟩
      exact ⟨o1, rfl, ho1⟩
    refine WP.spec_bind hb ?_
    rintro _ ⟨o, rfl, ho⟩
    have hlen := congrArg List.length ho
    rw [bytes_length, List.length_append, bytes_length] at hlen
    refine WP.spec_mono (ih (i + 1) hxs o (by rw [WireCodec.listBytes]; omega)) fun o' ho' => ?_
    rw [ho', ho, List.append_assoc]; rfl

theorem vec_writes {T α : Type} {inst : codec.Wire T} {c : WireCodec.Codec α}
    {R : α → T → Prop} (hW : WritesAs inst.write c R) (LO HI : Std.Usize) (lo hi : Nat) :
    WritesAs (codec.BoundedVec.Insts.Core_typesCodecWire.write (LO := LO) (HI := HI) inst)
      (WireCodec.vecCodec lo hi c) (fun l v => List.Forall₂ R l.1 v.val) := by
  intro a v h
  unfold codec.BoundedVec.Insts.Core_typesCodecWire.write codec.BoundedVec.as_slice
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [lift, bind_ok]
  refine Appends.then (x := WireCodec.compactSizeBytes a.1.length) ?_
    (write_loop_spec hW _ a.1 0 (by rw [deref_val, List.drop_zero]; exact h))
  have hv : (UScalar.cast .U64 v.len).val = a.1.length := by
    rw [cast_usize, h.length_eq]; simp
  exact compact_size_writes ⟨a.1.length, hv ▸ UScalar.hBounds _⟩ _ hv

theorem bytes_writes (LO HI : Std.Usize) (lo hi : Nat) :
    WritesAs (codec.BoundedVec.Insts.Core_typesCodecWire.write (LO := LO) (HI := HI)
        U8.Insts.Core_typesCodecWire)
      (WireCodec.vecCodec lo hi WireCodec.byteCodec) (fun l v => bytes v.val = l.1) := by
  intro a v h
  refine vec_writes u8_writes LO HI lo hi a v ?_
  show List.Forall₂ _ a.1 v.val
  rw [← h]
  exact List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ => rfl)

/-! ## Transactions -/

theorem out_point_writes : WritesAs codec.OutPoint.Insts.Core_typesCodecWire.write
    WireCodec.outPointCodec SameOutPoint := by
  intro a v h
  unfold codec.OutPoint.Insts.Core_typesCodecWire.write
  exact (array_appends _ _ h.txid).then (u32_writes _ _ h.vout)

theorem tx_in_writes : WritesAs codec.TxIn.Insts.Core_typesCodecWire.write
    WireCodec.txInCodec SameTxIn := by
  intro a v h
  unfold codec.TxIn.Insts.Core_typesCodecWire.write
  exact (out_point_writes _ _ h.prevout).then (u32_writes _ _ h.minAge)

theorem spendable_writes : WritesAs codec.Spendable.Insts.Core_typesCodecWire.write
    WireCodec.spendableCodec SameSpendable := by
  intro a v h
  unfold codec.Spendable.Insts.Core_typesCodecWire.write codec.Amount.Insts.Core_typesCodecWire.write
  exact (u64_writes _ _ h.amount).then (array_appends _ _ h.lockingDigest)

theorem burn_writes : WritesAs codec.Burn.Insts.Core_typesCodecWire.write
    WireCodec.burnCodec SameBurn := by
  intro a v h
  unfold codec.Burn.Insts.Core_typesCodecWire.write codec.BurnAmount.Insts.Core_typesCodecWire.write
  exact (u64_writes _ _ h.amount).then (bytes_writes _ _ _ _ _ _ h.payload)

theorem tx_out_writes : WritesAs codec.TxOut.Insts.Core_typesCodecWire.write
    WireCodec.txOutCodec SameTxOut := by
  intro a v h
  unfold codec.TxOut.Insts.Core_typesCodecWire.write
  cases a <;> cases v <;> simp only [SameTxOut] at h
  · exact (push_appends 0#u8 0x00 rfl).then (spendable_writes _ _ h)
  · exact (push_appends 1#u8 0x01 rfl).then (burn_writes _ _ h)

theorem base_tx_writes : WritesAs codec.BaseTx.Insts.Core_typesCodecWire.write
    WireCodec.baseTxCodec SameBaseTx := by
  intro a v h
  unfold codec.BaseTx.Insts.Core_typesCodecWire.write
  cases a <;> cases v <;> simp only [SameBaseTx] at h
  · exact (push_appends 0#u8 0x00 rfl).then ((u64_writes _ _ h.blockHeight).then
      ((bytes_writes _ _ _ _ _ _ h.minerTag).then (vec_writes tx_out_writes _ _ _ _ _ _ h.outputs)))
  · simp only [lift, bind_ok]
    exact (push_appends 1#u8 0x01 rfl).then ((extend_appends _ WireCodec.versionOne
      (by unfold codec.VERSION_ONE; rfl)).then ((u64_writes _ _ h.minSpendHeight).then
      ((vec_writes tx_in_writes _ _ _ _ _ _ h.inputs).then
        (vec_writes tx_out_writes _ _ _ _ _ _ h.outputs))))

theorem scheme_writes : WritesAs codec.SchemeId.Insts.Core_typesCodecWire.write
    WireCodec.schemeCodec SameScheme := by
  intro a v h
  unfold codec.SchemeId.Insts.Core_typesCodecWire.write codec.SchemeId.byte
  cases a <;> cases v <;> simp only [SameScheme] at h <;> simp only [bind_ok]
  · exact push_appends 1#u8 0x01 rfl
  · exact push_appends 2#u8 0x02 rfl

theorem witness_writes : WritesAs codec.InputWitness.Insts.Core_typesCodecWire.write
    WireCodec.inputWitnessCodec SameWitness := by
  intro a v h
  unfold codec.InputWitness.Insts.Core_typesCodecWire.write
  simp only [lift, bind_ok]
  exact (push_appends 0#u8 0x00 rfl).then ((scheme_writes _ _ h.scheme).then
    ((array_appends _ _ h.pubkey).then (extend_appends _ _ (by rw [to_slice_val, h.signature]; rfl))))

theorem tx_witness_writes : WritesAs (codec.BoundedVec.Insts.Core_typesCodecWire.write
      (LO := 0#usize) (HI := 1024#usize) codec.InputWitness.Insts.Core_typesCodecWire)
    WireCodec.txWitnessCodec (fun l v => List.Forall₂ SameWitness l.1 v.val) :=
  vec_writes witness_writes _ _ _ _

/-- `Wire::encode`. -/
theorem encode_spec {T α : Type} {inst : codec.Wire T} {c : WireCodec.Codec α} {R : α → T → Prop}
    (hW : WritesAs inst.write c R) {a : α} {v : T} (h : R a v)
    (hl : (c.encode a).length ≤ Std.Usize.max) :
    codec.Wire.encode.default inst v ⦃ o => bytes o.val = c.encode a ⦄ := by
  unfold codec.Wire.encode.default
  refine WP.spec_mono (hW a v h _ (by simpa using hl)) fun o ho => ?_
  rw [ho]; simp [bytes]

end RulesAeneas
