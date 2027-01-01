import RulesAeneas.Signing

/-! The weight of a block (`weight.rs`, and `measure` and `body_weight_valid` in `block.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow
open core_types
open ConsensusRules.ValidBlock (txMeasure weightScheme)

namespace RulesAeneas

/-- A loop over a slice. `inv i st` says what `st` holds after the first `i` elements. -/
theorem slice_loop {T σ : Type} {s : Slice T}
    {body : core.slice.iter.Iter T → σ → Result (ControlFlow (core.slice.iter.Iter T × σ) σ)}
    (inv : Nat → σ → Prop) {st : σ} (h0 : inv 0 st)
    (hdone : ∀ st, body ⟨s, s.val.length⟩ st ⦃ r => r = .done st ⦄)
    (hcont : ∀ i st, (hi : i < s.val.length) → inv i st → body ⟨s, i⟩ st ⦃ r =>
      ∃ st', r = .cont (⟨s, i + 1⟩, st') ∧ inv (i + 1) st' ⦄) :
    loop (fun (it, st) => body it st) (⟨s, 0⟩, st) ⦃ o => inv s.val.length o ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (p : core.slice.iter.Iter T × σ) => s.val.length - p.1.i)
    (inv := fun p => p.1.slice = s ∧ p.1.i ≤ s.val.length ∧ inv p.1.i p.2)
  · rintro ⟨⟨s', i⟩, st⟩ ⟨rfl, hi, hinv⟩
    simp only at *
    by_cases h : i < s'.val.length
    · refine WP.spec_mono (hcont i st h hinv) ?_
      rintro _ ⟨st', rfl, hst'⟩
      exact ⟨⟨rfl, h, hst'⟩, by simp only; omega⟩
    · obtain rfl : i = s'.val.length := by omega
      refine WP.spec_mono (hdone st) ?_
      rintro _ rfl
      exact hinv
  · exact ⟨rfl, Nat.zero_le _, h0⟩

/-- A loop over a slice that may stop early. `inv i st` says what `st` holds after the first `i`
elements, and `Q` what the loop returns. -/
theorem slice_try_loop {T σ ρ : Type} {s : Slice T}
    {f : core.slice.iter.Iter T × σ → Result (ControlFlow (core.slice.iter.Iter T × σ) ρ)}
    (inv : Nat → σ → Prop) {st : σ} (Q : ρ → Prop) (h0 : inv 0 st)
    (hdone : ∀ st, inv s.val.length st → f (⟨s, s.val.length⟩, st) ⦃ r => ∃ o, r = .done o ∧ Q o ⦄)
    (hstep : ∀ i st, (hi : i < s.val.length) → inv i st → f (⟨s, i⟩, st) ⦃ r =>
      (∃ st', r = .cont (⟨s, i + 1⟩, st') ∧ inv (i + 1) st') ∨ ∃ o, r = .done o ∧ Q o ⦄) :
    loop f (⟨s, 0⟩, st) ⦃ o => Q o ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun (p : core.slice.iter.Iter T × σ) => s.val.length - p.1.i)
    (inv := fun p => p.1.slice = s ∧ p.1.i ≤ s.val.length ∧ inv p.1.i p.2)
  · rintro ⟨⟨s', i⟩, st⟩ ⟨rfl, hi, hinv⟩
    simp only at *
    by_cases h : i < s'.val.length
    · refine WP.spec_mono (hstep i st h hinv) ?_
      rintro _ (⟨st', rfl, hst'⟩ | ⟨o, rfl, ho⟩)
      · exact ⟨⟨rfl, h, hst'⟩, by simp only; omega⟩
      · exact ho
    · obtain rfl : i = s'.val.length := by omega
      refine WP.spec_mono (hdone st hinv) ?_
      rintro _ ⟨o, rfl, ho⟩
      exact ho
  · exact ⟨rfl, Nat.zero_le _, h0⟩

/-! ## Sums that may not fit -/

/-- `o` is the number `n`, or `none` if that needs more than 64 bits. -/
def Sums (o : Option Std.U64) (n : Nat) : Prop :=
  o.map (·.val) = if n < 2 ^ 64 then some n else none

theorem sums_some {x : Std.U64} {n : Nat} (h : x.val = n) : Sums (some x) n := by
  have := x.hBounds
  simp only [UScalarTy.U64_numBits_eq] at this
  rw [Sums, ite_eq_left (by omega), Option.map_some, h]

theorem sums_checked_add (x y : Std.U64) : Sums (U64.checked_add x y) (x.val + y.val) := by
  have h := U64.checked_add_bv_spec x y
  split at h
  · rename_i z hz; rw [hz]; exact sums_some h.2.1
  · rename_i hz; rw [hz, Sums, ite_eq_right (by scalar_tac)]; rfl

theorem sums_cases {o : Option Std.U64} {n : Nat} (h : Sums o n) :
    (∃ x, o = some x ∧ x.val = n) ∨ o = none ∧ 2 ^ 64 ≤ n := by
  unfold Sums at h
  split at h
  · obtain ⟨x, hx, hv⟩ := Option.map_eq_some_iff.mp h; exact .inl ⟨x, hx, hv⟩
  · exact .inr ⟨Option.map_eq_none_iff.mp h, by omega⟩

theorem sums_none {n : Nat} (h : 2 ^ 64 ≤ n) : Sums none n := by
  rw [Sums, ite_eq_right (by omega)]; rfl

/-- A loop that adds up `g` and stops when a sum does not fit. -/
theorem sum_loop {T : Type} {s : Slice T}
    {body : core.slice.iter.Iter T → Std.U64 →
      Result (ControlFlow (core.slice.iter.Iter T × Std.U64) (Option Std.U64))}
    (g : List Nat) (hg : g.length = s.val.length) (start : Std.U64)
    (hdone : ∀ t, body ⟨s, s.val.length⟩ t ⦃ r => r = .done (some t) ⦄)
    (hstep : ∀ i t, (hi : i < g.length) → body ⟨s, i⟩ t ⦃ r => ∃ o, Sums o (t.val + g[i]) ∧
      r = match o with
        | none => .done none
        | some x => .cont (⟨s, i + 1⟩, x) ⦄) :
    loop (fun (it, t) => body it t) (⟨s, 0⟩, start) ⦃ o => Sums o (start.val + g.sum) ⦄ := by
  refine slice_try_loop (fun i (t : Std.U64) => t.val = start.val + (g.take i).sum) _ (by simp) ?_ ?_
  · intro t ht
    refine WP.spec_mono (hdone t) ?_
    rintro _ rfl
    rw [← hg, List.take_length] at ht
    exact ⟨_, rfl, sums_some ht⟩
  · intro i t hi ht
    have hig : i < g.length := by omega
    have hsum : (g.take (i + 1)).sum = (g.take i).sum + g[i] := by
      rw [List.take_succ_eq_append_getElem hig, List.sum_append]; simp
    refine WP.spec_mono (hstep i t hig) ?_
    rintro _ ⟨o, ho, rfl⟩
    rcases sums_cases ho with ⟨x, rfl, hx⟩ | ⟨rfl, hn⟩
    · exact .inl ⟨x, rfl, by omega⟩
    · refine .inr ⟨none, rfl, sums_none ?_⟩
      have := congrArg List.sum (List.take_append_drop (i + 1) g)
      rw [List.sum_append] at this
      omega

/-! ## The weight of what was measured -/

open ConsensusRules (Weight.SchemeId)

def rustScheme : weight.SchemeId → ConsensusRules.Weight.SchemeId
  | .SlhDsaSha2_128s => .slhDsaSha2_128s
  | .SlhDsaShake128s => .slhDsaShake_128s

structure SameMeasure (m : ConsensusRules.Weight.TxMeasure) (v : weight.TxMeasure) : Prop where
  wireBytes : v.wire_bytes.val = m.wireBytes
  schemes : v.schemes.val.map rustScheme = m.schemes
  spendables : v.spendables.val = m.spendables

theorem tx_weight_spec (e : weight.ExtraSigWeight) {m : ConsensusRules.Weight.TxMeasure}
    {v : weight.TxMeasure} (hv : SameMeasure m v) :
    weight.tx_weight e v ⦃ o => Sums o (ConsensusRules.Weight.txWeight (extraOf e) m) ⦄ := by
  have h471 : weight.S_OUT_WEIGHT.val = 471 := by unfold weight.S_OUT_WEIGHT; rfl
  have hmax : U64.rMax = 2 ^ 64 - 1 := rfl
  have hsum : ConsensusRules.Weight.txWeight (extraOf e) m = v.wire_bytes.val +
      471 * v.spendables.val + (v.schemes.val.map (extraOf e ∘ rustScheme)).sum := by
    rw [ConsensusRules.Weight.txWeight, ConsensusRules.Weight.S_OUT_WEIGHT, Nat.add_right_comm,
      ← hv.wireBytes, ← hv.spendables, ← hv.schemes, List.map_map]
  rw [hsum]
  unfold weight.tx_weight
  step as ⟨q, hq⟩
  split
  · rename_i h
    refine (WP.spec_ok _).mpr (sums_none ?_)
    have h : q.val < v.spendables.val := by scalar_tac
    rw [hq, h471, hmax] at h
    omega
  rename_i h
  have h : v.spendables.val ≤ q.val := by scalar_tac
  rw [hq, h471, hmax] at h
  step as ⟨outputs, ho⟩
  rw [h471] at ho
  simp only [lift, bind_ok]
  rcases sums_cases (sums_checked_add v.wire_bytes outputs) with ⟨x, hx, hxv⟩ | ⟨hx, hn⟩ <;> rw [hx]
  · unfold weight.tx_weight_loop
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
    simp only [bind_ok]
    rw [← ho, ← hxv, ← deref_val v.schemes]
    refine sum_loop (body := weight.tx_weight_loop.body e) _ (by simp) x ?_ ?_
    · intro t
      unfold weight.tx_weight_loop.body
      step with slice_next_spec as ⟨o, it, ho, _⟩
      rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
      exact (WP.spec_ok _).mpr rfl
    · intro i t hi
      have hi' : i < (alloc.vec.Vec.deref v.schemes).val.length := by simpa using hi
      unfold weight.tx_weight_loop.body weight.ExtraSigWeight.get
      step with slice_next_spec as ⟨o, it, ho, hit⟩
      rw [ho, List.getElem?_eq_getElem hi', hit hi']
      simp only
      refine WP.spec_bind (Pₘ := fun y : Std.U64 => y.val =
        extraOf e (rustScheme (alloc.vec.Vec.deref v.schemes).val[i])) ?_ ?_
      · cases (alloc.vec.Vec.deref v.schemes).val[i] <;> exact (WP.spec_ok _).mpr rfl
      intro y hy
      simp only [lift, bind_ok, List.getElem_map, Function.comp_apply, ← hy]
      have hs := sums_checked_add t y
      cases hc : U64.checked_add t y <;> rw [hc] at hs <;> exact (WP.spec_ok _).mpr ⟨_, hs, rfl⟩
  · exact (WP.spec_ok _).mpr (sums_none (by omega))

theorem framing_spec (s : Slice weight.TxMeasure) : weight.framing_bytes s ⦃ x => x.val =
    ConsensusRules.Weight.HEADER_BYTES + ConsensusRules.Weight.compactSizeBytes s.val.length ⦄ := by
  unfold weight.framing_bytes
  simp only [lift, bind_ok]
  refine WP.spec_bind (Pₘ := fun x : Std.U64 =>
    x.val = ConsensusRules.Weight.compactSizeBytes s.val.length) ?_ fun x hx => ?_
  · have hn : (UScalar.cast .U64 s.len : Std.U64).val = s.val.length := cast_usize _
    rw [← hn]
    generalize (UScalar.cast .U64 s.len : Std.U64) = n
    unfold weight.compact_size_bytes ConsensusRules.Weight.compactSizeBytes
    split_ifs <;> first | exact (WP.spec_ok _).mpr rfl | (exfalso; scalar_tac)
  · have : x.val ≤ 9 := by
      rw [hx, ConsensusRules.Weight.compactSizeBytes]; split_ifs <;> omega
    have h1 : weight.HEADER_BYTES.val = 144 := by unfold weight.HEADER_BYTES; rfl
    step as ⟨y, hy⟩
    rw [hy, h1, hx]; rfl

theorem block_weight_spec (e : weight.ExtraSigWeight) {ms : List ConsensusRules.Weight.TxMeasure}
    {s : Slice weight.TxMeasure} (hs : List.Forall₂ SameMeasure ms s.val) :
    weight.block_weight e s ⦃ o =>
      Sums o (ConsensusRules.Weight.blockWeight (extraOf e) ms) ⦄ := by
  have hl := hs.length_eq
  unfold weight.block_weight weight.block_weight_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  step with framing_spec as ⟨f, hf⟩
  rw [ConsensusRules.Weight.blockWeight, hl, ← hf]
  refine sum_loop (body := weight.block_weight_loop.body e) _ (by simpa using hl) f ?_ ?_
  · intro t
    unfold weight.block_weight_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    exact (WP.spec_ok _).mpr rfl
  · intro i t hi
    have hi : i < ms.length := by simpa using hi
    have hi' : i < s.val.length := by omega
    unfold weight.block_weight_loop.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi', hit hi']
    simp only [List.getElem_map]
    step with tx_weight_spec e (hs.get hi hi') as ⟨w, hw⟩
    change Sums w (ConsensusRules.Weight.txWeight (extraOf e) ms[i]) at hw
    rcases sums_cases hw with ⟨x, rfl, hx⟩ | ⟨rfl, hn⟩
    · simp only [lift, bind_ok, ← hx]
      have hs := sums_checked_add t x
      cases hc : U64.checked_add t x <;> rw [hc] at hs <;> exact (WP.spec_ok _).mpr ⟨_, hs, rfl⟩
    · exact (WP.spec_ok _).mpr ⟨none, sums_none (by omega), rfl⟩

theorem block_weight_valid_spec (e : weight.ExtraSigWeight)
    {ms : List ConsensusRules.Weight.TxMeasure} {s : Slice weight.TxMeasure}
    (hs : List.Forall₂ SameMeasure ms s.val) :
    weight.block_weight_valid e s ⦃ r =>
      r = ConsensusRules.Weight.weightValid (extraOf e) ms ⦄ := by
  have hw : weight.W_MAX.val = ConsensusRules.Weight.W_MAX := by unfold weight.W_MAX; rfl
  have hm : ConsensusRules.Weight.W_MAX < 2 ^ 64 := by decide
  unfold weight.block_weight_valid
  step with block_weight_spec e hs as ⟨o, ho⟩
  rw [ConsensusRules.Weight.weightValid, ← hw]
  rcases sums_cases ho with ⟨x, rfl, hx⟩ | ⟨rfl, hn⟩
  · refine (WP.spec_ok _).mpr ?_
    rw [← hx]; simp
  · refine (WP.spec_ok _).mpr ?_
    symm; rw [decide_eq_false_iff_not]; omega

/-! ## Measuring a transaction -/

theorem schemes_loop_spec {ws : List WireCodec.InputWitness} {s : Slice codec.InputWitness}
    (hs : List.Forall₂ SameWitness ws s.val) :
    block.measure_loop0 ⟨s, 0⟩ (alloc.vec.Vec.new weight.SchemeId) ⦃ o =>
      o.val.map rustScheme = ws.map fun w => weightScheme w.scheme ⦄ := by
  have hl := hs.length_eq
  have hmax : s.val.length ≤ Std.Usize.max := s.property
  unfold block.measure_loop0
  refine WP.spec_mono (slice_loop (fun i st => st.val.map rustScheme =
    (ws.take i).map fun w => weightScheme w.scheme) (by simp) ?_ ?_) ?_
  · intro st
    unfold block.measure_loop0.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    exact (WP.spec_ok _).mpr rfl
  · intro i st hi hst
    have hsl : st.val.length = i := by
      have := congrArg List.length hst
      simp at this; omega
    have hw : SameScheme ws[i].scheme s.val[i].scheme := (hs.get (by omega) hi).scheme
    unfold block.measure_loop0.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    rw [List.take_succ_eq_append_getElem (by omega), List.map_append, ← hst]
    cases h1 : ws[i].scheme <;> cases h2 : s.val[i].scheme <;> rw [h1, h2] at hw <;>
      first
      | exact hw.elim
      | (simp only
         step with alloc.vec.Vec.push_spec as ⟨st', hst'⟩
         refine ⟨st', rfl, ?_⟩
         rw [hst', List.map_append]; simp [h1, rustScheme, weightScheme])
  · intro o ho
    rw [ho, List.take_of_length_le (by omega)]

theorem spendables_loop_spec {os : List WireCodec.TxOut} {s : Slice codec.TxOut}
    (hs : List.Forall₂ SameTxOut os s.val) :
    block.measure_loop1 ⟨s, 0⟩ 0#u64 ⦃ o => o.val = os.countP (·.isSpendable) ⦄ := by
  have hl := hs.length_eq
  have hmax : s.val.length ≤ Std.Usize.max := s.property
  unfold block.measure_loop1
  refine WP.spec_mono (slice_loop (fun i st => st.val = (os.take i).countP (·.isSpendable))
    (by simp) ?_ ?_) ?_
  · intro st
    unfold block.measure_loop1.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    exact (WP.spec_ok _).mpr rfl
  · intro i st hi hst
    have hc : st.val ≤ i := by
      rw [hst]; exact Nat.le_trans List.countP_le_length (by simp)
    have hfit : st.val + 1 ≤ Std.U64.max := by
      have hn : (UScalar.cast .U64 s.len : Std.U64).val = s.val.length := cast_usize _
      scalar_tac
    have ht : SameTxOut os[i] s.val[i] := hs.get (by omega) hi
    unfold block.measure_loop1.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    rw [List.take_succ_eq_append_getElem (by omega), List.countP_append, ← hst]
    cases h1 : os[i] <;> cases h2 : s.val[i] <;> rw [h1, h2] at ht <;> try exact ht.elim
    · simp only
      step as ⟨st', hst'⟩
      exact ⟨st', rfl, by rw [hst']; simp [WireCodec.TxOut.isSpendable]⟩
    · refine (WP.spec_ok _).mpr ?_
      exact ⟨st, rfl, by simp [WireCodec.TxOut.isSpendable]⟩
  · intro o ho
    rw [ho, List.take_of_length_le (by omega)]

theorem measure_spec {t : WireCodec.Transaction} {v : codec.Transaction}
    (hv : SameTransaction t v) : block.measure v ⦃ m => SameMeasure (txMeasure t) m ⦄ := by
  have hlen := le_max (transaction_length_le t)
  unfold block.measure codec.Transaction.impl.witness codec.Transaction.impl.base
    codec.BoundedVec.as_slice codec.Coinbase.impl.outputs codec.BoundedVec.as_slice
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [lift, bind_ok]
  step with schemes_loop_spec (by rw [deref_val]; exact hv.witness) as ⟨ss, hss⟩
  refine WP.spec_bind (Pₘ := fun s : Slice codec.TxOut => ∃ os, List.Forall₂ SameTxOut os s.val ∧
    (txMeasure t).spendables = os.countP (·.isSpendable)) ?_ ?_
  · have hb := hv.base
    rw [txMeasure]
    cases h1 : t.base <;> cases h2 : v.base <;> rw [h1, h2] at hb <;>
      first
      | exact hb.elim
      | exact (WP.spec_ok _).mpr ⟨_, by rw [deref_val]; exact hb.outputs, rfl⟩
  rintro s ⟨os, hos, hsp⟩
  step with spendables_loop_spec hos as ⟨n, hn⟩
  step with encode_spec (inst := codec.Transaction.Insts.Core_typesCodecWire)
    transaction_writes hv hlen as ⟨e, he⟩
  refine ⟨?_, hss, by rw [hsp]; exact hn⟩
  show (UScalar.cast .U64 e.len : Std.U64).val = _
  rw [cast_usize, txMeasure, ← he, bytes_length]; simp

theorem body_weight_spec (e : weight.ExtraSigWeight) {ts : List WireCodec.Transaction}
    {s : Slice codec.Transaction} (hs : List.Forall₂ SameTransaction ts s.val) :
    block.body_weight_valid e s ⦃ r =>
      r = ConsensusRules.Weight.weightValid (extraOf e) (ts.map txMeasure) ⦄ := by
  have hl := hs.length_eq
  have hmax : s.val.length ≤ Std.Usize.max := s.property
  unfold block.body_weight_valid block.body_weight_valid_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  refine WP.spec_bind (slice_loop (fun i st =>
    List.Forall₂ SameMeasure ((ts.take i).map txMeasure) st.val) (by simp) ?_ ?_) ?_
  · intro st
    unfold block.body_weight_valid_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    exact (WP.spec_ok _).mpr rfl
  · intro i st hi hst
    have hsl : st.val.length = i := by
      have := hst.length_eq
      simp at this; omega
    unfold block.body_weight_valid_loop.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    step with measure_spec (hs.get (by omega) hi) as ⟨m, hm⟩
    step with alloc.vec.Vec.push_spec as ⟨st', hst'⟩
    refine ⟨st', rfl, ?_⟩
    rw [hst', List.take_succ_eq_append_getElem (by omega), List.map_append]
    exact List.rel_append hst (by simpa using hm)
  · intro o ho
    rw [List.take_of_length_le (by omega)] at ho
    exact block_weight_valid_spec e (by rw [deref_val]; exact ho)

end RulesAeneas
