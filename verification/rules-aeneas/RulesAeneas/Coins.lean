import RulesAeneas.Weight
import RulesAeneas.Emission
import ConsensusRules.SpendProofs

/-! Sums over outputs, and what a transaction takes from the set of coins and adds to it (`spend.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow
open core_types

namespace RulesAeneas

open ConsensusRules.Spend (UtxoEntry Utxo lookup createdFrom coinbaseWait removeSpent resolve ageOk toU32 toU64
  totalOut totalIn outAtoms burnCount allFresh)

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

/-! ## Sums -/

theorem cast_u128 (x : Std.U64) : (UScalar.cast .U128 x : Std.U128).val = x.val := by
  have := x.hBounds
  scalar_tac

theorem amount_le (a : WireCodec.Amount) : a.1.1 ≤ WireCodec.MAX_SUPPLY_ATOMS :=
  (of_decide_eq_true a.2).2

theorem burn_le (a : WireCodec.BurnAmount) : a.1.1 ≤ WireCodec.MAX_SUPPLY_ATOMS :=
  of_decide_eq_true a.2

theorem out_atoms_spec {o : WireCodec.TxOut} {v : codec.TxOut} (ht : SameTxOut o v) :
    spend.out_atoms v ⦃ x => x.val = outAtoms o ∧ x.val ≤ 2 ^ 63 ⦄ := by
  have hc : WireCodec.MAX_SUPPLY_ATOMS ≤ 2 ^ 63 := by decide
  unfold spend.out_atoms
  cases o <;> cases v <;>
    first
    | exact ht.elim
    | (have ha := ht.amount
       simp only [codec.Amount.get, codec.BurnAmount.get, bind_ok]
       refine (WP.spec_ok _).mpr ?_
       rw [cast_u128, ha]
       refine ⟨rfl, Nat.le_trans ?_ hc⟩
       first | exact amount_le _ | exact burn_le _)

theorem total_out_spec {os : List WireCodec.TxOut} {s : Slice codec.TxOut}
    (hs : List.Forall₂ SameTxOut os s.val) :
    spend.total_out s ⦃ x => x.val = totalOut os ⦄ := by
  have hl := hs.length_eq
  have hmax : s.val.length ≤ 2 ^ 64 := by
    have := s.property; have := cast_usize s.len; scalar_tac
  unfold spend.total_out spend.total_out_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  refine WP.spec_mono (slice_loop (fun i (st : Std.U128) => st.val = totalOut (os.take i) ∧
    st.val ≤ 2 ^ 63 * i) (by simp [totalOut]) ?_ ?_) ?_
  · intro st
    unfold spend.total_out_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    exact (WP.spec_ok _).mpr rfl
  · rintro i st hi ⟨hst, hle⟩
    have ht : SameTxOut os[i] s.val[i] := hs.get (by omega) hi
    unfold spend.total_out_loop.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    refine WP.spec_bind (out_atoms_spec ht) ?_
    rintro x ⟨hx, hxle⟩
    have hb : 2 ^ 63 * i ≤ 2 ^ 63 * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
    step as ⟨y, hy⟩
    refine ⟨y, rfl, ?_, by omega⟩
    rw [hy, hst, hx, totalOut, totalOut, sum_take_succ _ (by omega)]
  · rintro o ⟨ho, -⟩
    rw [ho, List.take_of_length_le (by omega)]

theorem total_in_spec {os : List WireCodec.Spendable} {s : Slice codec.Spendable}
    (hs : List.Forall₂ SameSpendable os s.val) :
    spend.total_in s ⦃ x => x.val = (os.map (·.amount.1.1)).sum ⦄ := by
  have hl := hs.length_eq
  have hmax : s.val.length ≤ 2 ^ 64 := by
    have := s.property; have := cast_usize s.len; scalar_tac
  unfold spend.total_in spend.total_in_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  refine WP.spec_mono (slice_loop (fun i (st : Std.U128) =>
    st.val = ((os.take i).map (·.amount.1.1)).sum ∧ st.val ≤ 2 ^ 63 * i) (by simp) ?_ ?_) ?_
  · intro st
    unfold spend.total_in_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    exact (WP.spec_ok _).mpr rfl
  · rintro i st hi ⟨hst, hle⟩
    have ht : SameSpendable os[i] s.val[i] := hs.get (by omega) hi
    have hc : WireCodec.MAX_SUPPLY_ATOMS ≤ 2 ^ 63 := by decide
    have hx := cast_u128 s.val[i].amount
    have hxle := amount_le os[i].amount
    rw [ht.amount] at hx
    unfold spend.total_in_loop.body codec.Amount.get
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only [lift, bind_ok]
    have hb : 2 ^ 63 * i ≤ 2 ^ 63 * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
    step as ⟨y, hy⟩
    refine ⟨y, rfl, ?_, by omega⟩
    rw [hy, hst, hx, sum_take_succ _ (by omega)]
  · rintro o ⟨ho, -⟩
    rw [ho, List.take_of_length_le (by omega)]

theorem burn_count_spec {os : List WireCodec.TxOut} {s : Slice codec.TxOut}
    (hs : List.Forall₂ SameTxOut os s.val) :
    spend.burn_count s ⦃ x => x.val = burnCount os ⦄ := by
  have hl := hs.length_eq
  have hmax : s.val.length ≤ Std.Usize.max := s.property
  unfold spend.burn_count spend.burn_count_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  refine WP.spec_mono (slice_loop (fun i (st : Std.Usize) => st.val = burnCount (os.take i))
    (by simp [burnCount]) ?_ ?_) ?_
  · intro st
    unfold spend.burn_count_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    exact (WP.spec_ok _).mpr rfl
  · intro i st hi hst
    have hc : st.val ≤ i := by
      rw [hst]; exact Nat.le_trans List.countP_le_length (by simp)
    have ht : SameTxOut os[i] s.val[i] := hs.get (by omega) hi
    unfold spend.burn_count_loop.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    rw [List.take_succ_eq_append_getElem (by omega), burnCount, List.countP_append]
    rw [burnCount] at hst
    rw [← hst]
    cases h1 : os[i] <;> cases h2 : s.val[i] <;> rw [h1, h2] at ht <;> try exact ht.elim
    · refine (WP.spec_ok _).mpr ?_
      exact ⟨st, rfl, by simp⟩
    · simp only
      step as ⟨st', hst'⟩
      exact ⟨st', rfl, by rw [hst']; simp⟩
  · intro o ho
    rw [ho, List.take_of_length_le (by omega)]

theorem amounts_spec {ps : List WireCodec.Spendable} {p : Slice codec.Spendable}
    {os : List WireCodec.TxOut} {s : Slice codec.TxOut} (hp : List.Forall₂ SameSpendable ps p.val)
    (hs : List.Forall₂ SameTxOut os s.val) :
    let i := (ps.map (·.amount.1.1)).sum
    let good := i ≤ WireCodec.MAX_SUPPLY_ATOMS ∧ totalOut os ≤ WireCodec.MAX_SUPPLY_ATOMS ∧
      totalOut os ≤ i
    spend.amounts p s ⦃ r => match r with
      | .Ok (a, f) => good ∧ a.val = i ∧ f.val = i - totalOut os
      | .Err _ => ¬ good ⦄ := by
  intro i good
  have hcap : (UScalar.cast .U128 codec.MAX_SUPPLY_ATOMS : Std.U128).val =
      WireCodec.MAX_SUPPLY_ATOMS := by
    rw [cast_u128]; unfold codec.MAX_SUPPLY_ATOMS; rfl
  have h64 : WireCodec.MAX_SUPPLY_ATOMS < 2 ^ 64 := by decide
  have hcast : ∀ x : Std.U128, x.val < 2 ^ 64 → (UScalar.cast .U64 x : Std.U64).val = x.val := by
    intro x hx; scalar_tac
  unfold spend.amounts
  step with total_in_spec hp as ⟨ti, hti⟩
  step with total_out_spec hs as ⟨tt, hto⟩
  simp only [lift, bind_ok]
  change ti.val = i at hti
  by_cases h1 : WireCodec.MAX_SUPPLY_ATOMS < i
  · rw [ite_eq_left (by simp only [gt_iff_lt]; scalar_tac)]
    exact (WP.spec_ok _).mpr fun h => by have := h.1; omega
  rw [ite_eq_right (by simp only [gt_iff_lt]; scalar_tac)]
  by_cases h2 : WireCodec.MAX_SUPPLY_ATOMS < totalOut os
  · rw [ite_eq_left (by simp only [gt_iff_lt]; scalar_tac)]
    exact (WP.spec_ok _).mpr fun h => by have := h.2.1; omega
  rw [ite_eq_right (by simp only [gt_iff_lt]; scalar_tac)]
  have h := U128.checked_sub_bv_spec ti tt
  split at h
  · rename_i z hz
    rw [hz]
    refine (WP.spec_ok _).mpr ?_
    simp only
    rw [hcast ti (by omega), hcast z (by omega)]
    exact ⟨⟨by omega, by omega, by omega⟩, hti, by omega⟩
  · rename_i hz
    rw [hz]
    exact (WP.spec_ok _).mpr fun h => by have := h.2.2; omega

/-! ## Adding the outputs of a transaction -/

theorem locked_atoms_spec (h : Nat) {s p : Std.U64} (hs : s.val = MonetaryInvariants.subsidyAtHeight h)
    (hp : p.val ≤ 4) :
    spend.locked_atoms s p ⦃ x => x.val = ConsensusRules.Spend.lockedAtoms h p.val ⦄ := by
  have h1 := cast_u128 s
  have h2 := cast_u128 p
  have hb := s.hBounds
  simp only [UScalarTy.U64_numBits_eq] at hb
  unfold spend.locked_atoms
  simp only [lift, bind_ok]
  step as ⟨a, ha⟩
  rw [h1] at ha
  have hle : a.val * p.val ≤ a.val * 4 := Nat.mul_le_mul_left _ hp
  step as ⟨b, hb'⟩
  step as ⟨c, hc⟩
  rw [hc, hb', ha, h2, hs, ConsensusRules.Spend.lockedAtoms]

theorem coinbase_wait_spec (h : Std.U64) (before : Std.U128) :
    spend.coinbase_wait h before ⦃ w => waitBlocks w = coinbaseWait h.val before.val ⦄ := by
  unfold spend.coinbase_wait coinbaseWait
  refine WP.spec_bind (subsidy_at_height_spec h) ?_
  intro s hs
  refine WP.spec_bind (locked_atoms_spec h.val (p := 1#u64) hs (by decide)) ?_
  intro a ha
  rw [← show a.val = ConsensusRules.Spend.lockedAtoms h.val 1 from ha]
  by_cases h1 : before.val < a.val
  · rw [ite_eq_left (by scalar_tac), ite_eq_left h1]
    exact (WP.spec_ok _).mpr rfl
  rw [ite_eq_right (by scalar_tac), ite_eq_right h1]
  refine WP.spec_bind (locked_atoms_spec h.val (p := 2#u64) hs (by decide)) ?_
  intro b hb
  rw [← show b.val = ConsensusRules.Spend.lockedAtoms h.val 2 from hb]
  by_cases h2 : before.val < b.val
  · rw [ite_eq_left (by scalar_tac), ite_eq_left h2]
    exact (WP.spec_ok _).mpr rfl
  rw [ite_eq_right (by scalar_tac), ite_eq_right h2]
  refine WP.spec_bind (locked_atoms_spec h.val (p := 3#u64) hs (by decide)) ?_
  intro c hc
  rw [← show c.val = ConsensusRules.Spend.lockedAtoms h.val 3 from hc]
  by_cases h3 : before.val < c.val
  · rw [ite_eq_left (by scalar_tac), ite_eq_left h3]
    exact (WP.spec_ok _).mpr rfl
  rw [ite_eq_right (by scalar_tac), ite_eq_right h3]
  refine WP.spec_bind (locked_atoms_spec h.val (p := 4#u64) hs (by decide)) ?_
  intro d hd
  rw [← show d.val = ConsensusRules.Spend.lockedAtoms h.val 4 from hd]
  by_cases h4 : before.val < d.val
  · rw [ite_eq_left (by scalar_tac), ite_eq_left h4]
    exact (WP.spec_ok _).mpr rfl
  · rw [ite_eq_right (by scalar_tac), ite_eq_right h4]
    exact (WP.spec_ok _).mpr rfl

theorem wait_blocks_spec (w : spend.Wait) : spend.Wait.blocks w ⦃ x => x.val = waitBlocks w ⦄ := by
  have hm : spend.COINBASE_MATURITY.val = 720 := by unfold spend.COINBASE_MATURITY; rfl
  have hs : spend.REWARD_LOCK_STEP.val = 65745 := by unfold spend.REWARD_LOCK_STEP; rfl
  unfold spend.Wait.blocks waitBlocks
  cases w <;> simp only
  · exact (WP.spec_ok _).mpr rfl
  · exact (WP.spec_ok _).mpr hm
  · exact (WP.spec_ok _).mpr hs
  all_goals
    step as ⟨x, hx⟩
    rw [hx, hs]

theorem created_append (id : WireCodec.Hash32) (h : Nat) (w : Nat → Nat) (a b : List WireCodec.TxOut) :
    ∀ n m, createdFrom id h w n m (a ++ b) =
      createdFrom id h w n m a ++ createdFrom id h w (n + a.length) (m + totalOut a) b := by
  induction a with
  | nil => intro n m; rfl
  | cons o a ih =>
    intro n m
    cases o <;> simp only [List.cons_append, createdFrom, List.length_cons, ih, Nat.add_assoc,
      Nat.add_comm 1, ConsensusRules.Spend.totalOut_cons, outAtoms]

/-- The next index is new. -/
theorem created_lookup {id : WireCodec.Hash32} {h : Nat} {w : Nat → Nat} {os : List WireCodec.TxOut}
    (hn : os.length < 2 ^ 32) :
    lookup (createdFrom id h w 0 0 os) ⟨id, toU32 os.length⟩ = none := by
  rw [ConsensusRules.Spend.lookup_none_iff]
  intro hm
  obtain ⟨kv, hkv, he⟩ := List.mem_map.mp hm
  obtain ⟨j, o, rfl, hj⟩ := ConsensusRules.Spend.mem_createdFrom hkv
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  have h1 : (toU32 (0 + j)).1 = (toU32 os.length).1 := congrArg (fun x => x.vout.1) he
  rw [ConsensusRules.Spend.toU32_val (by omega), ConsensusRules.Spend.toU32_val hn] at h1
  omega

theorem lookup_add {u : Utxo} {op : WireCodec.OutPoint} {e : UtxoEntry} (h : lookup u op = none) :
    lookup (u ++ [(op, e)]) = fun x => if x = op then some e else lookup u x := by
  funext x
  rw [ConsensusRules.Spend.lookup_append]
  by_cases hx : x = op
  · subst hx; simp [h, lookup]
  · simp [hx, lookup, Ne.symm hx]

theorem allFresh_append (u a b : Utxo) : allFresh u (a ++ b) = (allFresh u a && allFresh u b) :=
  List.all_append

/-- What a function that changes the coins returns: `good u'` for the new coins `u'`, or `bad` if the
block is invalid, or an error of the set of coins. -/
def Outcome {C E α : Type} (view : C → View) (Fails : E → Prop) (good : α → Utxo → Prop)
    (bad : Prop) (r : core.result.Result α (spend.Failure E) × C) : Prop :=
  match r.1 with
  | .Ok a => ∃ u', good a u' ∧ view r.2 = lookup u'
  | .Err (.Invalid _) => bad
  | .Err (.Local e) => Fails e

section
variable {C E : Type} {coins : spend.Coins C E} {view : C → View} {Fails : E → Prop}

theorem create_spec (hc : IsCoins coins view Fails) {c : C} {u : Utxo} (hu : view c = lookup u)
    {id : WireCodec.Hash32} {d : Digest32} (hd : bytes d.val = id.1) {os : List WireCodec.TxOut}
    {s : Slice codec.TxOut} (hs : List.Forall₂ SameTxOut os s.val) (hn : os.length ≤ 1024)
    (h : Std.U64) (cb : Bool) {w : Nat → Nat}
    (hw : ∀ before : Std.U128, (if cb then spend.coinbase_wait h before else ok spend.Wait.NoWait)
      ⦃ r => waitBlocks r = w before.val ⦄) :
    spend.create coins c d s h cb ⦃ r =>
      let new := createdFrom id h.val w 0 0 os
      Outcome view Fails (fun _ u' => allFresh u new = true ∧ u' = u ++ new)
        (allFresh u new = false) r ⦄ := by
  have hl := hs.length_eq
  unfold spend.create spend.create_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  refine slice_try_loop (σ := C × Std.U32 × Std.U128) (fun i st => st.2.1.val = i ∧
    (st.2.2.val = totalOut (os.take i) ∧ st.2.2.val ≤ 2 ^ 63 * i) ∧
    allFresh u (createdFrom id h.val w 0 0 (os.take i)) = true ∧
    view st.1 = lookup (u ++ createdFrom id h.val w 0 0 (os.take i))) _
    ⟨rfl, ⟨rfl, Nat.zero_le _⟩, rfl, by simp [createdFrom, hu]⟩ ?_ ?_
  · rintro ⟨c, n, m⟩ ⟨-, -, hf, hv⟩
    simp only
    unfold spend.create_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    rw [List.take_of_length_le (by omega)] at hf hv
    exact (WP.spec_ok _).mpr ⟨_, rfl, _, ⟨hf, rfl⟩, hv⟩
  · rintro i ⟨c, n, m⟩ hi ⟨hni, ⟨hm, hml⟩, hf, hv⟩
    simp only at hni hv hm hml
    have ht : SameTxOut os[i] s.val[i] := hs.get (by omega) hi
    have hlen : (os.take i).length = i := by simp; omega
    have happ : createdFrom id h.val w 0 0 (os.take (i + 1)) =
        createdFrom id h.val w 0 0 (os.take i) ++ createdFrom id h.val w i (totalOut (os.take i)) [os[i]] := by
      rw [List.take_succ_eq_append_getElem (by omega), created_append, hlen, Nat.zero_add,
        Nat.zero_add]
    have hsum : totalOut (os.take (i + 1)) = totalOut (os.take i) + outAtoms os[i] := by
      rw [totalOut, totalOut, sum_take_succ _ (by omega)]
    have hroom : 2 ^ 63 * i ≤ 2 ^ 63 * 1024 := Nat.mul_le_mul_left _ (by omega)
    simp only
    unfold spend.create_loop.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    cases h1 : os[i] <;> cases h2 : s.val[i] <;> rw [h1, h2] at ht <;> try exact ht.elim
    · rename_i o v
      have hop : SameOutPoint ⟨id, toU32 i⟩ ⟨d, n⟩ :=
        ⟨hd, by rw [ConsensusRules.Spend.toU32_val (by omega)]; exact hni⟩
      have hnone := created_lookup (id := id) (h := h.val) (w := w) (os := os.take i) (by omega)
      rw [hlen] at hnone
      rw [h1, show createdFrom id h.val w i (totalOut (os.take i)) [.spendable o] =
        [(⟨id, toU32 i⟩, ⟨o, h.val, w (totalOut (os.take i))⟩)] from rfl] at happ
      simp only
      refine WP.spec_bind (hw m) ?_
      intro wt hwt
      rw [hm] at hwt
      obtain ⟨r, c', hadd, hr⟩ := hc.add c _ _ ⟨o, h.val, w (totalOut (os.take i))⟩ ⟨v, h, wt⟩ hop ⟨ht, rfl, hwt⟩
      rw [hadd]
      simp only [bind_ok]
      rw [hv, ConsensusRules.Spend.lookup_append, hnone, Option.or_none] at hr
      cases r with
      | Err e => exact (WP.spec_ok _).mpr (.inr ⟨_, rfl, hr⟩)
      | Ok new =>
        obtain ⟨hnew, hset⟩ := hr
        cases new with
        | false =>
          refine (WP.spec_ok _).mpr (.inr ⟨_, rfl, ?_⟩)
          show allFresh u _ = false
          rw [← List.take_append_drop (i + 1) os, created_append, happ, allFresh_append,
            allFresh_append]
          have : allFresh u [(⟨id, toU32 i⟩, ⟨o, h.val, w (totalOut (os.take i))⟩)] = false := by
            simp [allFresh, ← hnew]
          rw [this]; simp
        | true =>
          change (do
            let v' ← n + 1#u32
            let a ← spend.out_atoms (.Spendable v)
            let m' ← m + a
            ok (cont ((⟨s, i + 1⟩ : core.slice.iter.Iter _), c', v', m'))) ⦃ _ ⦄
          step as ⟨n', hn'⟩
          refine WP.spec_bind (out_atoms_spec (o := .spendable o) (v := .Spendable v) ht) ?_
          rintro a ⟨ha, hale⟩
          step as ⟨m', hm'⟩
          refine .inl ⟨(c', n', m'), rfl, by simp only; omega,
            by simp only; rw [hsum, h1]; omega, by simp only; omega, ?_, ?_⟩
          · rw [happ, allFresh_append, hf]
            simp [allFresh, ← hnew]
          · rw [happ, ← List.append_assoc]
            simp only
            rw [hset rfl]
            have hw : lookup (u ++ createdFrom id h.val w 0 0 (os.take i)) ⟨id, toU32 i⟩ = none := by
              rw [ConsensusRules.Spend.lookup_append, hnone, Option.or_none]
              simpa using hnew.symm
            exact (lookup_add hw).symm
    · rw [h1, show createdFrom id h.val w i (totalOut (os.take i)) [.burnData _] = [] from rfl,
        List.append_nil] at happ
      rename_i o v
      simp only
      step as ⟨n', hn'⟩
      refine WP.spec_bind (out_atoms_spec (o := .burnData o) (v := .BurnData v) ht) ?_
      rintro a ⟨ha, hale⟩
      step as ⟨m', hm'⟩
      exact .inl ⟨(c, n', m'), rfl, by simp only; omega,
        by simp only; rw [hsum, h1]; omega, by simp only; omega,
        by rw [happ]; exact hf, by rw [happ]; exact hv⟩

/-! ## Removing what a transaction spends -/

theorem check_age_spec (h : Std.U64) {i : WireCodec.TxIn} {v : codec.TxIn} (hi : SameTxIn i v)
    {e : UtxoEntry} {w : spend.UtxoEntry} (he : SameEntry e w) :
    spend.check_age h v w ⦃ r => match r with
      | .Ok _ => ageOk h.val i e = true
      | .Err _ => ageOk h.val i e = false ⦄ := by
  have ha : (UScalar.cast .U64 v.min_input_age_blocks : Std.U64).val = i.minAge.1 := by
    rw [← hi.minAge]; scalar_tac
  have key : ageOk h.val i e = (decide (w.create_height.val + i.minAge.1 ≤ h.val) &&
      decide (w.create_height.val + waitBlocks w.wait ≤ h.val)) := by
    rw [he.createHeight, he.wait]; rfl
  rw [key]
  unfold spend.check_age
  simp only [lift, bind_ok]
  have hs := U64.checked_sub_bv_spec h w.create_height
  split at hs
  · rename_i z hz
    rw [hz]
    simp only
    by_cases h1 : z.val < i.minAge.1
    · rw [ite_eq_left (by scalar_tac)]
      refine (WP.spec_ok _).mpr ?_
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
    rw [ite_eq_right (by scalar_tac)]
    refine WP.spec_bind (wait_blocks_spec w.wait) ?_
    intro b hb
    by_cases h2 : z.val < b.val
    · rw [ite_eq_left (by scalar_tac)]
      refine (WP.spec_ok _).mpr ?_
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    · rw [ite_eq_right (by scalar_tac)]
      refine (WP.spec_ok _).mpr ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  · rename_i hz
    rw [hz]
    refine (WP.spec_ok _).mpr ?_
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega

theorem resolve_append (u : Utxo) (a b : List WireCodec.TxIn) :
    resolve u (a ++ b) = match resolve u a, resolve u b with
      | some x, some y => some (x ++ y)
      | _, _ => none := by
  induction a with
  | nil => cases h : resolve u b <;> simp [resolve, h]
  | cons i a ih =>
    simp only [List.cons_append, resolve, ih]
    cases lookup u i.prevout <;> cases resolve u a <;> cases resolve u b <;> rfl

/-- `ins` may be spent at height `h` as far as the coins say, and spend `prev`. -/
structure Takes (u : Utxo) (h : Nat) (ins : List WireCodec.TxIn) (prev : List UtxoEntry) : Prop where
  resolved : resolve u ins = some prev
  distinct : (ins.map (·.prevout)).Nodup
  ages : ((ins.zip prev).all fun (i, e) => ageOk h i e) = true

theorem takes_append {u : Utxo} {h : Nat} {a b : List WireCodec.TxIn} {prev : List UtxoEntry}
    (ht : Takes u h (a ++ b) prev) : ∃ x y, Takes u h a x ∧ resolve u b = some y ∧ prev = x ++ y ∧
      ((b.zip y).all fun (i, e) => ageOk h i e) = true := by
  have hr := ht.resolved
  rw [resolve_append] at hr
  split at hr
  · rename_i x y hx hy
    obtain rfl := Option.some.inj hr
    have hl := ConsensusRules.Spend.resolve_length hx
    have ha := ht.ages
    rw [List.zip_append hl.symm, List.all_append, Bool.and_eq_true] at ha
    have hd := ht.distinct
    rw [List.map_append, List.nodup_append] at hd
    exact ⟨x, y, ⟨hx, hd.1, ha.1⟩, hy, rfl, ha.2⟩
  · cases hr

theorem removeSpent_append (u : Utxo) (a : List WireCodec.OutPoint) (op : WireCodec.OutPoint) :
    lookup (removeSpent u (a ++ [op])) =
      fun x => if x = op then none else lookup (removeSpent u a) x := by
  funext x
  simp only [ConsensusRules.Spend.lookup_removeSpent, List.mem_append, List.mem_singleton]
  by_cases h1 : x ∈ a <;> by_cases h2 : x = op <;> simp [h1, h2]

theorem take_inputs_spec (hc : IsCoins coins view Fails) {c : C} {u : Utxo}
    (hu : view c = lookup u) (h : Std.U64) {ins : List WireCodec.TxIn} {s : Slice codec.TxIn}
    (hs : List.Forall₂ SameTxIn ins s.val) :
    spend.take_inputs coins c h s ⦃ r =>
      Outcome view Fails (fun (v : alloc.vec.Vec codec.Spendable) u' => ∃ prev,
          Takes u h.val ins prev ∧ List.Forall₂ SameSpendable (prev.map (·.output)) v.val ∧
          u' = removeSpent u (ins.map (·.prevout)))
        (∀ prev, ¬ Takes u h.val ins prev) r ⦄ := by
  have hl := hs.length_eq
  have hmax : s.val.length ≤ Std.Usize.max := s.property
  unfold spend.take_inputs spend.take_inputs_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  refine slice_try_loop (σ := C × alloc.vec.Vec codec.Spendable) (fun i st =>
    (∃ prev, Takes u h.val (ins.take i) prev ∧
      List.Forall₂ SameSpendable (prev.map (·.output)) st.2.val) ∧
    view st.1 = lookup (removeSpent u ((ins.take i).map (·.prevout)))) _
    ⟨⟨[], ⟨rfl, by simp, rfl⟩, by simp⟩, by simp [ConsensusRules.Spend.removeSpent_nil, hu]⟩ ?_ ?_
  · rintro ⟨c, w⟩ ⟨⟨prev, hp, hw⟩, hv⟩
    simp only
    unfold spend.take_inputs_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    rw [List.take_of_length_le (by omega)] at hp hv
    exact (WP.spec_ok _).mpr ⟨_, rfl, _, ⟨prev, hp, hw, rfl⟩, hv⟩
  · rintro i ⟨c, w⟩ hi ⟨⟨prev, hp, hw⟩, hv⟩
    simp only at hw hv
    have ht : SameTxIn ins[i] s.val[i] := hs.get (by omega) hi
    have hsplit : ins.take (i + 1) = ins.take i ++ [ins[i]] :=
      List.take_succ_eq_append_getElem (by omega)
    have hwl : w.val.length = i := by
      have h1 := hw.length_eq
      have h2 := ConsensusRules.Spend.resolve_length hp.resolved
      simp at h1 h2; omega
    simp only
    unfold spend.take_inputs_loop.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    obtain ⟨r, c', htake, hr⟩ := hc.take c _ _ ht.prevout
    rw [htake]
    simp only [bind_ok]
    -- Whatever `ins` spend, the first `i + 1` of them do so too.
    have hpre : ∀ q, Takes u h.val ins q → ∃ e, lookup u ins[i].prevout = some e ∧
        ins[i].prevout ∉ (ins.take i).map (·.prevout) ∧ ageOk h.val ins[i] e = true := by
      intro q hq
      rw [← List.take_append_drop (i + 1) ins] at hq
      obtain ⟨x, -, hx, -⟩ := takes_append hq
      rw [hsplit] at hx
      have hd := hx.distinct
      obtain ⟨-, y, -, hy, -, ha⟩ := takes_append hx
      rw [List.map_append, List.nodup_append] at hd
      simp only [resolve] at hy
      split at hy
      · rename_i e es h1 h2
        obtain rfl := Option.some.inj hy
        exact ⟨e, h1, fun hm => hd.2.2 _ hm _ (by simp) rfl, by simpa using ha⟩
      · cases hy
    cases r with
    | Err e => exact (WP.spec_ok _).mpr (.inr ⟨_, rfl, hr⟩)
    | Ok o =>
      obtain ⟨ho, hset⟩ := hr
      rw [hv, ConsensusRules.Spend.lookup_removeSpent] at ho
      cases o with
      | none =>
        refine (WP.spec_ok _).mpr (.inr ⟨_, rfl, fun q hq => ?_⟩)
        obtain ⟨e, he, hn, -⟩ := hpre q hq
        rw [ite_eq_right hn, he] at ho
        cases ho
      | some en =>
        split at ho
        · cases ho
        rename_i hn
        cases he : lookup u ins[i].prevout with
        | none => rw [he] at ho; cases ho
        | some e =>
        rw [he] at ho
        cases ho
        rename_i hen
        change (do let r1 ← spend.check_age h s.val[i] en; match r1 with
          | .Ok _ => do let w1 ← alloc.vec.Vec.push w en.output; ok (cont ((⟨s, i + 1⟩ : core.slice.iter.Iter _), c', w1))
          | .Err e => ok (done (core.result.Result.Err (spend.Failure.Invalid e), c'))) ⦃ _ ⦄
        step with check_age_spec h ht hen as ⟨r, hr⟩
        cases r with
        | Err x =>
          refine (WP.spec_ok _).mpr (.inr ⟨_, rfl, fun q hq => ?_⟩)
          obtain ⟨e', he', -, ha⟩ := hpre q hq
          rw [he] at he'
          obtain rfl := Option.some.inj he'
          simp only at hr
          rw [hr] at ha; cases ha
        | Ok x =>
          simp only at hr ⊢
          step with alloc.vec.Vec.push_spec as ⟨w', hw'⟩
          refine .inl ⟨(c', w'), rfl, ⟨prev ++ [e], ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
          · rw [hsplit, resolve_append, hp.resolved]
            simp [resolve, he]
          · rw [hsplit, List.map_append, List.nodup_append]
            refine ⟨hp.distinct, by simp, ?_⟩
            rintro a ha b hb rfl
            obtain rfl := List.mem_singleton.mp hb
            exact hn ha
          · rw [hsplit, List.zip_append (ConsensusRules.Spend.resolve_length hp.resolved).symm,
              List.all_append, hp.ages]
            simpa using hr
          · simp only
            rw [hw', List.map_append]
            exact List.rel_append hw (by simpa using hen.output)
          · simp only
            rw [hset, hv, hsplit, List.map_append]
            exact (removeSpent_append _ _ _).symm

end

end RulesAeneas
