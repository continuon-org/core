import RulesAeneas.Shr
import ConsensusRules.ChainProofs

/-!
Chain work: `block_work`, and addition and comparison of the 384-bit `ChainWork`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open core_types

namespace RulesAeneas

/-- What one limb of an addition loop does to the running equation. -/
theorem add_carry {P o c a b x y d c' : Nat} (h : o + c * P = a + b)
    (hd : d + c' * 2 ^ 64 = x + y + c) :
    (o + P * d) + c' * (P * 2 ^ 64) = (a + P * x) + (b + P * y) := by
  have := congrArg (P * ·) hd
  simp only [Nat.mul_add] at this
  rw [Nat.mul_left_comm P c', Nat.mul_comm P c] at this
  omega

@[step]
theorem checked_add_limbs_spec {N : Std.Usize} (a b : Array Std.U64 N) :
    u256.checked_add_limbs a b ⦃ o => o.map (fun c => limbs c.val) =
      if limbs a.val + limbs b.val < 2 ^ (64 * N.val) then some (limbs a.val + limbs b.val)
      else none ⦄ := by
  have la : a.val.length = N.val := by scalar_tac
  have lb : b.val.length = N.val := by scalar_tac
  have loop_spec : ∀ out0 : Array Std.U64 N, u256.checked_add_limbs_loop
      { start := 0#usize, «end» := N } a b out0 0#u128
      ⦃ r => r.2.val ≤ 1 ∧
        limbs r.1.val + r.2.val * 2 ^ (64 * N.val) = limbs a.val + limbs b.val ⦄ := by
    intro out0
    unfold u256.checked_add_limbs_loop
    apply loop.spec_decr_nat
      (measure := fun (s : core.ops.range.Range Std.Usize × Array Std.U64 N × Std.U128) =>
        N.val - s.1.start.val)
      (inv := fun s => s.1.start.val ≤ N.val ∧ s.1.end = N ∧ s.2.2.val ≤ 1 ∧
        limbs (s.2.1.val.take s.1.start.val) + s.2.2.val * 2 ^ (64 * s.1.start.val) =
          limbs (a.val.take s.1.start.val) + limbs (b.val.take s.1.start.val))
    · rintro ⟨⟨i, e⟩, out, c⟩ ⟨hN, he, hc, hinv⟩
      simp only at *
      subst he
      have lo : out.val.length = e.val := by scalar_tac
      unfold u256.checked_add_limbs_loop.body
      step as ⟨o, it', ho⟩
      by_cases hi : i.val < e.val
      · rw [ite_eq_left hi] at ho
        obtain ⟨rfl, hs⟩ := ho
        have hx := (a.val[i.val]'(by omega)).hBounds
        have hy := (b.val[i.val]'(by omega)).hBounds
        simp only
        step as ⟨x, hx'⟩
        step as ⟨x1, hx1⟩
        step as ⟨y, hy'⟩
        step as ⟨y1, hy1⟩
        step as ⟨xy, hxy⟩
        step as ⟨sum, hsum⟩
        step as ⟨d, hd⟩
        step as ⟨out', hout⟩
        step as ⟨c', hc'⟩
        have ex : x1.val = x.val := by rw [hx1, U64.cast_U128_val_eq]
        have ey : y1.val = y.val := by rw [hy1, U64.cast_U128_val_eq]
        have ed : d.val = sum.val % 2 ^ 64 := by rw [hd, UScalar.cast_val_eq]; rfl
        rw [Nat.shiftRight_eq_div_pow] at hc'
        rw [← hx'] at hx
        rw [← hy'] at hy
        simp only [UScalarTy.U64_numBits_eq] at hx hy
        refine ⟨by omega, by assumption, by omega, ?_, by omega⟩
        rw [hs, hout, Array.set_val_eq, limbs_take_set _ (by omega), limbs_take_succ _ _ (by omega),
          limbs_take_succ _ _ (by omega), ← hx', ← hy', Nat.mul_add 64 _ 1, Nat.pow_add]
        exact add_carry hinv (by omega)
      · rw [ite_eq_right hi] at ho
        obtain ⟨rfl, -⟩ := ho
        obtain hie : i.val = e.val := by omega
        refine (WP.spec_ok _).mpr ⟨hc, ?_⟩
        rwa [hie, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
          List.take_of_length_le (by omega)] at hinv
    · simp [limbs]
  unfold u256.checked_add_limbs
  simp only
  step as ⟨out, c, hc, h⟩
  have := limbs_lt out.val
  rw [show out.val.length = N.val by scalar_tac] at this
  split
  · rename_i h0
    have h0 : c.val = 0 := by scalar_tac
    rw [h0, Nat.zero_mul, Nat.add_zero] at h
    rw [← h, ite_eq_left this]
    exact (WP.spec_ok _).mpr rfl
  · rename_i h0
    have h1 : c.val = 1 := by scalar_tac
    rw [h1] at h
    rw [ite_eq_right (by omega)]
    exact (WP.spec_ok _).mpr rfl

@[step]
theorem checked_add_spec (a b : u256.U256) :
    u256.U256.checked_add a b ⦃ o => o.map toNat =
      if toNat a + toNat b < 2 ^ 256 then some (toNat a + toNat b) else none ⦄ := by
  unfold u256.U256.checked_add
  step as ⟨o, ho⟩
  cases o with
  | none => exact (WP.spec_ok _).mpr ho
  | some c =>
    rw [core.option.Option.map_some]
    refine WP.spec_bind (Pₘ := fun m => m = c) ((WP.spec_ok _).mpr rfl) ?_
    rintro _ rfl
    exact (WP.spec_ok _).mpr ho

theorem toNat_one : toNat u256.U256.ONE = 1 := by
  unfold u256.U256.ONE; simp [toNat, limbs, Array.make]

theorem toNat_max : toNat u256.U256.MAX = 2 ^ 256 - 1 := by
  unfold u256.U256.MAX; simp [toNat, limbs, Array.repeat, U64.rMax]

theorem block_work_spec (t : u256.U256) :
    chainwork.block_work t ⦃ o => o.map toNat =
      if toNat t = 0 then none else some (ConsensusRules.blockWork (toNat t)) ⦄ := by
  have ht := toNat_lt t
  have hw := ConsensusRules.block_work_complement (toNat t) ht
  unfold chainwork.block_work
  step as ⟨o, ho⟩
  rw [toNat_one] at ho
  split at ho
  · rename_i hlt
    obtain ⟨d, rfl, hd⟩ := Option.map_eq_some_iff.mp ho
    simp only
    step as ⟨o1, ho1⟩
    rw [toNat_max] at ho1
    cases o1 with
    | none => simp only at ho1; omega
    | some n =>
      obtain ⟨-, hn⟩ := ho1
      simp only
      step with div_rem_spec as ⟨o2, ho2⟩
      rw [ite_eq_right (by omega), hd, hn] at ho2
      obtain ⟨⟨q, r⟩, rfl, hq⟩ := Option.map_eq_some_iff.mp ho2
      simp only [Prod.mk.injEq] at hq
      simp only
      step as ⟨o3, ho3⟩
      rw [ho3, toNat_one, hq.1, ← hw]
      by_cases h0 : toNat t = 0
      · rw [ite_eq_left h0, ite_eq_right (by simp [h0, ConsensusRules.blockWork])]
      · rw [ite_eq_right h0, ite_eq_left]
        rw [ConsensusRules.blockWork]
        exact Nat.div_lt_self (by decide) (by omega)
  · rename_i hge
    obtain rfl := Option.map_eq_none_iff.mp ho
    simp only
    have : toNat t = 2 ^ 256 - 1 := by omega
    refine (WP.spec_ok _).mpr ?_
    rw [Option.map_some, toNat_one, this]
    decide

theorem limbs_widen : ∀ (l : List Std.U64) (h : l.length = 4),
    limbs l = limbs [l[0], l[1], l[2], l[3], 0#u64, 0#u64]
  | [_, _, _, _], _ => by simp [limbs]

set_option exponentiation.threshold 384 in
theorem add_work_spec (a : chainwork.ChainWork) (w : u256.U256) :
    chainwork.ChainWork.checked_add a w ⦃ o => o.map workOf =
      if workOf a + toNat w < 2 ^ 384 then some (workOf a + toNat w) else none ⦄ := by
  unfold chainwork.ChainWork.checked_add
  step as ⟨w0, h0⟩
  step as ⟨w1, h1⟩
  step as ⟨w2, h2⟩
  step as ⟨w3, h3⟩
  step as ⟨o, ho⟩
  have hw : limbs (Array.make 6#usize [w0, w1, w2, w3, 0#u64, 0#u64]).val = toNat w := by
    rw [toNat, limbs_widen w.val (len w), h0, h1, h2, h3]
    rfl
  rw [hw] at ho
  cases o with
  | none => exact (WP.spec_ok _).mpr ho
  | some c =>
    rw [core.option.Option.map_some]
    refine WP.spec_bind (Pₘ := fun m => m = c) ((WP.spec_ok _).mpr rfl) ?_
    rintro _ rfl
    exact (WP.spec_ok _).mpr ho

@[step]
theorem compare_work_spec (a b : chainwork.ChainWork) :
    chainwork.ChainWork.Insts.CoreCmpOrd.cmp a b ⦃ o => o = compare (workOf a) (workOf b) ⦄ :=
  cmp_limbs_spec a b

theorem partial_compare_work_spec (a b : chainwork.ChainWork) :
    chainwork.ChainWork.Insts.CoreCmpPartialOrdChainWork.partial_cmp a b
      ⦃ o => o = some (compare (workOf a) (workOf b)) ⦄ := by
  unfold chainwork.ChainWork.Insts.CoreCmpPartialOrdChainWork.partial_cmp
  step as ⟨o, ho⟩
  rw [ho]

end RulesAeneas
