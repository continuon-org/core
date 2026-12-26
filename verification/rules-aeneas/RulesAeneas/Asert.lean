import RulesAeneas.MulWide
import RulesAeneas.NBits
import RulesAeneas.Work
import ConsensusRules.ChainSpec

/-! The difficulty adjustment in `asert.rs`. -/

open Aeneas Aeneas.Std Result
open core_types

namespace RulesAeneas

@[step]
theorem lt_spec (a b : u256.U256) :
    core.cmp.PartialOrd.lt.trait_default u256.U256.Insts.CoreCmpPartialOrdU256 a b
      ⦃ r => (r = true) ↔ toNat a < toNat b ⦄ := by
  unfold core.cmp.PartialOrd.lt.trait_default core.cmp.PartialOrd.lt.default core.cmp.PartialOrd.lt_body
  simp only
  step as ⟨o, ho⟩
  subst ho
  rcases Nat.lt_trichotomy (toNat a) (toNat b) with h | h | h
  · simp [Nat.compare_eq_lt.mpr h]; omega
  · simp [Nat.compare_eq_eq.mpr h]; omega
  · simp [Nat.compare_eq_gt.mpr h]; omega

@[step]
theorem gt_spec (a b : u256.U256) :
    core.cmp.PartialOrd.gt.trait_default u256.U256.Insts.CoreCmpPartialOrdU256 a b
      ⦃ r => (r = true) ↔ toNat b < toNat a ⦄ := by
  unfold core.cmp.PartialOrd.gt.trait_default core.cmp.PartialOrd.gt.default core.cmp.PartialOrd.gt_body
  simp only
  step as ⟨o, ho⟩
  subst ho
  rcases Nat.lt_trichotomy (toNat a) (toNat b) with h | h | h
  · simp [Nat.compare_eq_lt.mpr h]; omega
  · simp [Nat.compare_eq_eq.mpr h]; omega
  · simp [Nat.compare_eq_gt.mpr h]; omega

@[step]
theorem clamp_spec (x lo hi : u256.U256) (h : toNat lo ≤ toNat hi) :
    core.cmp.Ord.clamp.trait_default u256.U256.Insts.CoreCmpOrd x lo hi
      ⦃ r => toNat r = max (toNat lo) (min (toNat hi) (toNat x)) ⦄ := by
  unfold core.cmp.Ord.clamp.trait_default core.cmp.Ord.clamp.default core.cmp.Ord.clamp_body
  simp only
  refine WP.spec_bind (le_spec lo hi) ?_; intro b hb
  rw [hb.mpr h]
  simp only [massert, ↓reduceIte, bind_ok]
  refine WP.spec_bind (lt_spec x lo) ?_; intro b1 hb1
  by_cases h1 : toNat x < toNat lo
  · rw [ite_eq_left (hb1.mpr h1)]
    exact (WP.spec_ok _).mpr (by omega)
  rw [ite_eq_right (mt hb1.mp h1)]
  refine WP.spec_bind (gt_spec x hi) ?_; intro b2 hb2
  by_cases h2 : toNat hi < toNat x
  · rw [ite_eq_left (hb2.mpr h2)]
    exact (WP.spec_ok _).mpr (by omega)
  · rw [ite_eq_right (mt hb2.mp h2)]
    exact (WP.spec_ok _).mpr (by omega)

/-! ## The arithmetic -/

theorem poly_bounds {f : Nat} (hf : f < 65536) :
    2 ^ 16 ≤ ConsensusRules.asertPoly f ∧ ConsensusRules.asertPoly f ≤ 2 ^ 17 := by
  have hf2 : f ^ 2 ≤ 65535 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hf3 : f ^ 3 ≤ 65535 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  simp only [ConsensusRules.asertPoly, ConsensusRules.ASERT_RADIX]
  omega

/-- A shift that is large enough already ends above the largest target. -/
theorem clamp_large {x : Nat} (h : 2 ^ 252 ≤ x) :
    ConsensusRules.clampTarget x = ConsensusRules.MAX_TARGET := by
  simp only [ConsensusRules.clampTarget, ConsensusRules.MIN_TARGET, ConsensusRules.MAX_TARGET]
  omega

theorem clamp_shl {S : Nat} (hS : 1 ≤ S) (q : Nat) :
    ConsensusRules.clampTarget (S * 2 ^ min q 255) = ConsensusRules.clampTarget (S * 2 ^ q) := by
  rcases Nat.le_total q 255 with h | h
  · rw [Nat.min_eq_left h]
  · have large (n : Nat) (hn : 255 ≤ n) : 2 ^ 252 ≤ S * 2 ^ n :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.le_mul_of_pos_left _ hS)
    rw [Nat.min_eq_right h, clamp_large (large 255 (Nat.le_refl _)), clamp_large (large q h)]

theorem shr_cap {S : Nat} (hS : S < 2 ^ 256) (n : Nat) : S / 2 ^ min n 256 = S / 2 ^ n := by
  rcases Nat.le_total n 256 with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, Nat.div_eq_of_lt hS,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) h))]

theorem min_target : toNat asert.MIN_TARGET = 1 := by
  unfold asert.MIN_TARGET u256.U256.ONE; simp [toNat, limbs, Array.make]

theorem next_target_spec (anchor : u256.U256) (height : Std.U64) (time : Std.I64) :
    asert.asert_next_target anchor height time ⦃ o => o.map toNat =
      if ConsensusRules.MIN_TARGET ≤ toNat anchor ∧ toNat anchor ≤ ConsensusRules.MAX_TARGET then
        some (ConsensusRules.asertNextTarget (toNat anchor) height.val time.val)
      else none ⦄ := by
  unfold asert.asert_next_target
  step as ⟨b, hb⟩
  rw [min_target] at hb
  by_cases hlow : toNat anchor < 1
  · rw [ite_eq_left (hb.mpr hlow), ite_eq_right (by simp [ConsensusRules.MIN_TARGET]; omega)]
    exact (WP.spec_ok _).mpr rfl
  rw [ite_eq_right (mt hb.mp hlow)]
  step as ⟨u, hu⟩
  step as ⟨b1, hb1⟩
  have eM : WireCodec.MAX_TARGET = ConsensusRules.MAX_TARGET := rfl
  rw [hu, eM] at hb1
  by_cases hhigh : ConsensusRules.MAX_TARGET < toNat anchor
  · rw [ite_eq_left (hb1.mpr hhigh), ite_eq_right (by omega)]
    exact (WP.spec_ok _).mpr rfl
  rw [ite_eq_right (mt hb1.mp hhigh), ite_eq_left ⟨by simp [ConsensusRules.MIN_TARGET]; omega, by omega⟩]
  simp only [asert.TARGET_SPACING_SECS, asert.ASERT_HALF_LIFE_SECS, asert.ASERT_RADIX]
  refine WP.spec_bind (Pₘ := fun i => i.val = time.val) ((WP.spec_ok _).mpr (by simp)) ?_
  intro i hi
  have ht := time.hBounds
  have hh := height.hBounds
  simp only [IScalarTy.I64_numBits_eq, UScalarTy.U64_numBits_eq] at ht hh
  step with UScalar.hcast_inBounds_spec as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨drift, hdrift⟩
  step as ⟨q, hq⟩
  have hsum := Int.mul_tdiv_add_tmod drift.val 172800
  have hr1 := Int.tmod_lt_of_pos drift.val (b := 172800) (by decide)
  have hr2 := Int.lt_tmod_of_pos drift.val (b := 172800) (by decide)
  rw [← hq] at hsum
  step as ⟨whole, hwhole⟩
  step as ⟨r, hr⟩
  -- Rounding towards zero, corrected to rounding down.
  refine WP.spec_bind (Pₘ := fun p => p.1.val = drift.val / 172800 ∧ p.2.val = drift.val % 172800)
    ?_ ?_
  · split
    · step as ⟨q2, hq2⟩
      step as ⟨r2, hr2⟩
      refine ⟨?_, ?_⟩ <;> scalar_tac
    · refine (WP.spec_ok _).mpr ⟨?_, ?_⟩ <;> scalar_tac
  rintro ⟨q1, r1⟩ ⟨hq1, hr1'⟩
  simp only at hq1 hr1' ⊢
  step with IScalar.hcast_inBounds_spec as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with IScalar.hcast_inBounds_spec as ⟨i5, hi5⟩
  step as ⟨frac, hfrac⟩
  have e3 : i3.val = (drift.val % 172800).toNat := by omega
  have e5 : i5.val = 172800 := by omega
  have ef : frac.val = (drift.val % 172800).toNat * 65536 / 172800 := by
    rw [hfrac, hi4, e5, e3]
  have hf : frac.val < 65536 := by omega
  have hf2 : frac.val * frac.val ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have hf3 : frac.val * frac.val * frac.val ≤ 65535 * 65535 * 65535 := Nat.mul_le_mul hf2 (by omega)
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have h7 : i7.val * frac.val = 971821376 * (frac.val * frac.val) := by rw [hi7, Nat.mul_assoc]
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  have h10 : i10.val * frac.val = 5127 * (frac.val * frac.val) := by rw [hi10, Nat.mul_assoc]
  step as ⟨i11, hi11⟩
  have h11 : i11.val * frac.val = 5127 * (frac.val * frac.val * frac.val) := by
    rw [hi11, h10, Nat.mul_assoc]
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩
  step as ⟨poly, hpoly⟩
  have h14 : i14.val = 2 ^ 47 := by rw [hi14, U128.size_eq]; decide
  have hp : poly.val = ConsensusRules.asertPoly frac.val := by
    rw [hpoly, hi16, Nat.shiftRight_eq_div_pow, hi15, hi13, hi9, hi6, hi8, h7, hi12, h11, h14]
    simp only [ConsensusRules.asertPoly, ConsensusRules.ASERT_RADIX, Nat.pow_succ, Nat.pow_zero,
      Nat.one_mul]
  obtain ⟨hp1, hp2⟩ := poly_bounds hf
  rw [← hp] at hp1 hp2
  step as ⟨i17, hi17⟩
  have e17 : i17.val = poly.val := by
    rw [hi17, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U64_numBits_eq]; omega)
  step as ⟨high, low, hmul⟩
  have epoly : toNat (Array.make 4#usize [i17, 0#u64, 0#u64, 0#u64]) = poly.val := by
    simp [toNat, limbs, Array.make, e17]
  rw [epoly] at hmul
  -- `anchor * poly / 2 ^ 16`, put together from the two halves of the product.
  have hN : toNat anchor * poly.val ≤ 2 ^ 252 * 2 ^ 17 :=
    Nat.mul_le_mul (by simpa [ConsensusRules.MAX_TARGET] using hhigh) hp2
  have hlow256 := toNat_lt low
  step as ⟨scaled, hscaled⟩
  step as ⟨i18, hi18⟩
  have e18 : i18.val = toNat high := by
    rw [hi18]
    have := toNat_getElem high (i := 0) (by decide)
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
    rw [this]; omega
  step as ⟨i19, hi19⟩
  have e19 : i19.val = toNat high * 2 ^ 48 := by
    rw [hi19, U64.size_eq, Nat.shiftLeft_eq, e18]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i20, hi20⟩
  have e20 : i20.val = toNat scaled / 2 ^ 192 := by
    have := toNat_getElem scaled (i := 3) (by decide)
    rw [hi20, this]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i21, hi21⟩
  step as ⟨old, back, hold, hback⟩
  have hupd := toNat_set (x := scaled) (i := 3#usize) (v := i21) (by decide) hold
  rw [← hback] at hupd
  have e21 : i21.val = toNat scaled / 2 ^ 192 + toNat high * 2 ^ 48 := by omega
  have eold : old.val = toNat scaled / 2 ^ 192 := by rw [hold, ← e20, hi20]
  have hS : toNat (back i21) = toNat anchor * poly.val / 2 ^ 16 := by
    rw [eold, e21] at hupd
    simp only [UScalar.ofNatCore_val_eq] at hupd
    omega
  have hS1 : 1 ≤ toNat (back i21) := by
    rw [hS]
    have : 1 * 2 ^ 16 ≤ toNat anchor * poly.val := Nat.mul_le_mul (by omega) hp1
    omega
  have hS2 := toNat_lt (back i21)
  generalize back i21 = scaled1 at hS hS1 hS2 ⊢
  apply WP.spec_bind (Pₘ := fun s => ConsensusRules.clampTarget (toNat s) =
    ConsensusRules.clampTarget (ConsensusRules.shiftBy (toNat scaled1) q1.val))
  · by_cases hq0 : (0 : Int) ≤ q1.val
    · rw [ite_eq_left (by scalar_tac)]
      step as ⟨i22, hi22⟩
      have e22 : i22.val = min q1.val 255 := by rw [hi22]; simp
      step with IScalar.hcast_inBounds_spec as ⟨i23, hi23⟩
      have e23 : i23.val = min q1.val.toNat 255 := by omega
      step as ⟨u1, hu1⟩
      have hp255 : 2 ^ i23.val < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [toNat_one, Nat.one_mul, Nat.mod_eq_of_lt hp255] at hu1
      step as ⟨high1, low1, hmul1⟩
      rw [hu1] at hmul1
      have hlow1 := toNat_lt low1
      step as ⟨b2, hb2⟩
      rw [toNat_zero] at hb2
      rw [ConsensusRules.shiftBy, ite_eq_left hq0, Nat.shiftLeft_eq, ← clamp_shl hS1, ← e23, ← hmul1]
      by_cases hz : toNat high1 = 0
      · rw [ite_eq_left (hb2.mpr hz)]
        exact (WP.spec_ok _).mpr (by rw [hz, Nat.zero_mul, Nat.zero_add])
      · rw [ite_eq_right (mt hb2.mp hz)]
        refine (WP.spec_ok _).mpr ?_
        rw [hu, clamp_large (x := toNat high1 * 2 ^ 256 + toNat low1) (by omega)]
        rfl
    · rw [ite_eq_right (by scalar_tac)]
      step as ⟨i22, hi22⟩
      step as ⟨i23, hi23⟩
      have e23 : i23.val = min i22.val 256 := by rw [hi23]; simp
      step with IScalar.hcast_inBounds_spec as ⟨i24, hi24⟩
      have e24 : i24.val = min (-q1.val).toNat 256 := by omega
      step as ⟨s, hs⟩
      rw [hs, ConsensusRules.shiftBy, ite_eq_right hq0, Nat.shiftRight_eq_div_pow, e24, shr_cap hS2]
  · intro s hs
    step as ⟨u1, hu1⟩
    · rw [min_target, hu]; decide
    simp only [Option.map_some, Option.some.injEq]
    rw [hu1, min_target, hu, eM]
    change ConsensusRules.clampTarget (toNat s) = _
    rw [hs, hS, hp, ef, hq1, hdrift]
    have ed : (i.val - i2.val : Int) = time.val - (height.val : Int) * 120 := by omega
    rw [ed]
    rfl

end RulesAeneas
