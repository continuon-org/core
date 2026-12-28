import RulesAeneas.Shr

/-! The full product in `u256.rs`: a loop over the limbs of `b` inside a loop over those of `a`. -/

open Aeneas Aeneas.Std Result ControlFlow
open core_types

namespace RulesAeneas

/-- What one limb product does to the running equation. `X * Q` is the weight of the limb it
writes. -/
theorem mul_carry {O O' old c c' d L X Q x y B : Nat} (h : O + c * (X * Q) = L + X * x * B)
    (hs : O' + X * Q * old = O + X * Q * d) (hd : d + c' * 2 ^ 64 = x * y + old + c) :
    O' + c' * (X * Q * 2 ^ 64) = L + X * x * (B + Q * y) := by
  have : X * Q * (d + c' * 2 ^ 64) = X * Q * (x * y + old + c) := by rw [hd]
  apply Nat.add_right_cancel (m := X * Q * old)
  calc O' + c' * (X * Q * 2 ^ 64) + X * Q * old
      = (O' + X * Q * old) + c' * (X * Q * 2 ^ 64) := by ring
    _ = O + X * Q * (d + c' * 2 ^ 64) := by rw [hs]; ring
    _ = (O + c * (X * Q)) + X * Q * (x * y + old) := by rw [this]; ring
    _ = _ := by rw [h]; ring

theorem getElem_set_off {l : List Std.U64} {i j : Nat} (v : Std.U64) (h : i ≠ j)
    (hj : j < l.length) : (l.set i v)[j]'(by simpa using hj) = l[j] := by
  rw [List.getElem_set_of_ne h]

theorem mul_row_spec (i : Std.Usize) (a b : u256.U256) (out0 : Array Std.U64 8#usize)
    (hi : i.val < 4) :
    u256.U256.mul_wide_loop0_loop0 { start := 0#usize, «end» := 4#usize } a b out0 i 0#u128
      ⦃ r => r.1 = a ∧ r.2.1 = b ∧ r.2.2.2.val < 2 ^ 64 ∧
        r.2.2.1.val[i.val + 4]'(by scalar_tac) = out0.val[i.val + 4]'(by scalar_tac) ∧
        limbs r.2.2.1.val + r.2.2.2.val * 2 ^ (64 * (i.val + 4)) =
          limbs out0.val + 2 ^ (64 * i.val) * (a.val[i.val]'(by scalar_tac)).val * toNat b ⦄ := by
  unfold u256.U256.mul_wide_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : core.ops.range.Range Std.Usize × u256.U256 × u256.U256 ×
      Array Std.U64 8#usize × Std.U128) => 4 - s.1.start.val)
    (inv := fun s => s.1.start.val ≤ 4 ∧ s.1.end = 4#usize ∧ s.2.1 = a ∧ s.2.2.1 = b ∧
      s.2.2.2.2.val < 2 ^ 64 ∧
      s.2.2.2.1.val[i.val + 4]'(by scalar_tac) = out0.val[i.val + 4]'(by scalar_tac) ∧
      limbs s.2.2.2.1.val + s.2.2.2.2.val * 2 ^ (64 * (i.val + s.1.start.val)) =
        limbs out0.val + 2 ^ (64 * i.val) * (a.val[i.val]'(by scalar_tac)).val *
          limbs (b.val.take s.1.start.val))
  · rintro ⟨⟨j, e⟩, a', b', out, c⟩ ⟨hj, rfl, rfl, rfl, hc, hframe, hinv⟩
    simp only at *
    unfold u256.U256.mul_wide_loop0_loop0.body
    step as ⟨o, it', ho, hend⟩
    by_cases hj' : j.val < 4
    · rw [ite_eq_left (by simpa using hj')] at ho
      obtain ⟨rfl, hs⟩ := ho
      have hxb := (a'.val[i.val]'(by scalar_tac)).hBounds
      have hyb := (b'.val[j.val]'(by scalar_tac)).hBounds
      have hzb := (out.val[i.val + j.val]'(by scalar_tac)).hBounds
      simp only [UScalarTy.U64_numBits_eq] at hxb hyb hzb
      simp only
      step as ⟨x, hx⟩
      step as ⟨x1, hx1⟩
      step as ⟨y, hy⟩
      step as ⟨y1, hy1⟩
      have ex : x1.val = x.val := by rw [hx1, U64.cast_U128_val_eq]
      have ey : y1.val = y.val := by rw [hy1, U64.cast_U128_val_eq]
      rw [← hx] at hxb
      rw [← hy] at hyb
      have hxy : x.val * y.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      step as ⟨xy, hxy'⟩
      step as ⟨k, hk⟩
      step as ⟨z, hz⟩
      step as ⟨z1, hz1⟩
      have ez : z1.val = z.val := by rw [hz1, U64.cast_U128_val_eq]
      have hzb' : z.val < 2 ^ 64 := by rw [hz]; simpa [hk] using hzb
      step as ⟨xyz, hxyz⟩
      step as ⟨t, ht⟩
      step as ⟨d, hd⟩
      step as ⟨out', hout⟩
      step as ⟨c', hc'⟩
      have ed : d.val = t.val % 2 ^ 64 := by rw [hd, UScalar.cast_val_eq]; rfl
      rw [Nat.shiftRight_eq_div_pow] at hc'
      have htb := t.hBounds
      simp only [UScalarTy.U128_numBits_eq] at htb
      have hset := limbs_set out.val k.val d (by simp; omega)
      rw [← hz, hk] at hset
      have hP : (2:Nat) ^ (64 * (i.val + j.val)) = 2 ^ (64 * i.val) * 2 ^ (64 * j.val) := by
        rw [Nat.mul_add, Nat.pow_add]
      rw [hP] at hset hinv
      refine ⟨by omega, hend, by omega, ?_, ?_, by omega⟩
      · rw [← hframe]
        simp only [hout, Array.set_val_eq]
        exact getElem_set_off _ (by omega) _
      · rw [hs, hout, Array.set_val_eq, limbs_take_succ _ _ (by simp; omega), ← hy, ← hx,
          show 64 * (i.val + (j.val + 1)) = 64 * (i.val + j.val) + 64 by omega, Nat.pow_add, hP, hk]
        rw [← hx] at hinv
        rw [ex, ey] at hxy'
        exact mul_carry hinv hset (by omega)
    · rw [ite_eq_right (by simpa using hj')] at ho
      obtain ⟨rfl, -⟩ := ho
      have h4 : j.val = 4 := by omega
      rw [h4, List.take_of_length_le (by simp)] at hinv
      exact (WP.spec_ok _).mpr ⟨rfl, rfl, hc, hframe, hinv⟩
  · simp [limbs]

theorem len8 (x : Array Std.U64 8#usize) : x.val.length = 8 := by scalar_tac

theorem limbs_halves : ∀ (l : List Std.U64) (h : l.length = 8),
    limbs [l[4], l[5], l[6], l[7]] * 2 ^ 256 + limbs [l[0], l[1], l[2], l[3]] = limbs l
  | [_, _, _, _, _, _, _, _], _ => by simp [limbs]; omega

@[step]
theorem mul_wide_spec (a b : u256.U256) :
    u256.U256.mul_wide a b ⦃ hi lo => toNat hi * 2 ^ 256 + toNat lo = toNat a * toNat b ⦄ := by
  have hb := toNat_lt b
  have loop_spec : u256.U256.mul_wide_loop0 { start := 0#usize, «end» := 4#usize } a b
      (Array.repeat 8#usize 0#u64) ⦃ out => limbs out.val = toNat a * toNat b ⦄ := by
    unfold u256.U256.mul_wide_loop0
    apply loop.spec_decr_nat
      (measure := fun (s : core.ops.range.Range Std.Usize × u256.U256 × u256.U256 ×
        Array Std.U64 8#usize) => 4 - s.1.start.val)
      (inv := fun s => s.1.start.val ≤ 4 ∧ s.1.end = 4#usize ∧ s.2.1 = a ∧ s.2.2.1 = b ∧
        limbs s.2.2.2.val = limbs (a.val.take s.1.start.val) * toNat b)
    · rintro ⟨⟨i, e⟩, a', b', out⟩ ⟨hi, rfl, rfl, rfl, hinv⟩
      simp only at *
      unfold u256.U256.mul_wide_loop0.body
      step as ⟨o, it', ho, hend⟩
      by_cases hi' : i.val < 4
      · rw [ite_eq_left (by simpa using hi')] at ho
        obtain ⟨rfl, hs⟩ := ho
        simp only
        step with mul_row_spec as ⟨a1, b1, out1, c, ha1, hb1, hc, hframe, hrow⟩
        step as ⟨k, hk⟩
        step as ⟨c', hc'⟩
        step as ⟨out', hout⟩
        subst ha1 hb1
        have ec : c'.val = c.val := by
          rw [hc', UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt hc
        -- The limb that takes the carry was still zero.
        have hlt : limbs out.val < 2 ^ (64 * (i.val + 4)) := by
          have h1 := limbs_lt (a1.val.take i.val)
          rw [List.length_take_of_le (by simp; omega)] at h1
          rw [hinv, Nat.mul_add, Nat.pow_add]
          exact Nat.mul_lt_mul'' h1 hb
        have hzero : (out1.val[i.val + 4]'(by scalar_tac)).val = 0 := by
          rw [hframe, limb_eq, Nat.div_eq_of_lt hlt, Nat.zero_mod]
        have hset := limbs_set out1.val k.val c' (by simp; omega)
        simp only [hk] at hset
        rw [hzero, Nat.mul_zero, Nat.add_zero, ec, Nat.mul_comm _ c.val, hrow] at hset
        refine ⟨by omega, hend, rfl, rfl, ?_, by omega⟩
        rw [hout, Array.set_val_eq, hk, hset, hs, limbs_take_succ _ _ (by simp; omega), hinv,
          Nat.add_mul]
      · rw [ite_eq_right (by simpa using hi')] at ho
        obtain ⟨rfl, -⟩ := ho
        have h4 : i.val = 4 := by omega
        rw [h4, List.take_of_length_le (by simp)] at hinv
        exact (WP.spec_ok _).mpr hinv
    · simp [limbs, Array.repeat]
  unfold u256.U256.mul_wide
  step as ⟨out, hout⟩
  step*
  rw [← hout, ← limbs_halves out.val (len8 out)]
  simp_all [toNat, Array.make]

end RulesAeneas
