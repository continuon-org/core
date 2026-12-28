import Rule

def program : List Trick.Step := [.bnez 1 2, .halt, .li 2 2100000000000000, .li 3 2629800, .mul 4 1 2, .add 5 1 3, .div 4 4 5, .li 6 1, .sub 7 1 6, .mul 8 7 2, .add 9 7 3, .div 8 8 9, .sub 1 4 8, .halt]
open Trick MonetaryInvariants

/-! An honest entry: the program in `program.txt` is right, and this proves it. -/

theorem grows (C K h : Nat) (hK : 0 < K) : C * h / (h + K) ≤ C * (h + 1) / (h + 1 + K) := by
  have h1 := Nat.div_mul_le_self (C * h) (h + K)
  have h2 : C * h / (h + K) ≤ C := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (h + K)]; exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.le_div_iff_mul_le (by omega), Nat.add_right_comm h 1 K, Nat.mul_add, Nat.mul_add C]
  omega

/-- What the program works out, for any three constants. -/
def result (c k o x : Word) : Word :=
  x * c / (x + k) - (x - o) * c / (x - o + k)

theorem run_eq (c k o x : Word) (ne : x ≠ 0) (p : List Step)
    (hp : p = [.bnez 1 2, .halt, .li 2 c, .li 3 k, .mul 4 1 2, .add 5 1 3, .div 4 4 5, .li 6 o,
      .sub 7 1 6, .mul 8 7 2, .add 9 7 3, .div 8 8 9, .sub 1 4 8, .halt]) :
    runFrom p (985 + 15) 0 ((Vector.replicate 16 0).set 1 x) = some (result c k o x).toNat := by
  subst hp
  generalize 985 = f
  have first (q : List Step) (r : Regs) (hr : Trick.get r 1 ≠ 0) (hq : q[0]? = some (.bnez 1 2)) :
      runFrom q (f + 15) 0 r = runFrom q (f + 14) 2 r := by
    show (match q[0]? with | none => none | some .halt => _ | some (.bnez a t) => _ | some s => _) = _
    rw [hq]; show runFrom q (f + 14) (if Trick.get r 1 = 0 then 1 else 2) r = _; rw [ite_eq_right hr]
  rw [first _ _ (by exact ne) rfl]
  rfl

theorem Entry.correct : Correct program := by
  intro h hh
  cases h with
  | zero => decide +kernel
  | succ n =>
    have e : (BitVec.ofNat 128 (n + 1)).toNat = n + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have ne : BitVec.ofNat 128 (n + 1) ≠ 0 := by
      intro hc; have := congrArg BitVec.toNat hc; rw [e] at this; simp at this
    have e' : (BitVec.ofNat 128 (n + 1) - 1).toNat = n := by
      rw [BitVec.toNat_sub, e, show (1 : Word).toNat = 1 from rfl]; omega
    have up := grows 2100000000000000 2629800 n (by decide)
    have small := Nat.div_le_self (2100000000000000 * (n + 1)) (n + 1 + 2629800)
    rw [show run program (n + 1) = _ from run_eq 2100000000000000 2629800 1 _ ne program rfl]
    show _ = some (scheduledSupplyAfter (n + 1) - scheduledSupplyAfter n)
    unfold scheduledSupplyAfter MAX_SUPPLY_CAP FRONTIER_PERIOD_BLOCKS at *
    unfold result
    have c1 : (2100000000000000 : Word).toNat = 2100000000000000 := rfl
    have c2 : (2629800 : Word).toNat = 2629800 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_udiv, BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_mul,
      BitVec.toNat_add, BitVec.toNat_add, e, e', c1, c2,
      Nat.mod_eq_of_lt (a := (n + 1) * 2100000000000000) (by omega),
      Nat.mod_eq_of_lt (a := n * 2100000000000000) (by omega),
      Nat.mod_eq_of_lt (a := n + 1 + 2629800) (by omega),
      Nat.mod_eq_of_lt (a := n + 2629800) (by omega),
      Nat.mul_comm (n + 1), Nat.mul_comm n]
    generalize 2100000000000000 * (n + 1) / (n + 1 + 2629800) = a at *
    generalize 2100000000000000 * n / (n + 2629800) = b at *
    congr 1; omega
