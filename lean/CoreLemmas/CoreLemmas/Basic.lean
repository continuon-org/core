namespace CoreLemmas

/-- Recursive sum of natural-number monetary amounts. -/
def sumAmounts : List Nat → Nat
  | [] => 0
  | v :: vs => v + sumAmounts vs

theorem sumAmounts_nil : sumAmounts [] = 0 := rfl

theorem sumAmounts_cons (v : Nat) (vs : List Nat) :
    sumAmounts (v :: vs) = v + sumAmounts vs := rfl

theorem sumAmounts_append (xs ys : List Nat) :
    sumAmounts (xs ++ ys) = sumAmounts xs + sumAmounts ys := by
  induction xs with
  | nil => simp [sumAmounts]
  | cons x xs ih => simp [sumAmounts, ih, Nat.add_assoc]

/-- The same sum as the standard library's, which `MonetarySpec` uses. -/
theorem sumAmounts_eq_sum (xs : List Nat) : sumAmounts xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumAmounts, ih]

end CoreLemmas
