import MonetaryInvariants.JointSpendSpec

namespace JointSpend

theorem maximum_exact : MaximumStmt := by
  intro spent menu
  induction menu generalizing spent with
  | nil =>
    intro clean
    constructor
    · intro picked hp
      have e := List.sublist_nil.mp hp.1
      subst picked
      exact Nat.le_refl _
    · exact ⟨[], ⟨List.Sublist.slnil, by simpa using clean⟩, rfl⟩
  | cons o rest ih =>
    intro clean
    obtain ⟨skipBound, skipList, skipOK, skipCost⟩ := ih spent clean
    have skipFeasible : Feasible spent (o :: rest) skipList :=
      ⟨List.sublist_cons_iff.mpr (.inl skipOK.1), skipOK.2⟩
    constructor
    · intro picked hp
      rcases List.sublist_cons_iff.mp hp.1 with skip | ⟨tail, rfl, sub⟩
      · have bound := skipBound picked ⟨skip, hp.2⟩
        rw [maximum]
        split
        · exact Nat.le_trans bound (Nat.le_max_left _ _)
        · exact bound
      · have ok : ((spent ++ inputs o) ++ tail.flatMap inputs).Nodup := by
          simpa [List.append_assoc] using hp.2
        have fresh := List.Nodup.sublist (List.sublist_append_left _ _) ok
        have bound := (ih _ fresh).1 tail ⟨sub, ok⟩
        simp only [maximum, if_pos fresh, debit]
        exact Nat.le_trans (Nat.add_le_add_left bound _) (Nat.le_max_right _ _)
    · by_cases fresh : (spent ++ inputs o).Nodup
      · obtain ⟨_, takeList, takeOK, takeCost⟩ := ih _ fresh
        have takeFeasible : Feasible spent (o :: rest) (o :: takeList) :=
          ⟨List.sublist_cons_iff.mpr (.inr ⟨_, rfl, takeOK.1⟩),
            by simpa [List.append_assoc] using takeOK.2⟩
        simp only [maximum, if_pos fresh]
        rcases Nat.le_total (maximum spent rest)
            (o.price + o.fee + maximum (spent ++ inputs o) rest) with h | h
        · exact ⟨_, takeFeasible, by rw [debit, takeCost, Nat.max_eq_right h]⟩
        · exact ⟨_, skipFeasible, by rw [skipCost, Nat.max_eq_left h]⟩
      · exact ⟨_, skipFeasible, by simpa only [maximum, if_neg fresh] using skipCost⟩

theorem budget_iff : BudgetStmt := by
  intro paid limit spent old replacement clean
  obtain ⟨bound, witness, ok, cost⟩ := maximum_exact spent (old ++ replacement) clean
  constructor
  · exact fun h picked hp => Nat.le_trans (Nat.add_le_add_left (bound picked hp) paid) h
  · intro h
    rw [← cost]
    exact h witness ok

theorem retained_floor : RetainedStmt := by
  intro reserve paid spent menu clean funded
  obtain ⟨bound, witness, ok, cost⟩ := maximum_exact spent menu clean
  dsimp only
  constructor
  · intro picked hp
    have le := bound picked hp
    omega
  · exact ⟨witness, ok, by omega⟩

/-- Old offer A costs 17+1. One replacement uses A and the other uses B.
    Renewing A against a third independent output raises the maximum to 68.
    A settled A leaves only B exposed. Replay from the parent restores A. -/
theorem handover_cases :
    let old : Offer := ⟨1, [], 17, 1⟩
    let sameFunds : Offer := ⟨1, [], 16, 2⟩
    let other : Offer := ⟨2, [], 31, 1⟩
    let freshFunds : Offer := ⟨3, [], 16, 2⟩
    let menu := [old, sameFunds, other]
    maximum [] menu = 50 ∧ 1000 - maximum [] menu = 950 ∧
    maximum [] [old, freshFunds, other] = 68 ∧
    maximum [1] menu = 32 ∧ 18 + maximum [1] menu = 50 ∧
    19 + maximum [1] menu > 50 := by decide

/-- The first, largest single offer uses both inputs. The two smaller,
    disjoint offers together cost more. A repeated input is infeasible. -/
theorem overlapping_inputs :
    maximum [] [⟨1, [2], 39, 1⟩, ⟨1, [], 24, 1⟩, ⟨2, [], 24, 1⟩] = 50 ∧
    maximum [] [⟨1, [1], 49, 1⟩] = 0 := by decide

/-! ## Refutations (L-261216-qzii) -/

/-- The maximum computed without the fees. -/
def maximumWithoutFees (spent : List Nat) (menu : List Offer) : Nat :=
  maximum spent (menu.map fun o => { o with fee := 0 })

/-- One offer that costs only its fee. -/
def feeOnly : Offer := ⟨0, [], 0, 1⟩

private theorem fee_only_feasible : Feasible [] [feeOnly] [feeOnly] :=
  ⟨List.Sublist.refl _, by decide⟩

theorem no_fees_fails_maximum : ¬ MaximumFor maximumWithoutFees := by
  intro h
  exact absurd ((h [] [feeOnly] (by decide)).1 _ fee_only_feasible) (by decide)

theorem no_fees_fails_budget : ¬ BudgetFor maximumWithoutFees := by
  intro h
  exact absurd ((h 0 0 [] [] [feeOnly] (by decide)).1 (by decide) _ fee_only_feasible) (by decide)

theorem no_fees_fails_retained : ¬ RetainedFor maximumWithoutFees := by
  intro h
  exact absurd ((h 0 0 [] [feeOnly] (by decide) (by decide)).1 _ fee_only_feasible) (by decide)

end JointSpend
