import MonetaryInvariants.MonetarySpec

namespace MonetaryInvariants

/-- Verified Constitutional Invariant: `conservation_of_value`. -/
theorem conservation_of_value : ConservationOfValueStmt := by
  intro t hValid
  unfold ValidValueTransition at hValid
  exact ⟨Nat.le_of_eq hValid, Nat.le_of_eq (Eq.symm hValid)⟩

/-- Verified Constitutional Invariant: `supply_cap_bound`. -/
theorem supply_cap_bound : SupplyCapBoundStmt := by
  intro s hValid
  unfold ValidEmissionStep at hValid
  exact ⟨Nat.le_trans (Nat.le_add_right s.circulatingSupply s.nextBlockSubsidy) hValid, hValid⟩

/-- Verified Constitutional Invariant: `no_double_spend`. -/
theorem no_double_spend : NoDoubleSpendStmt := by
  intro st id hValid hIn
  exact ⟨hValid.1 id hIn, by simp [hValid.2.count, hIn]⟩

/-! ## Refutations (L-261216-qzii) -/

/-- Checking only that outputs do not exceed inputs plus subsidy lets value vanish. -/
theorem inequality_fails_conservation :
    ¬ ConservationOfValueFor (fun t => t.outputs.sum ≤ t.inputs.sum + t.subsidy) := by
  intro h
  exact absurd (h ⟨[1], 0, []⟩ (by decide)).2 (by decide)

/-- Checking the supply before the subsidy is added passes the cap. -/
theorem late_check_fails_supply_cap :
    ¬ SupplyCapBoundFor (fun s => s.circulatingSupply ≤ s.supplyCap) := by
  intro h
  exact absurd (h ⟨1, 1, 1⟩ (by decide)).2 (by decide)

/-- Checking history only accepts one ID twice in a batch. -/
theorem history_only_fails_no_double_spend :
    ¬ NoDoubleSpendFor (fun st => ∀ id, id ∈ st.newSpendIds → id ∉ st.spentIds) := by
  intro h
  exact absurd (h ⟨[], [1, 1]⟩ 1 (by simp) (by simp)).2 (by decide)

/-- Checking the batch only accepts an ID spent in an earlier block. -/
theorem batch_only_fails_no_double_spend :
    ¬ NoDoubleSpendFor (fun st => st.newSpendIds.Nodup) := by
  intro h
  exact absurd (h ⟨[1], [1]⟩ 1 (by simp) (by simp)).1 (by decide)

end MonetaryInvariants
