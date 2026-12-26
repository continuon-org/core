import RulesAeneas.Emission
import RulesAeneas.DivRem
import RulesAeneas.NBits
import RulesAeneas.Codec
import RulesAeneas.Merkle
import RulesAeneas.Timestamps
import RulesAeneas.Work
import RulesAeneas.Asert

/-! The proofs of the statements in `RustSpec.lean`. -/

namespace RulesAeneas

theorem scheduled_supply_matches : ScheduledSupplyMatchesStmt :=
  fun h => returns (scheduled_supply_after_spec h)

theorem subsidy_matches : SubsidyMatchesStmt := fun h => returns (subsidy_at_height_spec h)

theorem div_rem_matches : DivRemMatchesStmt := fun n d => returns (div_rem_spec n d)

theorem mul_wide_matches : MulWideMatchesStmt := fun a b => returns (mul_wide_spec a b)

theorem next_target_matches : NextTargetMatchesStmt :=
  fun anchor height time => returns (next_target_spec anchor height time)

theorem compress_matches : CompressMatchesStmt := fun t => returns (compress_spec t)

theorem expand_matches : ExpandMatchesStmt := fun n => returns (expand_spec n)

theorem timestamp_valid_matches : TimestampValidMatchesStmt := fun ts t => by
  obtain ⟨_, h, rfl⟩ := returns (timestamp_valid_spec ts t)
  exact h

theorem template_timestamp_matches : TemplateTimestampMatchesStmt :=
  fun ts clock => returns (template_timestamp_spec ts clock)

theorem block_work_matches : BlockWorkMatchesStmt := fun t => returns (block_work_spec t)

theorem add_work_matches : AddWorkMatchesStmt := fun a w => returns (add_work_spec a w)

theorem compare_work_matches : CompareWorkMatchesStmt := fun a b => by
  obtain ⟨_, h, rfl⟩ := returns (compare_work_spec a b)
  exact h

theorem partial_compare_work_matches : PartialCompareWorkMatchesStmt := fun a b => by
  obtain ⟨_, h, rfl⟩ := returns (partial_compare_work_spec a b)
  exact h

theorem header_read_matches : HeaderReadMatchesStmt := fun r => returns (header_read_spec r)

theorem merkle_root_matches : MerkleRootMatchesStmt :=
  fun _ _ _ _ _ hh hr leaves => returns (merkle_root_spec hh hr leaves)

end RulesAeneas
