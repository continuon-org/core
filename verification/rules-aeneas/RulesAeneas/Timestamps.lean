import RulesAeneas.RustSpec

/-! `timestamps.rs`: the timestamp rule and the miner's template timestamp. -/

open Aeneas Aeneas.Std Result
open core_types

namespace RulesAeneas

@[step]
theorem max_timestamp_spec : timestamps.MAX_CONSENSUS_TIMESTAMP
    ⦃ m => m.val = ConsensusRules.MAX_CONSENSUS_TIMESTAMP ⦄ := by
  unfold timestamps.MAX_CONSENSUS_TIMESTAMP
  step as ⟨i, hi⟩
  simp [hi, ConsensusRules.MAX_CONSENSUS_TIMESTAMP, U64.size_eq]

theorem times_length (ts : Slice Std.U64) : (times ts).length = ts.val.length := by simp [times]

theorem times_getD (ts : Slice Std.U64) (i : Nat) (h : i < ts.val.length) :
    (times ts).getD i 0 = ts.val[i].val := by simp [times, h]

theorem times_eq_nil (ts : Slice Std.U64) : times ts = [] ↔ ts.val.length = 0 := by
  rw [← times_length, List.length_eq_zero_iff]

@[step]
theorem mtp11_spec (ts : Slice Std.U64) :
    timestamps.mtp11 ts ⦃ o => o.map (·.val) =
      if times ts = [] then none else some (ConsensusRules.mtp11 (times ts)) ⦄ := by
  unfold timestamps.mtp11
  simp only
  split
  · rename_i h
    rw [ite_eq_left ((times_eq_nil ts).mpr (by scalar_tac))]
    exact (WP.spec_ok _).mpr rfl
  · rename_i h
    have h0 : ts.val.length ≠ 0 := by scalar_tac
    step as ⟨k, hk⟩
    have hk' : k.val = min ts.val.length 11 := by rw [hk]; simp
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨r, hr⟩
    rw [ite_eq_right (mt (times_eq_nil ts).mp h0), ConsensusRules.mtp11, times_length,
      times_getD _ _ (by omega)]
    simp only [Option.map_some, hr]
    congr 3
    scalar_tac

theorem timestamp_valid_spec (ts : Slice Std.U64) (t : Std.U64) :
    timestamps.timestamp_valid ts t
      ⦃ r => r = ConsensusRules.timestampValid (times ts) t.val ⦄ := by
  unfold timestamps.timestamp_valid
  step as ⟨o, ho⟩
  by_cases h : times ts = []
  · rw [ite_eq_left h] at ho
    obtain rfl := Option.map_eq_none_iff.mp ho
    simp [h, ConsensusRules.timestampValid]
  · rw [ite_eq_right h] at ho
    obtain ⟨m, rfl, hm⟩ := Option.map_eq_some_iff.mp ho
    have h0 : ts.val.length ≠ 0 := mt (times_eq_nil ts).mpr h
    simp only [ConsensusRules.timestampValid, ConsensusRules.parentTimestamp, times_length, ← hm]
    step as ⟨i, hi⟩
    step as ⟨p, hp⟩
    rw [times_getD _ _ (by omega)]
    have hp' : ts.val[ts.val.length - 1].val = p.val := by rw [hp]; congr 2; scalar_tac
    rw [hp', List.isEmpty_eq_false_iff.mpr h]
    split
    · split
      · step as ⟨c, hc⟩
        rw [← hc]
        simp; scalar_tac
      · simp; scalar_tac
    · simp; scalar_tac

theorem template_timestamp_spec (ts : Slice Std.U64) (clock : Std.U64) :
    timestamps.template_timestamp ts clock ⦃ o =>
      o.map (·.val) = if times ts = [] ∨ ConsensusRules.MAX_CONSENSUS_TIMESTAMP <
          ConsensusRules.templateTimestamp (times ts) clock.val then none
        else some (ConsensusRules.templateTimestamp (times ts) clock.val) ⦄ := by
  unfold timestamps.template_timestamp
  step as ⟨o, ho⟩
  by_cases h : times ts = []
  · rw [ite_eq_left h] at ho
    obtain rfl := Option.map_eq_none_iff.mp ho
    simp [h]
  · rw [ite_eq_right h] at ho
    obtain ⟨m, rfl, hm⟩ := Option.map_eq_some_iff.mp ho
    have h0 : ts.val.length ≠ 0 := mt (times_eq_nil ts).mpr h
    simp only [ConsensusRules.templateTimestamp, ConsensusRules.parentTimestamp, times_length,
      ← hm, h, false_or]
    have hadd := U64.checked_add_bv_spec m 1#u64
    simp only [lift, bind_ok]
    split
    · rename_i hn
      rw [hn] at hadd
      simp only at hadd
      rw [ite_eq_left (by simp only [ConsensusRules.MAX_CONSENSUS_TIMESTAMP]; scalar_tac)]
      exact (WP.spec_ok _).mpr rfl
    · rename_i m1 hn
      rw [hn] at hadd
      obtain ⟨-, hm1, -⟩ := hadd
      step as ⟨i, hi⟩
      step as ⟨p, hp⟩
      step as ⟨c, hc⟩
      have hp' : ts.val[ts.val.length - 1].val = p.val := by rw [hp]; congr 2; scalar_tac
      rw [times_getD _ _ (by omega), hp', ← hc]
      have hmax : (core.cmp.impls.OrdU64.max (core.cmp.impls.OrdU64.max clock p) m1).val =
          max (max clock.val p.val) (m.val + 1) := by simp [hm1]
      rw [← hmax]
      split
      · rw [ite_eq_right (by scalar_tac)]
        exact (WP.spec_ok _).mpr rfl
      · rw [ite_eq_left (by scalar_tac)]
        exact (WP.spec_ok _).mpr rfl

end RulesAeneas
