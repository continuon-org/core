-- The pool answers at once. Each tip allows one more check at the own node.
-- The first check needs no tip. Together with the elapsed-time bounds, this
-- gives twice the charged time at most 2 * patience + run_.
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option veil.smt.timeout 60
set_option veil.smt.trust false
set_option veil.solver "grind+smt"

assumption [configuration]
  hostilePools = 0 ∧ tips + 1 ≤ 2 * patience ∧ slow = 1 ∧ longest = 2 ∧
  noWaits = false ∧ noEnd = false ∧ poolBlamesNode = false ∧ ownBanked = false ∧
  nodeIsPools = false ∧ awayIsPools = false ∧ solvedIsPools = false ∧ pauseCounts = false ∧
  lateIsPools = false ∧ solvedLasts = false

-- A solved block uses a tip until the own node has it.
invariant [tip_budget] newTips ≤ tips
invariant [no_work_since] since → ¬ work
invariant [no_work_move] moved → ¬ work
invariant [no_work_solve] solved → ¬ work
invariant [no_work_pause] paused → ¬ work
invariant [away_wait] away → ¬ since
invariant [matching_send] sending → due
invariant [at_rest] at_ = rest → call_ = 0
invariant [part_of_wait] since → call_ ≤ sinceFor
-- A tip can make a share old during the question. It cannot start a second check.
invariant [share_budget] shareFor ≤ (if share ∧ checking then 1 else 0)
invariant [call_budget]
  idle + (if since then sinceFor else call_) + (if solved then 1 else 0) ≤ newTips + (if checked then 1 else 0)
invariant [wait_budget] before + idleFor + (if solved then 1 else 0) ≤ newTips + (if checked then 1 else 0)
invariant [bad_budget] bad + (if solved then 1 else 0) ≤ newTips + (if checked then 1 else 0)
invariant [call_elapsed] idle + (if since then sinceFor else call_) ≤ run_
invariant [wait_elapsed] before + idleFor ≤ run_
-- The node may have returned before the miner learns of it. Reserve one
-- uncharged check in the next question for each failed call.
invariant [bad_elapsed]
  bad + (if away ∧ (at_ = rest ∨ ¬ checking) then 1 else 0) ≤ run_ + failed

#gen_spec

-- Check that the assumptions admit every advertised choice of limits.
theorem honest_limits (ticks tips pauses fails patience : Nat) (h : tips + 1 ≤ 2 * patience) :
    Assumptions (Theory phase_IndT) phase_IndT {
      hostilePools := 0, ticks, tips, pauses, fails, patience, slow := 1, longest := 2,
      noWaits := false, noEnd := false, poolBlamesNode := false, ownBanked := false,
      nodeIsPools := false, awayIsPools := false, solvedIsPools := false, pauseCounts := false,
      lateIsPools := false, solvedLasts := false } := by
  repeat' apply And.intro
  all_goals first | rfl | assumption

-- Split the clock into its three phases before doing arithmetic. The break
-- cannot charge an idle honest wait, the pool spends at most one check, and
-- a tick at the own node is outside pool time.
prove_veil_invariant_goal tick share_budget using wp by
  rcases hinv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, hshare, -⟩
  rcases phase_Enum.complete st.at_ with h | h | h <;> grind

prove_veil_invariant_goal tick call_budget using wp by
  rcases hinv with ⟨-, -, -, -, hsince, -, -, -, -, -, -, -, -, hcall, -⟩
  rcases phase_Enum.complete st.at_ with h | h | h <;> grind

prove_veil_invariant_goal tick wait_budget using wp by
  rcases hinv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hwait, -⟩
  rcases phase_Enum.complete st.at_ with h | h | h <;> grind

#check_invariants
