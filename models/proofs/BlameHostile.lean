-- A dishonest pool can take both ticks of every answer. The substantive
-- claim here is idle_is_noticed while neither fault flag has been set.
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option veil.smt.trust false
set_option veil.solver "grind"

assumption [configuration]
  hostilePools = 1 ∧ slow = 1 ∧ longest = 2 ∧
  noWaits = false ∧ noEnd = false ∧ poolBlamesNode = false ∧ ownBanked = false ∧
  nodeIsPools = false ∧ awayIsPools = false ∧ solvedIsPools = false ∧ pauseCounts = false ∧
  lateIsPools = false ∧ solvedLasts = false

-- An unanswered call can cost two ticks. Hold a pause's allowance in reserve
-- while the call is outstanding. At rest reserve one tick for a possible break.
invariant [away_wait] away → ¬ since
invariant [matching_send] sending → due
invariant [no_work_pause] paused → ¬ work
invariant [no_banking] own < 1
invariant [answer_limit] answer ≤ 2
invariant [charged_call] call_ ≤ answer
invariant [rest_call] at_ = rest → call_ = 0 ∧ answer = 0
invariant [earlier_idle] before ≤ idle
invariant [work_clock] work → idleFor = 0
invariant [solve_clock] solved → sending ∧ idleFor = 0
-- The pool can take two ticks after the node returns but before the miner
-- knows it. Reserve the unused part of this answer as long as away holds.
invariant [from_last_job] open_ →
  bad + (if away then 2 else 0) ≤
  before + idleFor + losses + (if work then 1 else 0) + 2 * failed + (if away then answer else 0)
invariant [from_last_charge] open_ →
  bad + (if away then 2 else 0) + (if paused ∧ at_ ≠ rest then 2 else 0) ≤
  idle + (if since then sinceFor else call_) + losses + (if work then 1 else 0) +
  2 * (pausesDone + 2 * failed) + (if away then answer else 0)
invariant [reserve] open_ →
  2 * (bad + (if paused ∧ at_ ≠ rest then 2 else 0) + (if at_ = rest ∧ since ∧ ¬ rested ∧ ¬ work then 1 else 0)) ≤
  2 * patience + run_ + 2 * (losses + 1 + 2 * (pausesDone + 2 * failed) + (if at_ = rest then 0 else answer))

#gen_spec

-- Check that the assumptions admit every advertised choice of limits.
theorem hostile_limits (ticks tips pauses fails patience : Nat) :
    Assumptions (Theory phase_IndT) phase_IndT {
      hostilePools := 1, ticks, tips, pauses, fails, patience, slow := 1, longest := 2,
      noWaits := false, noEnd := false, poolBlamesNode := false, ownBanked := false,
      nodeIsPools := false, awayIsPools := false, solvedIsPools := false, pauseCounts := false,
      lateIsPools := false, solvedLasts := false } := by
  repeat' apply And.intro
  all_goals rfl

-- Expose the enum's distinctness when a change of phase starts or ends
-- an answer. This follows from Veil's phase type for every instance.
private theorem different_phases {phase : Type} (e : phase_EnumClass phase) :
    e.rest ≠ e.pool ∧ e.rest ≠ e.own_node ∧ e.pool ≠ e.own_node := by
  have hd := e.distinct
  simp only [distinctN_cons, List.mem_cons, List.not_mem_nil] at hd
  grind

prove_veil_invariant_goal ask reserve using wp by
  rcases hinv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreserve⟩
  have hd := different_phases phase_Enum
  grind

-- Moving from the pool to the own node preserves the answer clock.
prove_veil_invariant_goal pool_answers idle_is_noticed using wp by
  rcases hinv with ⟨-, -, hidle, -⟩
  have hd := different_phases phase_Enum
  grind

prove_veil_invariant_goal pool_answers rest_call using wp by
  rcases hinv with ⟨-, -, -, -, -, -, -, -, -, hrest, -⟩
  have hd := different_phases phase_Enum
  grind

prove_veil_invariant_goal pool_answers from_last_charge using wp by
  rcases hinv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hcharge, -⟩
  have hd := different_phases phase_Enum
  grind

prove_veil_invariant_goal pool_answers reserve using wp by
  rcases hinv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreserve⟩
  have hd := different_phases phase_Enum
  grind

-- Only the pool can spend part of the reserved answer. At rest, a break
-- can use one tick and only when the card is waiting for work.
prove_veil_invariant_goal tick charged_call using wp by
  rcases hinv with ⟨-, -, -, -, -, -, -, -, hcall, hrest, -⟩
  have hd := different_phases phase_Enum
  rcases phase_Enum.complete st.at_ with h | h | h <;> grind

prove_veil_invariant_goal tick rest_call using wp by
  rcases hinv with ⟨-, -, -, -, -, -, -, -, -, hrest, -⟩
  have hd := different_phases phase_Enum
  rcases phase_Enum.complete st.at_ with h | h | h <;> grind

prove_veil_invariant_goal tick from_last_job using wp by
  rcases hinv with ⟨-, -, -, haway, hsend, -, -, -, -, -, -, -, -, hjob, -⟩
  have hd := different_phases phase_Enum
  rcases phase_Enum.complete st.at_ with h | h | h <;> grind

prove_veil_invariant_goal tick from_last_charge using wp by
  rcases hinv with ⟨-, -, -, haway, hsend, -, -, -, -, -, -, -, -, -, hcharge, -⟩
  have hd := different_phases phase_Enum
  rcases phase_Enum.complete st.at_ with h | h | h <;> grind

prove_veil_invariant_goal tick reserve using wp by
  rcases hinv with ⟨-, -, -, haway, hsend, -, -, -, -, -, -, -, -, -, -, hreserve⟩
  have hd := different_phases phase_Enum
  rcases phase_Enum.complete st.at_ with h | h | h <;> grind

prove_veil_invariant_goal tick idle_is_noticed using wp by
  rcases hinv with ⟨-, -, -, haway, hsend, -, -, hanswer, -, -, -, -, -, -, -, hreserve⟩
  have hd := different_phases phase_Enum
  rcases phase_Enum.complete st.at_ with h | h | h <;> grind

#check_invariants
