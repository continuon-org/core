module

public import Veil

/-! First sync, docs/p2p-wire.md §8 and crates/node/src/p2p/blocks.rs (press, expire, added).
SyncRun checks progress with a fixed timer. Here we check the variable clock for a single
missing block. Changing the block, an answer by its holder or a cancellation ends the episode.

The clock starts within the 2 to 94 second bounds. Moving from watch to backup never
restarts it. At the first ordinary pressure we either preserve the earlier backup's grace at
chain end or take the earlier of the two deadlines. We also check the adaptive base.

Time advances by arbitrary nonnegative nanoseconds. The measured time per block in whole
milliseconds (or unknown) and whether an idle peer can wait are inputs. This leaves out
supplier selection, the speed estimator, the separate silence check and total sync time.
The horizon bounds only the finite searches. The proof holds for every horizon. -/

set_option veil.smt.timeout 60
set_option veil.smt.trust false
set_option veil.solver "grind+smt"
veil module SyncTimer
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
type reading
immutable function deltaNs : reading → Nat
immutable function blockMs : reading → Nat
immutable individual horizon : Nat
immutable individual restart : Bool    -- planted: allow a fresh 94 s on the second request
immutable individual keepLong : Bool   -- planted: ignore a shorter ordinary deadline

individual pending : Bool
individual kept : Bool
individual base : Nat
individual now : Nat
individual armed : Bool
individual started : Nat
individual untilNs : Nat
individual byIdle : Bool
individual revised : Bool
individual prior : Nat
individual ordinary : Nat

#gen_state

assumption [no_mistake] ¬ restart ∧ ¬ keepLong
after_init {
  base := 2000000000
  now := 0
  armed := false
  byIdle := false
  pending := false
  kept := false
  started := 0
  untilNs := 0
  revised := false
  prior := 0
  ordinary := 0
}

action elapse (delta : reading) {
  require now + deltaNs delta ≤ horizon
  now := now + deltaNs delta
}

-- An answer by the target, disconnect, or replacement of the tracked stall.
action clear_timer {
  armed := false
  byIdle := false
  pending := false
  kept := false
  revised := false
}

action stored {
  let reduced := base * 85 / 100
  base := if reduced ≤ 2000000000 then 2000000000 else reduced
}

action expire {
  require armed ∧ now ≥ untilNs
  armed := false
  byIdle := false
  pending := false
  kept := false
  revised := false
  base := if base * 2 ≤ 64000000000 then base * 2 else 64000000000
}

-- 'idle' means idle-only. Ordinary pressure wins if both apply.
action press (idle : Bool) (watch : Bool) (atEnd : Bool) (known : Bool) (sample : reading) {
  require ¬ armed ∨ now < untilNs
  let ms := blockMs sample
  let least := if idle then 94000000000 else if atEnd then 20000000000 else 2000000000
  let lower := if least ≤ base then base else least
  let raw := if ms * 2000000 ≤ lower then lower else ms * 2000000
  let duration := if known ∧ raw ≤ 94000000000 then raw else 94000000000
  if ¬ armed then
    armed := true
    started := now
    untilNs := now + duration
    byIdle := idle
    pending := idle && watch
    kept := false
    revised := false
  else
    if byIdle ∧ ¬ idle then
      if pending ∨ ¬ atEnd then
        prior := untilNs
        ordinary := now + duration
        untilNs := if keepLong ∨ untilNs ≤ now + duration then untilNs else now + duration
        revised := true
      else
        kept := true
      byIdle := false
      pending := false
    else
      if pending ∧ ¬ watch then
        if restart then
          untilNs := now + 94000000000
        pending := false
}

safety [bounded_base] 2000000000 ≤ base ∧ base ≤ 64000000000
safety [bounded_deadline] armed → started + 2000000000 ≤ untilNs ∧ untilNs ≤ started + 94000000000
safety [idle_grace] armed → byIdle → untilNs = started + 94000000000
safety [revised_deadline] revised → untilNs ≤ prior ∧ untilNs ≤ ordinary ∧ (untilNs = prior ∨ untilNs = ordinary)
safety [watch_clock] pending → armed ∧ byIdle ∧ untilNs = started + 94000000000
safety [kept_deadline] kept → armed ∧ ¬ byIdle ∧ ¬ revised ∧ untilNs = started + 94000000000

invariant [time_order] armed → started ≤ now
invariant [origin] revised → armed ∧ ¬ byIdle ∧ prior = started + 94000000000

#gen_spec

#check_invariants

-- One second per tick, half a second per block or unknown. The second search
-- also reaches expiry, backoff and a new timer. Both mistakes must be caught.
#model_check interpreted { reading := Fin 1 } { deltaNs := fun _ => 1000000000, blockMs := fun _ => 500, horizon := 1000000000, restart := false, keepLong := false }
#model_check interpreted { reading := Fin 1 } { deltaNs := fun _ => 1000000000, blockMs := fun _ => 500, horizon := 2000000000, restart := false, keepLong := false }
end SyncTimer
