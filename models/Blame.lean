module

public import Veil

/-! When the graphics card miner leaves its pool for time without work, `docs/gpu-miner.md` §2: `try_job` and
`had_no_work` in `crates/mining-pool/src/miner.rs`, `serve_source` and `take_work` in `crates/gpu-miner/src/engine.rs`.

One thread asks the pool for a job, asks the miner's own node about it, and hands it to the card. Time is counted
in ticks. The own node may be slow, away, or have another tip at any time, and the owner may pause and go on at any time.

Claims
- An honest pool is never blamed, for time or for a late share.
- A dishonest pool that leaves the card idle for more than `patience`, half of the time, `slow` ticks for each new
  block and one answer for each pause is blamed as soon as its answer is there. An answer takes at most `longest` ticks.

ASSUMPTION: an honest pool answers at once with a job on the tip, and the own node needs one tick to check its
block after each new tip. That tick counts against the pool, because the pool chose the block. So a node that
hangs just then can make the miner leave an honest pool, as the document says.

The program still differs from this model in the last three of the constants below. The table in `README.md` says why.

Left out: refused shares, the check of the log, the limit of ten minutes without a job, the way in which a stop ends. -/

veil module Blame

enum phase = {rest, pool, own_node}

immutable individual hostilePools : Nat  -- 0: the pool is honest. 1: it is not
immutable individual ticks : Nat
immutable individual tips : Nat
immutable individual pauses : Nat
immutable individual patience : Nat
immutable individual slow : Nat
immutable individual longest : Nat
-- Planted mistakes. Earlier versions of the program had the first seven.
immutable individual noWaits : Bool       -- waits for good jobs do not count
immutable individual awayIsPools : Bool   -- time without the own node counts against the pool
immutable individual poolBlamesNode : Bool -- the pool can make a call to the node fail
immutable individual pauseUnseen : Bool   -- a pause that begins and ends during a call is not seen
immutable individual noEnd : Bool         -- an answer has no time limit as a whole
immutable individual nodeIsPools : Bool   -- the own node's time counts if the job is then not on the tip
immutable individual ownLost : Bool        -- a job that comes during a pause ends the account of the wait before it
-- The program still does these three.
immutable individual refusedAgain : Bool  -- the wait until the own node has taken a solved block counts against the pool
immutable individual freeEachTime : Bool  -- a short wait is free each time, not once for each new block
immutable individual lateIsPools : Bool   -- a share that waited for the own node counts as late

individual at_ : phase
individual work : Bool
individual paused : Bool
individual seen : Bool         -- `serve_source` has seen the pause
individual idleFor : Nat       -- since `State::without`
individual run_ : Nat          -- since `Miner::started`
individual idle : Nat
individual before : Nat
individual own : Nat
individual since : Bool        -- `Miner::without`
individual sinceFor : Nat
individual call_ : Nat         -- since `asked`
individual callOwn : Nat       -- the part of it that the own node took
individual checked : Bool      -- the own node has used its tick for the check of an honest pool's block
individual moved : Bool        -- the own node has had a new tip since `asked`
individual solved : Bool       -- the card has solved this block, and the own node has not taken it yet
individual rested : Bool
individual free : Bool         -- the short wait for this block has not been used
individual fault : Bool
individual lateFault : Bool
individual share : Bool        -- a share waits to be sent
individual shareFor : Nat
individual sharePool : Nat     -- the part of it that the pool took
individual bad : Nat           -- the truth: ticks in which the card was idle because of the pool
individual badBefore : Nat     -- `bad` at the last answer
individual clock : Nat
individual newTips : Nat
individual pausesDone : Nat

#gen_state

after_init {
  at_ := rest
  work := false
  paused := false
  seen := false
  idleFor := 0
  run_ := 0
  idle := 0
  before := 0
  own := 0
  since := false
  sinceFor := 0
  call_ := 0
  callOwn := 0
  checked := false
  moved := false
  solved := false
  rested := false
  free := true
  fault := false
  lateFault := false
  share := false
  shareFor := 0
  sharePool := 0
  bad := 0
  badBefore := 0
  clock := 0
  newTips := 0
  pausesDone := 0
}

ghost relation honest := hostilePools = 0
ghost relation open_ := ¬ fault ∧ ¬ lateFault

action ask {
  require open_ ∧ at_ = rest ∧ ¬ paused ∧ ¬ seen ∧ ¬ share
  require work → rested
  at_ := pool
  call_ := 0
  callOwn := 0
  moved := false
  rested := false
}

action pool_answers {
  require open_ ∧ at_ = pool
  at_ := own_node
}

-- Time passes only while somebody is waited for, or while the card works or is paused.
action tick {
  require open_ ∧ clock < ticks
  require at_ = rest → (seen ∧ paused) ∨ (work ∧ ¬ rested ∧ ¬ share)
  require at_ = pool → (if honest then paused ∨ ¬ checked else noEnd ∨ call_ < longest)
  clock := clock + 1
  checked := checked || (decide (at_ = pool) && !paused)
  let on := ¬ paused ∨ (pauseUnseen ∧ ¬ seen)
  run_ := run_ + (if on then 1 else 0)
  bad := bad + (if at_ = pool ∧ ¬ work ∧ ¬ paused ∧ ¬ solved then 1 else 0)
  rested := rested || (decide (at_ = rest) && work)
  idleFor := idleFor + (if ¬ work ∧ on then 1 else 0)
  sinceFor := sinceFor + (if since ∧ on then 1 else 0)
  call_ := call_ + (if at_ ≠ rest ∧ on then 1 else 0)
  own := own + (if at_ = own_node ∧ on then 1 else 0)
  callOwn := callOwn + (if at_ = own_node ∧ on then 1 else 0)
  shareFor := shareFor + (if share then 1 else 0)
  sharePool := sharePool + (if share ∧ at_ = pool ∧ ¬ paused then 1 else 0)
}

-- `try_job` with a good job, then `had_no_work` and `take_work`
action good_job {
  require open_ ∧ at_ = own_node ∧ ¬ moved
  let counted0 := if since then idle + (sinceFor - call_) else idle
  let had := if work ∨ paused then 0 else idleFor
  let time := min (had - own) run_
  let again := solved ∧ ¬ refusedAgain
  let counts := ¬ noWaits ∧ ¬ again ∧ (time > slow ∨ (¬ freeEachTime ∧ ¬ free ∧ time > 0))
  let now_ := if counts then counted0 + (time - (counted0 - before)) else counted0
  idle := now_
  before := (if paused ∧ ¬ ownLost then before else now_)
  badBefore := bad
  since := false
  sinceFor := 0
  own := (if paused ∧ ¬ ownLost then own else 0)
  at_ := rest
  if time > 0 ∧ ¬ solved then
    free := false
  if 2 * now_ > 2 * patience + run_ then
    fault := true
  else
    if ¬ paused ∧ ¬ solved then
      work := true
      rested := false
}

-- `try_job` without one: the pool is away, or its job is not on the tip
action no_job {
  require open_ ∧ at_ = own_node
  require honest → moved
  let all_ := if since then sinceFor else call_
  let time := if nodeIsPools then all_ else all_ - callOwn
  idle := idle + time
  badBefore := bad
  since := true
  sinceFor := 0
  at_ := rest
  if 2 * idle > 2 * patience + run_ then
    fault := true
}

-- The own node does not answer.
action node_away {
  require open_ ∧ at_ = own_node
  require (poolBlamesNode ∧ ¬ honest) ∨ callOwn > 0
  let time := if since then sinceFor else call_
  bad := (if callOwn > 0 then badBefore else bad)
  badBefore := (if callOwn > 0 then badBefore else bad)
  since := true
  sinceFor := 0
  at_ := rest
  if awayIsPools then
    idle := idle + time
    if 2 * idle > 2 * patience + run_ then
      fault := true
  else
    own := (own - callOwn) + time
    run_ := run_ - time
}

-- Somebody else's block, or the own one once the own node has it
action new_tip {
  require open_ ∧ (newTips < tips ∨ solved)
  newTips := newTips + (if solved then 0 else 1)
  idleFor := (if work ∨ (solved ∧ ¬ refusedAgain) then 0 else idleFor)
  own := (if solved ∧ ¬ refusedAgain then 0 else own)
  work := false
  solved := false
  moved := true
  free := true
  checked := false
  if share then
    share := false
    if (if lateIsPools then shareFor else sharePool) > slow then
      lateFault := true
}

action solve {
  require open_ ∧ work ∧ newTips < tips
  newTips := newTips + 1
  work := false
  idleFor := 0
  solved := true
}

-- In a tie of two blocks, a pool can move the own node from one to the other.
action pool_changes_tip {
  require open_ ∧ ¬ honest ∧ work ∧ at_ = pool
  work := false
  idleFor := 0
}

action find_share {
  require open_ ∧ work ∧ at_ ≠ rest ∧ ¬ share
  share := true
  shareFor := 0
  sharePool := 0
}

action send_share {
  require open_ ∧ share ∧ at_ = rest
  share := false
}

action pause {
  require open_ ∧ ¬ paused ∧ pausesDone < pauses
  pausesDone := pausesDone + 1
  paused := true
  if work then
    idleFor := 0
  work := false
}

action see_pause {
  require open_ ∧ paused ∧ ¬ seen ∧ at_ = rest
  seen := true
}

action resume {
  require open_ ∧ paused
  paused := false
}

action go_on {
  require open_ ∧ seen ∧ ¬ paused ∧ at_ = rest
  seen := false
  since := false
  sinceFor := 0
  idleFor := (if pauseUnseen then 0 else idleFor)
}

safety [honest_not_blamed] honest → ¬ fault
safety [honest_shares_not_blamed] honest → ¬ lateFault
safety [idle_is_noticed] open_ → 2 * bad ≤ 2 * patience + run_ + 2 * slow * (newTips + 1) + 2 * longest * pausesDone + 2 * (if at_ = rest then 0 else min call_ longest)

#gen_spec
-- An honest pool, then a dishonest one. Each mistake has its own numbers in `models.json`.
#model_check interpreted { } { hostilePools := 0, ticks := 7, tips := 2, pauses := 1, patience := 2, slow := 1, longest := 2, noWaits := false, awayIsPools := false, poolBlamesNode := false, pauseUnseen := false, noEnd := false, nodeIsPools := false, ownLost := false, refusedAgain := false, freeEachTime := false, lateIsPools := false }
#model_check interpreted { } { hostilePools := 1, ticks := 6, tips := 1, pauses := 1, patience := 1, slow := 1, longest := 2, noWaits := false, awayIsPools := false, poolBlamesNode := false, pauseUnseen := false, noEnd := false, nodeIsPools := false, ownLost := false, refusedAgain := false, freeEachTime := false, lateIsPools := false }
end Blame
