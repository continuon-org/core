module

public import Veil

/-! When the graphics card miner leaves its pool for time without work, `docs/gpu-miner.md` §2: `clock.rs`, and
`try_job` and `had_no_work` in `miner.rs`, of `crates/mining-pool/src`, and `serve_source`, `take_work` and
`count_without_work` in `crates/gpu-miner/src/engine.rs`.

One thread asks the pool for a job, asks the miner's own node about it, and hands it to the card. Time is counted
in ticks. The own node may be slow, away, or have another tip at any time, and the owner may pause and go on at any
time. The program's clock stands still in a pause, while the own node is away, and while the card has no work and
the own node has not answered for a solved block. A call to the own node does not count against the pool either.

Claims
- An honest pool is never blamed, for time or for a late share.
- A dishonest pool is blamed, as soon as its answer is there, if the card was idle because of it for longer than
  all of this together: `patience`, half of the time, `slow` ticks for each time that the card had lost its work, and
  one answer for each pause and two for each failed call to the own node, because the program notices only after the
  next answer that the node is back. An answer takes at most `longest` ticks. It stands for all that the pool answers
  to one question: up to three calls of at most 40 s each.
  The pool can take work from the card by itself while two blocks are tied, so it can use `slow` again and again.

ASSUMPTIONS
- An honest pool's job is on the own node's tip, except when that tip changed during the question or the own node
  does not have the card's solved block yet. In truth, a block can reach one of the two nodes much later, and two
  blocks can be tied. If that lasts long enough, the miner leaves an honest pool.
- An honest pool answers at once, and the own node needs one tick to check its block after each new tip, at most
  once in a question. That tick counts against the pool, because the pool chose the block. So a node that hangs just
  then can make the miner leave an honest pool, as the document says.
- For the proof an honest pool needs `tips + 1 ≤ 2 * patience`. One check is possible before the first
  new tip and one more at each new tip. The proof uses `slow = 1` and `longest = 2` in both cases.
  The bounds on ticks, tips, pauses and failed calls may be any natural numbers subject to these conditions.
- `slow` is at least one tick. The break before a question takes one, and in the program it is much shorter.

Left out: the lower limit for rare blocks (`Miner::rare_blocks`). It only blames a pool earlier, so the claim about a
dishonest pool still holds. Whether an honest pool keeps it depends on delays that this model takes to be none, and
`docs/mining-pool.md` §7 has a simulation of that. Also slow answers to shares; refused shares; that the miner
does not count the wait before the pool's first answer; that the card drops work which nobody has confirmed for a
minute, and that a solved block is given up after 30 tries; the check of the log; the limit of ten minutes without a
job; the way in which a stop ends. -/

veil module Blame

enum phase = {rest, pool, own_node}

immutable individual hostilePools : Nat    -- 0: the pool is honest. 1: it is not
immutable individual ticks : Nat
immutable individual tips : Nat
immutable individual pauses : Nat
immutable individual fails : Nat           -- how often the own node may fail
immutable individual patience : Nat
immutable individual slow : Nat
immutable individual longest : Nat
-- Planted mistakes. Earlier versions of the program had all of them.
immutable individual noWaits : Bool        -- waits that end with a good job do not count
immutable individual noEnd : Bool          -- an answer has no time limit as a whole
immutable individual poolBlamesNode : Bool -- the pool can make a call to the own node look failed
immutable individual ownBanked : Bool      -- the own node's time while the card works is taken off a later wait
immutable individual nodeIsPools : Bool    -- calls to the own node count against the pool
immutable individual awayIsPools : Bool    -- so does the time in which the own node is away
immutable individual solvedIsPools : Bool  -- and the time until the own node has a solved block
immutable individual pauseCounts : Bool    -- and a pause during a call
immutable individual lateIsPools : Bool    -- a share that waited for the own node counts as late
immutable individual solvedLasts : Bool    -- `sending` goes on when the card gets work

individual at_ : phase
individual work : Bool
individual paused : Bool
individual solved : Bool       -- the card has solved this block, and the own node does not have it yet
individual sending : Bool      -- `Clock::solved`: the own node has not answered for the block, and the card has no work
individual due : Bool          -- the truth: the card waits for the own node to take the block
individual away : Bool         -- what the program thinks
individual gone : Bool         -- the truth
individual checked : Bool      -- the own node has used its tick for the check of an honest pool's block
individual checking : Bool     -- it did so in this question
individual moved : Bool        -- the own node has had a new tip since the question
individual rested : Bool       -- the break before the next question is over
individual fault : Bool
individual lateFault : Bool
individual idleFor : Nat       -- since `State::waits` or `State::counted`
individual since : Bool        -- `Miner::without`
individual sinceFor : Nat
individual call_ : Nat         -- since the question
individual run_ : Nat          -- `Time::run`
individual idle : Nat
individual before : Nat
individual own : Nat           -- only for `ownBanked`
individual share : Bool        -- a share waits to be sent
individual shareFor : Nat
individual shareOld : Bool     -- a new tip came before it was sent
individual bad : Nat           -- the truth: ticks in which the card was idle because of the pool
individual answer : Nat        -- how long this answer has taken
individual clock : Nat
individual newTips : Nat
individual pausesDone : Nat
individual failed : Nat
individual losses : Nat        -- how often the card lost its work

#gen_state

after_init {
  at_ := rest
  work := false
  paused := false
  solved := false
  sending := false
  due := false
  away := false
  gone := false
  checked := false
  checking := false
  moved := false
  rested := false
  fault := false
  lateFault := false
  idleFor := 0
  since := false
  sinceFor := 0
  call_ := 0
  run_ := 0
  idle := 0
  before := 0
  own := 0
  share := false
  shareFor := 0
  shareOld := false
  bad := 0
  answer := 0
  clock := 0
  newTips := 0
  pausesDone := 0
  failed := 0
  losses := 0
}

ghost relation honest := hostilePools = 0
ghost relation open_ := ¬ fault ∧ ¬ lateFault
ghost relation frozen := (paused ∧ ¬ (pauseCounts ∧ at_ ≠ rest)) ∨ (sending ∧ ¬ solvedIsPools) ∨ (away ∧ ¬ awayIsPools)
ghost relation pools := ¬ frozen ∧ (at_ ≠ own_node ∨ nodeIsPools)

action ask {
  require open_ ∧ at_ = rest ∧ ¬ paused ∧ ¬ share
  require work → rested
  at_ := pool
  call_ := 0
  answer := 0
  checking := false
  moved := false
  rested := false
}

action pool_answers {
  require open_ ∧ at_ = pool
  at_ := own_node
}

-- Time passes only while somebody is waited for, in a pause, and in one break before each question.
action tick {
  require open_ ∧ clock < ticks
  require at_ = rest → paused ∨ (¬ rested ∧ ¬ share ∧ (work ∨ away ∨ sending ∨ (¬ honest ∧ since)))
  require at_ = pool → (if honest then paused ∨ (¬ checked ∧ ¬ checking) else noEnd ∨ answer < longest)
  let on := if frozen then 0 else 1
  let onP := if pools then 1 else 0
  bad := bad + (if (at_ = pool ∨ (at_ = rest ∧ ¬ honest ∧ since)) ∧ ¬ work ∧ ¬ paused ∧ ¬ due ∧ ¬ gone then 1 else 0)
  own := own + (if ownBanked ∧ at_ = own_node then on else 0)
  shareFor := shareFor + (if share then (if lateIsPools then 1 else onP) else 0)
  idleFor := idleFor + (if work then 0 else onP)
  sinceFor := sinceFor + (if since then onP else 0)
  call_ := call_ + (if at_ = rest then 0 else onP)
  run_ := run_ + on
  answer := answer + (if at_ = pool ∧ ¬ noEnd then 1 else 0)
  checked := checked || (decide (at_ = pool) && !paused)
  checking := checking || (decide (at_ = pool) && !paused)
  rested := rested || decide (at_ = rest)
  clock := clock + 1
}

-- `try_job` with a good job, then `had_no_work` and `take_work`
action good_job {
  require open_ ∧ at_ = own_node ∧ ¬ moved
  let earlier := idle + (if since then sinceFor - call_ else 0)
  let time := if work then 0 else idleFor - own
  -- Spell out Nat.max here and Nat.min in idle_is_noticed so the arithmetic reaches the solver.
  let now_ := if ¬ paused ∧ time > slow ∧ ¬ noWaits then
      (if earlier ≤ before + time then before + time else earlier)
    else earlier
  idle := now_
  since := false
  sinceFor := 0
  call_ := 0
  answer := 0
  at_ := rest
  away := false
  gone := false
  if ¬ paused then
    before := now_
    own := 0
    idleFor := 0
    rested := false
    fault := decide (2 * now_ > 2 * patience + run_)
    let gets := !work && !solved && !decide (2 * now_ > 2 * patience + run_)
    work := work || gets
    due := due && !gets
    sending := sending && (!gets || solvedLasts)
}

-- `try_job` without one: the pool is away, or its job is not on the tip
action no_job {
  require open_ ∧ at_ = own_node
  require honest → moved ∨ solved
  let now_ := idle + (if since then sinceFor else call_)
  idle := now_
  since := true
  sinceFor := 0
  call_ := 0
  answer := 0
  at_ := rest
  away := false
  gone := false
  fault := decide (2 * now_ > 2 * patience + run_)
}

-- The own node does not answer. What the pool took of this call counts with the next good job.
action node_away (pretended : Bool) {
  require open_ ∧ at_ = own_node
  require if pretended then poolBlamesNode ∧ ¬ honest else failed < fails
  let now_ := idle + (if awayIsPools then (if since then sinceFor else call_) else (if since then sinceFor - call_ else 0))
  idle := now_
  failed := failed + (if pretended then 0 else 1)
  gone := gone || !pretended
  away := true
  since := false
  sinceFor := 0
  call_ := 0
  answer := 0
  at_ := rest
  fault := decide (awayIsPools ∧ 2 * now_ > 2 * patience + run_)
}

-- The program notices this only with the next answer of the own node, after an answer of the pool.
action node_returns {
  require open_ ∧ gone
  gone := false
}

-- Somebody else's block, or the own one once the own node has it
action new_tip {
  require open_ ∧ (newTips < tips ∨ solved)
  newTips := newTips + (if solved then 0 else 1)
  losses := losses + (if work then 1 else 0)
  idleFor := (if work then 0 else idleFor)
  work := false
  solved := false
  moved := true
  checked := false
  shareOld := share
}

action solve {
  require open_ ∧ work ∧ newTips < tips
  newTips := newTips + 1
  losses := losses + 1
  work := false
  idleFor := 0
  solved := true
  sending := true
  due := true
  shareOld := share
}

-- The own node can have the block, and a new tip, for some time before it answers for the block.
action block_answered {
  require open_ ∧ sending ∧ ¬ solved
  sending := false
  due := false
}

-- In a tie of two blocks, a pool can move the own node from one to the other.
action pool_changes_tip {
  require open_ ∧ ¬ honest ∧ work ∧ at_ = pool
  losses := losses + 1
  work := false
  idleFor := 0
}

action find_share {
  require open_ ∧ work ∧ at_ ≠ rest ∧ ¬ share
  share := true
  shareFor := 0
}

-- `send_share`, or `skip_share` if a new tip came first. One thread asks and sends, so a share that has become old
-- during a question is only looked at when the question is over. Until then its time goes on.
action send_share {
  require open_ ∧ share ∧ at_ = rest
  lateFault := decide (shareOld ∧ shareFor > slow)
  share := false
  shareFor := 0
  shareOld := false
}

action pause {
  require open_ ∧ ¬ paused ∧ pausesDone < pauses
  pausesDone := pausesDone + 1
  losses := losses + (if work then 1 else 0)
  idleFor := (if work then 0 else idleFor)
  work := false
  paused := true
}

action resume {
  require open_ ∧ paused
  paused := false
}

safety [honest_not_blamed] honest → ¬ fault
safety [honest_shares_not_blamed] honest → ¬ lateFault
safety [idle_is_noticed] open_ →
  2 * bad ≤ 2 * patience + run_ + 2 * slow * (losses + 1) + 2 * longest * (pausesDone + 2 * failed)
    + 2 * (if at_ = rest then 0 else (if answer ≤ longest then answer else longest))

#gen_spec
-- An honest pool, then a dishonest one.
#model_check interpreted { } { hostilePools := 0, ticks := 6, tips := 1, pauses := 1, fails := 9, patience := 1, slow := 1, longest := 2, noWaits := false, noEnd := false, poolBlamesNode := false, ownBanked := false, nodeIsPools := false, awayIsPools := false, solvedIsPools := false, pauseCounts := false, lateIsPools := false, solvedLasts := false }
#model_check interpreted { } { hostilePools := 1, ticks := 7, tips := 1, pauses := 1, fails := 1, patience := 0, slow := 1, longest := 2, noWaits := false, noEnd := false, poolBlamesNode := false, ownBanked := false, nodeIsPools := false, awayIsPools := false, solvedIsPools := false, pauseCounts := false, lateIsPools := false, solvedLasts := false }
end Blame
