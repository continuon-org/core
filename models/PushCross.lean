module

public import Veil

/-!
Continuon peer protocol, `docs/p2p-wire.md` §8.1 "Pushing", and `crates/node/src/p2p/session.rs`.

One connection: our node, and an honest peer that answers requests in order. `out` is what our node
writes, `inn` is what the peer writes. Both arrive in order. There is no limit on their number.
Time appears only in `grace_ends`, whose second and third `require` are an ASSUMPTION about the peer.

Claim: our node never disconnects such a peer, and never takes a push for an answer or an answer for a push.

Left out: several peers, speed, `blocktxn`, dishonest peers. The planted mistakes are in `PushRun.lean`.
-/

set_option veil.warnHybridFields false
set_option veil.smt.timeout 60
set_option veil.smt.trust false

veil module PushCross

type block
enum okind = {relayOn, relayOff, ask}
enum ikind = {push, compact, full, notfound}
enum pmode = {off, on, grace}

-- Our node's messages: `[0, read)` read by the peer, `[read, sent)` on the way, `[sent, queued)` waiting.
function outKind : Nat → okind
individual queued : Nat
individual sent : Nat
individual read : Nat
-- Its requests, numbered: `[0, done)` settled, `[done, asked)` owed. The peer has read `[0, seen)`
-- and answered `[0, answered)`.
function askCompact : Nat → Bool
function askBlk : Nat → block
individual asked : Nat
individual seen : Nat
individual answered : Nat
individual done : Nat
-- The peer's messages: `[got, wrote)` are on the way.
function inKind : Nat → ikind
function inBlk : Nat → block
individual wrote : Nat
individual got : Nat
-- For the proof only: how many requests come before `out i`, and how many answers before `inn j`.
function outNth : Nat → Nat
function inNth : Nat → Nat

individual mode : pmode
individual lastOff : Nat
individual pushing : Bool
-- Our node would disconnect this honest peer.
individual violation : Bool
-- Our node takes a push for an answer, or an answer for a push.
individual misread : Bool

#gen_state

ghost relation mayPush := mode ≠ off ∨ (∃ k, sent ≤ k ∧ k < queued ∧ outKind k = relayOn)

after_init {
  queued := 0
  sent := 0
  read := 0
  asked := 0
  seen := 0
  answered := 0
  done := 0
  wrote := 0
  got := 0
  outNth I := 0
  inNth J := 0
  mode := off
  lastOff := 0
  pushing := false
  violation := false
  misread := false
}

-- `Session::queue`
action queue_on {
  require ∀ n, done ≤ n ∧ n < asked → ¬ askCompact n
  outKind queued := relayOn
  outNth (queued + 1) := asked
  queued := queued + 1
}

action queue_off {
  outKind queued := relayOff
  outNth (queued + 1) := asked
  queued := queued + 1
}

action queue_ask (compactly : Bool) (b : block) {
  require compactly → ¬ mayPush
  outKind queued := ask
  outNth (queued + 1) := asked + 1
  queued := queued + 1
  askCompact asked := compactly
  askBlk asked := b
  asked := asked + 1
}

-- `Session::sent`
action send {
  require sent < queued
  if outKind sent = relayOn then
    mode := on
  else
    if outKind sent = relayOff ∧ mode = on then
      mode := grace
      lastOff := sent
  sent := sent + 1
}

-- 60 s after `setrelay 0`. ASSUMPTION: by then the peer has read it, and each push that crossed with it
-- has arrived.
action grace_ends {
  require mode = grace
  require lastOff < read
  require ∀ j, got ≤ j ∧ j < wrote → inKind j ≠ push
  mode := off
}

action peer_reads {
  require read < sent
  if outKind read = relayOn then
    pushing := true
  else
    if outKind read = relayOff then
      pushing := false
    else
      seen := seen + 1
  read := read + 1
}

action peer_pushes (b : block) {
  require pushing
  inKind wrote := push
  inBlk wrote := b
  inNth (wrote + 1) := answered
  wrote := wrote + 1
}

-- A `compact` answers only a request for one. Such a request may also get `full` or `notfound`.
action peer_answers (k : ikind) {
  require answered < seen
  require k ≠ push ∧ (k = compact → askCompact answered)
  inKind wrote := k
  inBlk wrote := askBlk answered
  inNth (wrote + 1) := answered + 1
  answered := answered + 1
  wrote := wrote + 1
}

-- `Session::receive`. `push` and `compact` are the same message type, so the node must tell them apart.
action node_gets {
  require got < wrote
  let k := inKind got
  let b := inBlk got
  if k = push ∨ k = compact then
    if mayPush then
      if k = compact then
        misread := true
    else
      if done < asked ∧ askCompact done ∧ askBlk done = b then
        done := done + 1
        if k = push then
          misread := true
      else
        violation := true
  else
    if done < asked ∧ askBlk done = b then
      done := done + 1
    else
      violation := true
  got := got + 1
}

safety [honest_peer_is_kept] ¬ violation
safety [push_and_answer_are_told_apart] ¬ misread

invariant [order_out] read ≤ sent ∧ sent ≤ queued
invariant [order_in] got ≤ wrote
invariant [order_requests] done ≤ answered ∧ answered ≤ seen ∧ seen ≤ asked
invariant [out_ends] outNth read = seen ∧ outNth queued = asked
invariant [out_sorted] read ≤ I ∧ I < K ∧ K ≤ queued →
  outNth I ≤ outNth K
invariant [out_sorted_ask] read ≤ I ∧ I < K ∧ K ≤ queued ∧ outKind I = ask → outNth I < outNth K
invariant [out_step_ask] read ≤ I ∧ I < queued ∧ outKind I = ask → outNth (I + 1) = outNth I + 1
invariant [out_step_other] read ≤ I ∧ I < queued ∧ outKind I ≠ ask → outNth (I + 1) = outNth I
invariant [in_ends] inNth got = done ∧ inNth wrote = answered
invariant [in_sorted] got ≤ J ∧ J < L ∧ L ≤ wrote →
  inNth J ≤ inNth L
invariant [in_sorted_answer] got ≤ J ∧ J < L ∧ L ≤ wrote ∧ inKind J ≠ push → inNth J < inNth L
invariant [in_step_answer] got ≤ J ∧ J < wrote ∧ inKind J ≠ push → inNth (J + 1) = inNth J + 1
invariant [in_step_push] got ≤ J ∧ J < wrote ∧ inKind J = push → inNth (J + 1) = inNth J
invariant [answers_match] got ≤ J ∧ J < wrote ∧ inKind J ≠ push →
  inBlk J = askBlk (inNth J) ∧ (inKind J = compact → askCompact (inNth J))
invariant [no_push_while_compact_owed] done ≤ N ∧ N < asked ∧ askCompact N → mode = off
invariant [no_on_while_compact_owed] done ≤ N ∧ N < asked ∧ askCompact N ∧ sent ≤ K ∧ K < queued →
  outKind K ≠ relayOn
invariant [off_no_pusher] mode = off → ¬ pushing
invariant [off_no_push] mode = off ∧ got ≤ J ∧ J < wrote → inKind J ≠ push
invariant [off_no_on] mode = off ∧ read ≤ I ∧ I < sent → outKind I ≠ relayOn
invariant [grace_last_off] mode = grace → lastOff < sent ∧ outKind lastOff = relayOff
invariant [grace_no_on] mode = grace ∧ lastOff < I ∧ I < sent → outKind I ≠ relayOn
invariant [grace_pusher] mode = grace ∧ lastOff < read → ¬ pushing

#gen_spec

prove_veil_invariant_goal queue_on out_sorted using wp by
  have := okind_Enum.distinct
  simp [distinctN, distinctPairs, andN] at this
  grind

prove_veil_invariant_goal send out_sorted using wp by
  grind

prove_veil_invariant_goal queue_off out_sorted using wp by
  grind

prove_veil_invariant_goal peer_reads in_sorted using wp by
  grind

prove_veil_invariant_goal send out_sorted_ask using wp by
  grind

prove_veil_invariant_goal send in_sorted using wp by
  grind

prove_veil_invariant_goal peer_pushes in_sorted using wp by
  grind

prove_veil_invariant_goal queue_ask out_sorted using wp by
  grind

prove_veil_invariant_goal queue_ask out_sorted_ask using wp by
  grind

prove_veil_invariant_goal node_gets order_requests using wp by
  grind

prove_veil_invariant_goal node_gets out_sorted_ask using wp by
  grind

prove_veil_invariant_goal peer_answers in_sorted using wp by
  grind

prove_veil_invariant_goal peer_answers in_sorted_answer using wp by
  grind

prove_veil_invariant_goal peer_reads out_sorted using wp by
  grind

prove_veil_invariant_goal peer_reads out_sorted_ask using wp by
  grind

prove_veil_invariant_goal queue_on out_sorted_ask using wp by
  have := okind_Enum.distinct
  simp [distinctN, distinctPairs, andN] at this
  grind

prove_veil_invariant_goal queue_off out_sorted_ask using wp by
  have := okind_Enum.distinct
  simp [distinctN, distinctPairs, andN] at this
  grind

#check_invariants

end PushCross
