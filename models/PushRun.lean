module

public import Veil

/-! The same protocol as `PushCross.lean`, written with lists so that Veil can run every case of a
small size. The Boolean constants plant one mistake each, except `lateP`, which breaks the ASSUMPTION
about the peer. `check_models.py` sets each one to true and expects a violation. -/

veil module PushRun

type block
enum okind = {relayOn, relayOff, askCompact, askFull}
enum ikind = {push, compact, full, notfound}
enum pmode = {off, on, grace}

immutable individual maxSent : Nat
immutable individual maxPush : Nat
immutable individual lateP : Bool        -- breaks the ASSUMPTION: a push may take longer than the 60 s
immutable individual noGrace : Bool      -- `setrelay 0` ends pushing at once
immutable individual askWhilePush : Bool -- `getblock` form 1 although the peer may push
immutable individual onWhileAsk : Bool   -- `setrelay 1` although a compact block is owed
immutable individual sentOnly : Bool     -- forgets a `setrelay 1` that is queued and not sent

individual waiting : List (okind × block)
individual toPeer : List (okind × block)
individual owed : List (okind × block)
individual peerOwes : List (okind × block)
individual toNode : List (ikind × block)
individual made : Nat
individual pushes : Nat
individual mode : pmode
individual pushing : Bool
individual violation : Bool
individual misread : Bool

#gen_state

after_init {
  waiting := []
  toPeer := []
  owed := []
  peerOwes := []
  toNode := []
  made := 0
  pushes := 0
  mode := off
  pushing := false
  violation := false
  misread := false
}

ghost relation mayPush := mode ≠ off ∨ (sentOnly = false ∧ waiting.any (fun m => m.1 == relayOn))

action queue_on {
  require onWhileAsk ∨ owed.all (fun m => m.1 != askCompact)
  require made < maxSent
  waiting := waiting ++ [(relayOn, default)]
  made := made + 1
}

action queue_off {
  require made < maxSent
  waiting := waiting ++ [(relayOff, default)]
  made := made + 1
}

action queue_full (b : block) {
  require made < maxSent
  waiting := waiting ++ [(askFull, b)]
  owed := owed ++ [(askFull, b)]
  made := made + 1
}

action queue_compact (b : block) {
  require askWhilePush ∨ ¬ mayPush
  require made < maxSent
  waiting := waiting ++ [(askCompact, b)]
  owed := owed ++ [(askCompact, b)]
  made := made + 1
}

action send {
  require waiting ≠ []
  let m := waiting.headD default
  if m.1 = relayOn then
    mode := on
  else
    if m.1 = relayOff ∧ mode = on then
      if noGrace then
        mode := off
      else
        mode := grace
  waiting := waiting.tail
  toPeer := toPeer ++ [m]
}

action grace_ends {
  require mode = grace
  require lateP ∨ (toPeer.all (fun m => m.1 != relayOff) ∧ toNode.all (fun m => m.1 != push))
  mode := off
}

action peer_reads {
  require toPeer ≠ []
  let m := toPeer.headD default
  toPeer := toPeer.tail
  if m.1 = relayOn then
    pushing := true
  else
    if m.1 = relayOff then
      pushing := false
    else
      peerOwes := peerOwes ++ [m]
}

action peer_pushes (b : block) {
  require pushing
  require pushes < maxPush
  pushes := pushes + 1
  toNode := toNode ++ [(push, b)]
}

action peer_answers (k : ikind) {
  require peerOwes ≠ []
  let m := peerOwes.headD default
  require k ≠ push ∧ (k = compact → m.1 = askCompact)
  peerOwes := peerOwes.tail
  toNode := toNode ++ [(k, m.2)]
}

action node_gets {
  require toNode ≠ []
  let m := toNode.headD default
  toNode := toNode.tail
  if m.1 = push ∨ m.1 = compact then
    if mayPush then
      if m.1 = compact then
        misread := true
    else
      if owed.head? = some (askCompact, m.2) then
        owed := owed.tail
        if m.1 = push then
          misread := true
      else
        violation := true
  else
    if owed ≠ [] ∧ (owed.headD default).2 = m.2 then
      owed := owed.tail
    else
      violation := true
}

safety [honest_peer_is_kept] ¬ violation
safety [push_and_answer_are_told_apart] ¬ misread

#gen_spec
#model_check interpreted { block := Fin 2 } { maxSent := 3, maxPush := 1, lateP := false, noGrace := false, askWhilePush := false, onWhileAsk := false, sentOnly := false }
end PushRun
