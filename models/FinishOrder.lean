module

public import Veil

/-! docs/test-finish.md, "Order of decisions".
One approved test, one challenge and a single finish attempt. Search every
interleaving of chain switches, interruptions and retries in this finite
abstraction. A reservation survives interruption even if no file was saved.
The parent may move after the last observation. Only a mined child needs a
currently included parent. Assume correct receipt binding, review of exact
amounts, truthful node, exclusive creation, preserved files and input age
enforcement. Omit key operations, amounts, test retries, simultaneous users,
torn writes and delivery guarantees. No bound on retries or chain switches. -/

veil module FinishOrder

enum chain = {missing, original, moved}
enum phase = {waiting, shown, agreed, reserved, stranded, stored, submitted}

immutable individual acceptOther : Bool
immutable individual omitApproval : Bool
immutable individual omitRefresh : Bool
immutable individual unlock : Bool
immutable individual broadcastEarly : Bool
immutable individual signRetry : Bool
immutable individual orphan : Bool

individual tip : chain
individual stage : phase
individual valid : Bool
individual wrong : Bool
individual consent : Bool
individual attempted : Bool
individual unauthorized : Bool
individual stale : Bool
individual duplicate : Bool
individual persisted : Bool
individual sent : Bool
individual lost : Bool
individual included : Bool

#gen_state

after_init {
  tip := original
  stage := waiting
  valid := false
  wrong := false
  consent := false
  attempted := false
  unauthorized := false
  stale := false
  duplicate := false
  persisted := false
  sent := false
  lost := false
  included := false
}

action disconnect {
  tip := missing
  included := false
}
action return_here {
  require tip = missing
  tip := original
}
action return_elsewhere {
  require tip = missing
  tip := moved
}
action receive {
  require stage = waiting ∧ tip = original ∧ ¬ wrong
  valid := true
}
action unrelated {
  require stage = waiting ∧ ¬ valid
  wrong := true
}
action review {
  require stage = waiting ∧ tip = original
  require valid ∨ (wrong ∧ acceptOther)
  stage := shown
}
action approve {
  require stage = shown
  consent := true
  stage := agreed
}
action abandon {
  require stage = shown ∨ stage = agreed
  consent := false
  stage := waiting
}
action reserve {
  require stage = agreed ∨ (stage = shown ∧ omitApproval)
  require tip = original ∨ omitRefresh
  if tip ≠ original then
    stale := true
  if ¬ consent then
    unauthorized := true
  if attempted then
    duplicate := true
  attempted := true
  stage := reserved
}
action interrupt {
  require stage = reserved
  stage := stranded
}
action reopen {
  require stage = stranded ∧ unlock
  stage := waiting
  consent := false
}
action save {
  require stage = reserved
  persisted := true
  stage := stored
}
action submit {
  require stage = stored ∨ (broadcastEarly ∧ stage = reserved)
  sent := true
  stage := submitted
}
action timeout {
  require stage = submitted
  lost := true
}
action retry {
  require lost ∧ persisted
  if signRetry then
    duplicate := true
  lost := false
}
action mine {
  require sent ∧ (tip ≠ missing ∨ orphan)
  included := true
}

safety [right_receipt] attempted → valid
safety [approved] ¬ unauthorized
safety [rechecked] ¬ stale
safety [one_attempt] ¬ duplicate
safety [saved_first] sent → persisted
safety [has_parent] included → tip ≠ missing

#gen_spec
#model_check interpreted { } { acceptOther := false, omitApproval := false, omitRefresh := false, unlock := false, broadcastEarly := false, signRetry := false, orphan := false }
end FinishOrder
