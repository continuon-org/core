module

public import Veil

/-!
How news of a better chain spreads. `docs/p2p-wire.md` §7 "Announcing", §7.3, §8.3, and
`crates/node/src/p2p/sync.rs`. Any number of nodes, any connections, which come and go.

Chains are ordered by their work, `zero` is genesis. `best` is the best chain whose headers a node knows, `tip` the best one
that it has validated. A node `serves` once its first sync is over, and is `behind` while it catches up.

Claim: when nothing is on the way and nobody waits to ask, two connected nodes know equally good chains,
if both serve, neither is behind and both have validated every header they know.

Simplified: an answer carries the sender's validated chain, in one message. The text answers with its best headers, up to
2,000 at a time. A node here may ask a peer before its first sync is over.

Left out: limits that delay or refuse a question (C22, G24, G11), an announcement that is dropped because too much waits for a
slow peer (C24), the work threshold, restarts, a sync that is replaced by a faster one, temporary peers, headers from the future,
invalid blocks, dishonest nodes.
-/

set_option veil.warnHybridFields false
set_option veil.smt.timeout 60
set_option veil.smt.trust false

veil module News

type node
type chain
instantiate ord : TotalOrderWithZero chain

open TotalOrderWithZero
immutable individual dialerSilent : Bool   -- planted: the node that dials does not show its tip
immutable individual servingSilent : Bool    -- planted: nothing is announced at the end of the first sync

relation linked : node → node → Bool         -- both ways
function best : node → chain
function tip : node → chain
relation serves : node → Bool
relation behind : node → Bool
function known : node → node → chain            -- `known p q`: what q has shown p
relation news : node → node → chain → Bool      -- an announcement on its way from p to q
relation wants : node → node → Bool           -- q wants to ask p: `wants q p`
relation asks : node → node → Bool
relation reply : node → node → chain → Bool     -- an answer on its way from p to q

#gen_state

-- `check_models.py` drops this line to run the planted mistakes.
assumption [no_mistake] ¬ dialerSilent ∧ ¬ servingSilent

after_init {
  linked P Q := false
  best P := zero
  tip P := zero
  serves P := false
  behind P := false
  known P Q := zero
  news P Q T := false
  wants P Q := false
  asks P Q := false
  reply P Q T := false
}

-- p dials q.
action dial (p : node) (q : node) {
  require p ≠ q ∧ ¬ linked p q
  linked p q := true
  linked q p := true
  wants p q := true
  if serves p ∧ ¬ dialerSilent then
    news p q (tip p) := true
}

action hang_up (p : node) (q : node) {
  require linked p q
  linked p q := false
  linked q p := false
  known p q := zero
  known q p := zero
  wants p q := false
  wants q p := false
  asks p q := false
  asks q p := false
  news p q T := false
  news q p T := false
  reply p q T := false
  reply q p T := false
}

action mines (p : node) (t : chain) {
  require ¬ behind p ∧ best p = tip p ∧ ¬ le t (tip p)
  tip p := t
  best p := t
  if serves p then
    news p Q T := if linked p Q ∧ ¬ le (t) (known p Q) ∧ T = t then true else news p Q T
}

-- The next block, or several, of the best chain are validated.
action validates (p : node) (t : chain) {
  require ¬ le (t) (tip p) ∧ le (t) (best p)
  tip p := t
  if serves p ∧ (¬ behind p ∨ t = best p) then
    news p Q T := if linked p Q ∧ ¬ le (t) (known p Q) ∧ T = t then true else news p Q T
}

action falls_behind (p : node) {
  require ¬ le (best p) (tip p)
  behind p := true
}

action catches_up (p : node) {
  require behind p
  behind p := false
  if serves p then
    news p Q T := if linked p Q ∧ ¬ le (tip p) (known p Q) ∧ T = tip p then true else news p Q T
}

action starts_serving (p : node) {
  require ¬ serves p
  serves p := true
  if ¬ servingSilent then
    news p Q T := if linked p Q ∧ ¬ le (tip p) (known p Q) ∧ T = tip p then true else news p Q T
}

-- q gets an announcement. If it does not know the parent, it only notes that it wants to ask.
action gets_news (p : node) (q : node) (t : chain) (parentKnown : Bool) {
  require news p q t
  news p q t := false
  if parentKnown then
    if ¬ le (t) (known q p) then
      known q p := t
    if ¬ le (t) (best q) then
      best q := t
  else
    wants q p := true
}

action sends_question (q : node) (p : node) {
  require wants q p ∧ ¬ asks q p
  wants q p := false
  asks q p := true
}

-- The question shows the asker's best chain.
action answers (p : node) (q : node) (shown : chain) {
  require asks q p
  require le (shown) (best q)
  asks q p := false
  if ¬ le (shown) (known p q) then
    known p q := shown
  if serves p then
    reply p q (tip p) := true
}

action gets_reply (p : node) (q : node) (t : chain) {
  require reply p q t
  reply p q t := false
  if ¬ le (t) (known q p) then
    known q p := t
  if ¬ le (t) (best q) then
    best q := t
}

-- An announcement or an answer with at least this chain is on its way from p to q.
ghost relation coming (p q : node) (least : chain) := ∃ t, le (least) (t) ∧ (news p q t ∨ reply p q t)

safety [all_learn] linked P Q ∧ serves P ∧ ¬ behind P ∧ tip Q = best Q
  ∧ ¬ coming P Q zero ∧ ¬ wants Q P ∧ ¬ asks Q P → le (tip P) (tip Q)

invariant [on_its_way] linked P Q ∧ serves P ∧ ¬ behind P →
  le (tip P) (best Q) ∨ wants Q P ∨ asks Q P ∨ coming P Q (tip P)
invariant [both_ways] linked P Q → linked Q P
invariant [known_is_true] le (known P Q) (best Q)
invariant [tip_is_known] le (tip P) (best P)
invariant [behind_tip] news P Q T ∨ reply P Q T → le (T) (tip P)

#gen_spec
-- The proof, then every order of events for two nodes and three chains.
#check_invariants
#model_check interpreted { node := Fin 2, chain := Fin 3 } { dialerSilent := false, servingSilent := false }
end News
