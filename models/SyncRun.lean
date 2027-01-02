module

public import Veil

/-! Block download from several peers, `docs/p2p-wire.md` §8 "First sync", `crates/node/src/p2p/blocks.rs`.

The node misses the blocks `0, 1, …, chain-1`. One honest outbound peer has the first `short` of them and
delivers within one tick. The others show all blocks, are silent, and join, leave and come back as they
like. Each peer has room for one block (16 in the node). `total` blocks may be asked for (G6, 160), within
`window` of the first missing one (G7, 1,024).

Claim: once the honest peer is connected, the node never waits longer than `bound` ticks for the first
missing block, as long as the honest peer has it.

ASSUMPTIONS
- `tick`: time passes only when the node has done all that its rules allow.
- `joins_in`: after each event the node asks all it can before the next peer joins, as `go_on` does.
- `maxOut < total`: silent outbound peers alone cannot take all places of G6. Without that the claim is
  false, because the rule that drops silent peers is only for inbound ones. In the node, nine silent
  outbound peers hold at most 9 × 16 = 144 of the 160 places.

Left out: slow honest peers, and so whether the stall rule disconnects one (the tests in
`crates/node/tests/p2p_download.rs` check that); peers that show few blocks and deliver none; the longer
stall time when a peer only has nothing to do; the measured line speed and the rules that use it; the stall
time that doubles and falls; one block at a time for a peer that held up the sync; requests in groups of
eight; at most ten peers asked at once; `notfound`; peers that keep only recent blocks; peers that deliver now and then; several chains; blocks
that the store refuses.
The Boolean constants plant one mistake each. -/

veil module SyncRun

type peer
immutable individual honest : peer
immutable individual total : Nat
immutable individual window : Nat
immutable individual chain : Nat
immutable individual short : Nat        -- how many blocks the honest peer has
immutable individual stallTime : Nat
immutable individual bound : Nat
immutable individual maxOut : Nat       -- silent outbound peers at once
immutable individual silentTime : Nat   -- after it, a silent inbound peer may go
immutable individual noStall : Bool     -- planted: no stall rule
immutable individual silentStay : Bool  -- planted: silent inbound peers keep their places
immutable individual noSecond : Bool    -- planted: no second peer is asked for the first missing block
immutable individual anySecond : Bool   -- planted: any idle outbound peer may be the second
immutable individual onlyFull : Bool    -- planted: a peer with nothing to do does not start the stall rule

function conn : peer → Bool
function outb : peer → Bool
function asked : peer → Nat             -- 0: nothing, b + 1: block b
function since : peer → Nat             -- for how many ticks
individual here : List Nat
individual first : Nat                  -- the first missing block
individual armed : Bool
individual target : peer
individual left : Nat
individual waited : Nat
individual peers : List peer            -- those connected, the longest first

#gen_state

after_init {
  conn P := false
  outb P := false
  asked P := 0
  since P := 0
  here := []
  first := 0
  armed := false
  target := honest
  left := 0
  waited := 0
  peers := []
}

-- A block that somebody else has delivered no longer counts in G6.
ghost relation isOpen (b : Nat) := first ≤ b && b < first + window && !(here.contains b) && peers.all (fun p => asked p != b + 1)
ghost relation has (p : peer) (b : Nat) := p != honest || b < short
-- An inbound peer is asked only for what no outbound one has.
ghost relation gives (p : peer) (b : Nat) := has p b && (outb p || !peers.any (fun q => outb q && has q b))
ghost relation canAsk (p : peer) := conn p && asked p == 0 && (List.range chain).any (fun b => isOpen b && gives p b)
ghost relation full := decide (total ≤ (peers.filter (fun q => asked q > first && !(here.contains (asked q - 1)))).length)
ghost relation mayAsk (p : peer) := canAsk p && !full
ghost relation idle (p : peer) := conn p && asked p == 0 && has p first
  && (outb p || !peers.any (fun q => outb q && has q first)) && !(List.range chain).any (fun b => isOpen b && has p b)
-- Nothing is left to ask for in the window, or nothing that a peer without work has.
ghost relation blocked := first < chain && !(here.contains first)
  && (!(List.range chain).any (fun b => isOpen b && peers.any (fun p => has p b)) || (!onlyFull && peers.any (fun p => idle p)))
ghost relation oneHolder := (peers.filter (fun q => asked q == first + 1)).length = 1

action joins_in (p : peer) (o : Bool) {
  require ¬ conn p
  require ¬ peers.any (fun q => mayAsk q)
  require p = honest → o
  require p ≠ honest ∧ o → (peers.filter (fun q => outb q && q != honest)).length < maxOut
  conn p := true
  outb p := o
  asked p := 0
  since p := 0
  peers := peers ++ [p]
  if p = honest then
    waited := 0
}

-- The lowest block that this peer has and nobody was asked for.
action ask (p : peer) {
  require mayAsk p
  asked p := ((List.range chain).find? (fun b => isOpen b && gives p b)).getD 0 + 1
  since p := 0
}

-- `press`: the stall rule.
action arm (p : peer) {
  require ¬ noStall
  require blocked ∧ ¬ armed
  require conn p ∧ asked p = first + 1
  require peers.all (fun q => asked q != first + 1 || since q ≤ since p)
  armed := true
  target := p
  left := stallTime
}

action ask_second (p : peer) {
  require ¬ noSecond
  require armed ∧ blocked ∧ oneHolder
  require conn p ∧ asked p = 0 ∧ has p first
  -- Outbound first, and the one that has been connected longest.
  require anySecond ∨ peers.find? (fun q => asked q == 0 && has q first && outb q == outb p) = some p
  require outb p ∨ peers.all (fun q => !(outb q) || asked q != 0 || !(has q first))
  asked p := first + 1
  since p := 0
}

action honest_delivers {
  require conn honest ∧ asked honest ≠ 0
  let b := asked honest - 1
  if b ∉ here ∧ first ≤ b then
    here := b :: here
  asked honest := 0
  if armed ∧ target = honest then
    armed := false
}

action connects {
  require first ∈ here
  here := here.erase first
  first := first + 1
  waited := 0
  armed := false
}

action expires {
  require armed ∧ left = 0
  conn target := false
  outb target := false
  asked target := 0
  peers := peers.erase target
  armed := false
}

-- All places are taken and an outbound peer has nothing to do, so an inbound peer that has
-- been silent for `silentTime` goes.
ghost relation starved := !silentStay && full
  && peers.any (fun q => outb q && asked q == 0 && (List.range chain).any (fun b => isOpen b && has q b))
ghost relation silent (p : peer) := conn p && !(outb p) && asked p != 0 && decide (silentTime ≤ since p)

action drops_silent (p : peer) {
  require starved ∧ silent p
  conn p := false
  asked p := 0
  peers := peers.erase p
}

action leaves (p : peer) {
  require conn p ∧ p ≠ honest
  conn p := false
  outb p := false
  asked p := 0
  peers := peers.erase p
  if armed ∧ target = p then
    armed := false
}

action tick {
  require conn honest ∧ first < short
  require waited ≤ bound
  require asked honest = 0 ∨ since honest = 0
  require first ∉ here
  require ¬ (armed ∧ left = 0)
  require ¬ peers.any (fun p => decide (mayAsk p))
  require ¬ (starved ∧ peers.any (fun p => silent p))
  require noStall ∨ ¬ blocked ∨ armed ∨ peers.all (fun q => asked q != first + 1)
  require noSecond ∨ ¬ (armed ∧ blocked ∧ oneHolder ∧ peers.any (fun q => asked q == 0 && has q first))
  since P := if asked P = 0 then 0 else since P + 1
  if armed then
    left := left - 1
  waited := waited + 1
}

safety [never_stuck] waited ≤ bound

#gen_spec
-- At most one silent peer is outbound. 8 ticks is the least that holds.
#model_check interpreted { peer := Fin 3 } { honest := 0, total := 2, window := 3, chain := 5, short := 4, stallTime := 2, bound := 8, maxOut := 1, silentTime := 3, noStall := false, silentStay := false, noSecond := false, anySecond := false, onlyFull := false }
-- Both may be. 5 ticks is the least that holds. `silentStay` cannot show here: two peers never fill three places.
#model_check interpreted { peer := Fin 3 } { honest := 0, total := 3, window := 3, chain := 5, short := 4, stallTime := 2, bound := 5, maxOut := 2, silentTime := 3, noStall := false, silentStay := false, noSecond := false, anySecond := false, onlyFull := false }

-- Three slots and one more silent peer. Both requests for block 0 can go to silent
-- peers while the honest peer (0) delivers blocks 1 and 2. Even six ticks is too low.
private def fourPeersWaitSevenTicks : Bool := Id.run do
  let th : Theory (Fin 4) := {
    honest := 0, total := 3, window := 3, chain := 5, short := 4, stallTime := 2,
    bound := 6, maxOut := 2, silentTime := 3, noStall := false, silentStay := false,
    noSecond := false, anySecond := false, onlyFull := false }
  let steps : List (SyncRun.Label (Fin 4)) := [
    .joins_in 1 false, .ask 1, .joins_in 0 true, .ask 0, .joins_in 2 false, .tick,
    .joins_in 3 true, .ask 3, .arm 1, .ask_second 2, .honest_delivers, .tick, .tick,
    .expires, .joins_in 1 false, .leaves 3, .ask 0, .leaves 2, .tick,
    .joins_in 2 true, .ask 2, .arm 2, .ask_second 1, .honest_delivers, .tick, .tick,
    .expires, .arm 1, .ask_second 0, .tick]
  -- Use the same transitions and safety predicate as the searches above.
  let safe := fun (st : State (FieldConcreteType (Fin 4))) =>
    decide (SyncRun.never_stuck (peer := Fin 4) (χ := FieldConcreteType (Fin 4)) th st)
  let sys := enumerableTransitionSystem (Fin 4) th
  let [start] := sys.initStates | return false
  let mut st := start
  for step in steps do
    if !safe st then return false
    let some (_, next) := (sys.tr th st).successes.find? (fun (label, _) => label == step)
      | return false
    st := next
  return !safe st && st.waited == 7 && st.first == 0 && !(st.here.contains 0) &&
    st.here.contains 1 && st.here.contains 2

#guard fourPeersWaitSevenTicks
end SyncRun
