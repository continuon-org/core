module

public import Veil

/-! Block download from several peers, `docs/p2p-wire.md` §8 "First sync", `crates/node/src/p2p/blocks.rs`.

The node misses the blocks `0, 1, …, chain-1`. One honest outbound peer delivers within one tick. The
others are silent, and join, leave and come back as they like. Each peer has room for one block (16 in
the node). `total` blocks may be asked for (G6, 160), within `window` of the first missing one (G7, 1,024).

Claim: once the honest peer is connected, the node never waits longer than `bound` ticks for the first
missing block. ASSUMPTION, in `tick`: time passes only when the node has done all that its rules allow.

Left out: the measured line speed and the rules that use it, `notfound`, peers that deliver now and then,
several chains, blocks that the store refuses. The Boolean constants plant one mistake each. -/

veil module SyncRun

type peer
immutable individual honest : peer
immutable individual total : Nat
immutable individual window : Nat
immutable individual chain : Nat
immutable individual stallTime : Nat
immutable individual bound : Nat
immutable individual maxJoins : Nat
immutable individual maxOut : Nat       -- silent outbound peers at once
immutable individual silentTime : Nat   -- after it, a silent inbound peer may go
immutable individual noStall : Bool     -- planted: no stall rule
immutable individual silentStay : Bool  -- planted: silent inbound peers keep their places
immutable individual noSecond : Bool    -- planted: no second peer is asked for the first missing block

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
individual joins : Nat
individual peers : List peer            -- those connected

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
  joins := 0
  peers := []
}

-- A block that somebody else has delivered no longer counts in G6.
ghost relation open_ (b : Nat) := first ≤ b ∧ b < first + window ∧ b < chain ∧ b ∉ here ∧ peers.all (fun p => asked p != b + 1)
ghost relation someOpen := (List.range chain).any (fun b => first ≤ b && b < first + window && !(here.contains b) && peers.all (fun p => asked p != b + 1))
ghost relation someOut := peers.any (fun p => outb p)
ghost relation mayAsk (p : peer) := conn p ∧ asked p = 0 ∧ (outb p ∨ ¬ someOut)
  ∧ (peers.filter (fun q => asked q > first && !(here.contains (asked q - 1)))).length < total
ghost relation blocked := first < chain ∧ first ∉ here ∧ ¬ someOpen
ghost relation oneHolder := (peers.filter (fun q => asked q == first + 1)).length = 1

action joins_in (p : peer) (o : Bool) {
  require ¬ conn p
  require p = honest → o
  require p ≠ honest → joins < maxJoins
  require p ≠ honest ∧ o → (peers.filter (fun q => outb q && q != honest)).length < maxOut
  conn p := true
  outb p := o
  asked p := 0
  since p := 0
  peers := peers ++ [p]
  if p = honest then
    waited := 0
  else
    joins := joins + 1
}

-- The lowest block that nobody was asked for.
action ask (p : peer) (b : Fin 6) {
  require mayAsk p
  require open_ b.val
  require (List.range b.val).all (fun c => c < first || here.contains c || peers.any (fun q => asked q == c + 1))
  asked p := b.val + 1
  since p := 0
}

-- `press`: the stall rule starts only when nothing is left to ask for in the window.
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
  require conn p ∧ asked p = 0
  -- Outbound first.
  require outb p ∨ peers.all (fun q => !(outb q) || asked q != 0)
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
ghost relation starved := someOpen ∧ peers.any (fun q => outb q && asked q == 0)
  ∧ ¬ (peers.filter (fun q => asked q > first && !(here.contains (asked q - 1)))).length < total
ghost relation silent (p : peer) := ¬ silentStay ∧ starved ∧ conn p ∧ ¬ outb p ∧ asked p ≠ 0 ∧ silentTime ≤ since p

action drops_silent (p : peer) {
  require silent p
  conn p := false
  asked p := 0
  peers := peers.erase p
}

action tick {
  require conn honest ∧ first < chain
  require waited ≤ bound
  require asked honest = 0 ∨ since honest = 0
  require first ∉ here
  require ¬ (armed ∧ left = 0)
  require ¬ (someOpen ∧ peers.any (fun p => decide (mayAsk p)))
  require ¬ peers.any (fun p => decide (silent p))
  require noStall ∨ ¬ blocked ∨ armed ∨ peers.all (fun q => asked q != first + 1)
  require noSecond ∨ ¬ (armed ∧ blocked ∧ oneHolder ∧ peers.any (fun q => asked q == 0))
  since P := if asked P = 0 then 0 else since P + 1
  if armed then
    left := left - 1
  waited := waited + 1
}

safety [never_stuck] waited ≤ bound

#gen_spec
-- 6 ticks is the least that holds: with 5, the correct rules fail too.
#model_check interpreted { peer := Fin 3 } { honest := 0, total := 2, window := 3, chain := 5, stallTime := 2, bound := 6, maxJoins := 2, maxOut := 1, silentTime := 3, noStall := false, silentStay := false, noSecond := false }
end SyncRun
