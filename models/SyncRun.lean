module

public import Veil

/-! Block download from several peers, `docs/p2p-wire.md` §8 "First sync", `crates/node/src/p2p/blocks.rs`.

The node misses the blocks `0, 1, …, chain-1`. One honest outbound peer delivers within one tick. The
others are silent, and join, leave and come back as they like. Each peer has room for one block (16 in
the node). `total` blocks may be asked for (G6, 160), within `window` of the first missing one (G7, 1,024).

Claim: once the honest peer is connected, the node never waits longer than `bound` ticks for the first
missing block.

ASSUMPTIONS
- `tick`: time passes only when the node has done all that its rules allow.
- `maxOut < total`: silent outbound peers alone cannot take all places of G6. Without that the claim is
  false, because the rule that drops silent peers is only for inbound ones. In the node, nine silent
  outbound peers hold at most 9 × 16 = 144 of the 160 places.

Left out: peers whose chains differ in length, and so the second start of the stall rule, when a peer has
nothing to do and only others have what is left (here every peer has all blocks, so both starts are the
same); the measured line speed and the rules that use it; the stall time that doubles and falls; one
block at a time for a peer that held up the sync; requests in groups of eight; at most ten peers asked at
once; `notfound`; peers that deliver now and then; several chains; blocks that the store refuses.
The Boolean constants plant one mistake each. -/

veil module SyncRun

type peer
immutable individual honest : peer
immutable individual total : Nat
immutable individual window : Nat
immutable individual chain : Nat
immutable individual stallTime : Nat
immutable individual bound : Nat
immutable individual maxOut : Nat       -- silent outbound peers at once
immutable individual silentTime : Nat   -- after it, a silent inbound peer may go
immutable individual noStall : Bool     -- planted: no stall rule
immutable individual silentStay : Bool  -- planted: silent inbound peers keep their places
immutable individual noSecond : Bool    -- planted: no second peer is asked for the first missing block
immutable individual anySecond : Bool   -- planted: any idle outbound peer may be the second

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
ghost relation someOpen := (List.range chain).any isOpen
ghost relation someOut := peers.any (fun p => outb p)
ghost relation mayAsk (p : peer) := conn p ∧ asked p = 0 ∧ (outb p ∨ ¬ someOut)
  ∧ (peers.filter (fun q => asked q > first && !(here.contains (asked q - 1)))).length < total
ghost relation blocked := first < chain ∧ first ∉ here ∧ ¬ someOpen
ghost relation oneHolder := (peers.filter (fun q => asked q == first + 1)).length = 1

action joins_in (p : peer) (o : Bool) {
  require ¬ conn p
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

-- The lowest block that nobody was asked for.
action ask (p : peer) {
  require mayAsk p
  require someOpen
  asked p := ((List.range chain).find? isOpen).getD 0 + 1
  since p := 0
}

-- `press`: the stall rule starts only when nothing is left to ask for in the window. Every peer has the
-- same blocks here, so this is also when a peer has nothing left that it could give.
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
  -- Outbound first, and the one that has been connected longest.
  require anySecond ∨ peers.find? (fun q => asked q == 0 && outb q == outb p) = some p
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
-- At most one silent peer is outbound. 8 ticks is the least that holds.
#model_check interpreted { peer := Fin 3 } { honest := 0, total := 2, window := 3, chain := 5, stallTime := 2, bound := 8, maxOut := 1, silentTime := 3, noStall := false, silentStay := false, noSecond := false, anySecond := false }
-- Both may be. 5 ticks is the least that holds. `silentStay` cannot show here: two peers never fill three places.
#model_check interpreted { peer := Fin 3 } { honest := 0, total := 3, window := 3, chain := 5, stallTime := 2, bound := 5, maxOut := 2, silentTime := 3, noStall := false, silentStay := false, noSecond := false, anySecond := false }
end SyncRun
