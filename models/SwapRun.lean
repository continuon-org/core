module

public import Veil

/-!
The model of `Swap.lean`, for running small cases, with the planted mistakes. The rules, the claims and the
assumptions stand there. The lock of `A` is as short as `enough_time` allows, so one unit less is already a mistake.
Every wait is one unit long, each refund opens up to one unit later than the earliest time, and the search ends when
both sides have had the time to collect.
-/

set_option veil.warnHybridFields false
set_option veil.smt.timeout 60

veil module SwapRun

enum place = {absent, shown, buried}
enum who = {nobody, claimer, owner}

immutable individual cheater : Nat  -- 0: nobody, 1: the maker, 2: the taker
immutable individual lockA : Nat    -- `tA` of `Swap.lean`
immutable individual tB : Nat
immutable individual uA : Nat
immutable individual uB : Nat
immutable individual dA : Nat
immutable individual dB : Nat
immutable individual w : Nat
immutable individual horizon : Nat

-- Planted mistakes
immutable individual takerFirst : Bool    -- the side without the secret locks first
immutable individual shortMargin : Bool   -- the lock of A ends one unit too early, as when it counts from `tB`
immutable individual unburied : Bool      -- the maker shows the secret before B is buried
immutable individual showLate : Bool      -- the maker shows the secret at any time before `tB`
immutable individual oldJoint : Bool      -- first draft: sign the joint path until the secret is shown

individual now : Nat
individual tA : Nat
individual placeA : place
individual placeB : place
individual gotA : who
individual gotB : who
-- An honest side has sent a spend: which one, and until when some spend is final.
individual takerClaims : Bool
individual makerRefunds : Bool
individual makerClaims : Bool
individual takerRefunds : Bool
individual dueA : Nat
individual dueB : Nat
-- The secret is public. `knownAt`: since when the taker can use it on a buried A.
individual known : Bool
individual knownAt : Nat
-- Joint path, one signature each. `exit` pays the owner back, `payout` pays the claimer.
individual takerExitA : Bool
individual makerPayoutA : Bool
individual makerExitB : Bool
individual takerPayoutB : Bool

#gen_state

ghost relation makerHonest := cheater ≠ 1
ghost relation takerHonest := cheater ≠ 2

assumption [order] lockA ≤ uA ∧ tB ≤ uB
assumption [enough_time] uB + w + dB + w + dA < lockA

after_init {
  now := 0
  tA := if shortMargin then lockA - 1 else lockA
  placeA := absent
  placeB := absent
  gotA := nobody
  gotB := nobody
  takerClaims := false
  makerRefunds := false
  makerClaims := false
  takerRefunds := false
  dueA := 0
  dueB := 0
  known := false
  knownAt := 0
  takerExitA := false
  makerPayoutA := false
  makerExitB := false
  takerPayoutB := false
}

-- Time passes only while nobody honest is late and no deadline of a chain is over.
action tick {
  require now < horizon
  require takerClaims ∨ makerRefunds → gotA ≠ nobody ∨ now < dueA
  require makerClaims ∨ takerRefunds → gotB ≠ nobody ∨ now < dueB
  require takerHonest ∧ placeB ≠ absent ∧ gotB = nobody ∧ ¬ takerRefunds → now < uB + w
  require takerHonest ∧ placeA = buried ∧ gotA = nobody ∧ known ∧ ¬ takerClaims → now < knownAt + w
  require makerHonest ∧ placeA ≠ absent ∧ gotA = nobody ∧ ¬ makerRefunds → now < uA + w
  now := now + 1
}

action maker_locks {
  require placeA = absent
  require makerHonest → now < tA
  placeA := shown
}

action a_is_buried {
  require placeA = shown
  placeA := buried
  if known then
    knownAt := now
}

action a_vanishes {
  require placeA = shown ∧ gotA = nobody
  require ¬ makerHonest
  placeA := absent
}

-- An honest taker locks second, only on a buried coin, and never after it gave up its claim.
action taker_locks {
  require placeB = absent
  require takerHonest → (takerFirst ∨ (placeA = buried ∧ gotA = nobody)) ∧ ¬ takerExitA ∧ now < tB
  placeB := shown
}

action b_is_buried {
  require placeB = shown
  placeB := buried
}

action b_vanishes {
  require placeB = shown ∧ gotB = nobody
  require ¬ takerHonest
  if makerClaims then
    placeB := buried
    gotB := owner
  else
    placeB := absent
}

-- An honest maker shows the secret by claiming B, only when the claim will be final before `tB`.
action maker_claims_b {
  require makerHonest ∧ ¬ makerClaims
  require placeB = buried ∨ (unburied ∧ placeB = shown)
  require gotB = nobody
  require now + dB < tB ∨ (showLate ∧ now < tB)
  require oldJoint ∨ ¬ makerExitB
  makerClaims := true
  if ¬ takerRefunds then
    dueB := now + dB
  if ¬ known then
    known := true
    knownAt := now
}

-- A dishonest maker may tell the secret to anyone.
action maker_leaks {
  require ¬ makerHonest ∧ ¬ known
  known := true
  knownAt := now
}

action taker_claims_a {
  require takerHonest ∧ known ∧ placeA = buried ∧ gotA = nobody ∧ ¬ takerClaims
  takerClaims := true
  if ¬ makerRefunds then
    dueA := now + dA
}

action maker_refunds_a {
  require makerHonest ∧ placeA ≠ absent ∧ gotA = nobody ∧ ¬ makerRefunds
  require tA ≤ now
  makerRefunds := true
  if ¬ takerClaims then
    dueA := now + dA
}

action taker_refunds_b {
  require takerHonest ∧ placeB ≠ absent ∧ gotB = nobody ∧ ¬ takerRefunds
  require tB ≤ now
  takerRefunds := true
  if ¬ makerClaims then
    dueB := now + dB
}

-- Some valid spend becomes final.
action a_goes_to_taker {
  require placeA ≠ absent ∧ gotA = nobody
  require (if takerHonest then takerClaims = true else known = true ∨ ¬ makerHonest)
    ∨ makerPayoutA
  placeA := buried
  gotA := claimer
}

action a_goes_back {
  require placeA ≠ absent ∧ gotA = nobody
  require (tA ≤ now ∧ (makerHonest → makerRefunds)) ∨ takerExitA
  placeA := buried
  gotA := owner
}

action b_goes_to_maker {
  require placeB ≠ absent ∧ gotB = nobody
  require (makerHonest → makerClaims) ∨ takerPayoutB
  placeB := buried
  gotB := claimer
  if ¬ known ∧ ¬ takerPayoutB then
    known := true
    knownAt := now
}

action b_goes_back {
  require placeB ≠ absent ∧ gotB = nobody
  require (tB ≤ now ∧ (takerHonest → takerRefunds)) ∨ makerExitB
  placeB := buried
  gotB := owner
}

-- Joint signatures (§6.2 rule 3). A signature handed over cannot be taken back.
action taker_gives_up_a {
  require takerHonest → (oldJoint ∧ ¬ known) ∨ (placeB = buried ∧ gotB = owner)
  takerExitA := true
}

action maker_gives_up_b {
  require makerHonest → (¬ known ∧ ¬ makerClaims) ∨ (placeA = buried ∧ gotA = owner)
  makerExitB := true
}

action maker_pays_a {
  require makerHonest → (oldJoint ∧ ¬ known) ∨ gotB = claimer
  makerPayoutA := true
}

action taker_pays_b {
  require takerHonest → (oldJoint ∧ ¬ known) ∨ gotA = claimer
  takerPayoutB := true
}

safety [taker_never_loses_both] takerHonest → ¬ (gotA = owner ∧ gotB = claimer)
safety [maker_never_loses_both] makerHonest → ¬ (gotA = claimer ∧ gotB = owner)
safety [taker_gets_one] takerHonest ∧ placeB ≠ absent ∧ tA ≤ now → gotB = owner ∨ gotA = claimer
safety [maker_gets_one] makerHonest ∧ placeA ≠ absent ∧ uA + w + dA < now →
  gotA = owner ∨ gotB = claimer

#gen_spec
-- The maker cheats, then the taker, then nobody.
#model_check interpreted { } { cheater := 1, lockA := 7, tB := 1, uA := 8, uB := 2, dA := 1, dB := 1, w := 1, horizon := 11, takerFirst := false, shortMargin := false, unburied := false, showLate := false, oldJoint := false }
#model_check interpreted { } { cheater := 2, lockA := 9, tB := 3, uA := 10, uB := 4, dA := 1, dB := 1, w := 1, horizon := 13, takerFirst := false, shortMargin := false, unburied := false, showLate := false, oldJoint := false }
#model_check interpreted { } { cheater := 0, lockA := 9, tB := 3, uA := 10, uB := 4, dA := 1, dB := 1, w := 1, horizon := 13, takerFirst := false, shortMargin := false, unburied := false, showLate := false, oldJoint := false }
end SwapRun
