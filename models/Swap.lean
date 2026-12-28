module

public import Veil

/-!
A swap of two coins under one secret, `rfcs/proposals/003-coin-types.md` §4.3 and §6.2.

The MAKER made the secret. Its coin `A` is locked first and has the longer lock. The TAKER does not know the secret.
Its coin `B` is locked second. The taker can claim `A` with the secret, the maker can claim `B` with it, and a claim
never expires. From `tA` or `tB` on, the owner can take a refund. Both together can spend at any time (joint path).
* Slow swap: `A` is our coin, `B` is bitcoin.
* Fast swap: `A` is a payment that is held, `B` is our coin.

Claims: a side that follows the rules never loses both coins, and in the end it has one of them. The other side does
whatever both chains allow, at any moment.

ASSUMPTIONS (`now` is real time in any unit)
* A refund opens at a height, not at a known time. `tA` and `tB` are the EARLIEST times at which any branch reaches
  the height, `uA` and `uB` the LATEST ones at which the public chain does.
* `enough_time`: the earliest end of the lock of `A` comes more than `w + dB + w + dA` after the LATEST end of the lock
  of `B`. In words: the taker may be away when its refund opens, the refund is buried, the taker may not notice at once
  that a late claim won instead, and its own claim of `A` becomes final.
* After an honest side sends a spend of `A` (`B`), some spend of that coin is final within `dA` (`dB`). Which one,
  among those valid by then, the other side chooses. So `dA` and `dB` contain fees, delays and burial against a
  private branch. How long that is, the model does not say (issue 715).
* An honest side is never away for longer than `w`.
* A buried funding is never removed. Until then its owner can take it away.
* The taker learns the secret at the latest when the maker's claim of `B` is final.

Left out: a fast swap in which the maker shows the secret before `B` is buried. The maker can then lose both coins,
as §6.2 says, and `SwapRun.lean` finds it. Also the length of the secret, keys that are used twice, fees, the amounts
and the wallet's code. The planted mistakes are in `SwapRun.lean`.
-/

set_option veil.warnHybridFields false
set_option veil.smt.timeout 60
set_option veil.smt.trust false

veil module Swap

enum place = {absent, shown, buried}
enum who = {nobody, claimer, owner}

immutable individual cheater : Nat  -- 0: nobody, 1: the maker, 2: the taker
immutable individual tA : Nat
immutable individual tB : Nat
immutable individual uA : Nat
immutable individual uB : Nat
immutable individual dA : Nat
immutable individual dB : Nat
immutable individual w : Nat
immutable individual horizon : Nat   -- only for the searches in `SwapRun.lean`; any number

individual now : Nat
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

assumption [order] tA ≤ uA ∧ tB ≤ uB
assumption [enough_time] uB + w + dB + w + dA < tA

after_init {
  now := 0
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
  require takerHonest → (placeA = buried ∧ gotA = nobody) ∧ ¬ takerExitA ∧ now < tB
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
  require placeB = buried
  require gotB = nobody
  require now + dB < tB
  require ¬ makerExitB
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
  require takerHonest → (placeB = buried ∧ gotB = owner)
  takerExitA := true
}

action maker_gives_up_b {
  require makerHonest → (¬ known ∧ ¬ makerClaims) ∨ (placeA = buried ∧ gotA = owner)
  makerExitB := true
}

action maker_pays_a {
  require makerHonest → gotB = claimer
  makerPayoutA := true
}

action taker_pays_b {
  require takerHonest → gotA = claimer
  takerPayoutB := true
}

safety [taker_never_loses_both] takerHonest → ¬ (gotA = owner ∧ gotB = claimer)
safety [maker_never_loses_both] makerHonest → ¬ (gotA = claimer ∧ gotB = owner)
safety [taker_gets_one] takerHonest ∧ placeB ≠ absent ∧ tA ≤ now → gotB = owner ∨ gotA = claimer
safety [maker_gets_one] makerHonest ∧ placeA ≠ absent ∧ uA + w + dA < now →
  gotA = owner ∨ gotB = claimer

-- What always holds, for the proof.
invariant [t_known] known → knownAt ≤ now
invariant [t_claims] takerHonest ∧ takerClaims → known ∧ placeA = buried ∧ dueA ≤ knownAt + w + dA
invariant [t_time] takerHonest ∧ takerClaims ∧ gotA = nobody → now ≤ dueA
invariant [t_acts] takerHonest ∧ known ∧ placeA = buried ∧ gotA = nobody ∧ ¬ takerClaims → now ≤ knownAt + w
invariant [t_second] takerHonest ∧ placeB ≠ absent → placeA = buried
invariant [t_unlocked] placeB = absent → gotB = nobody
invariant [t_refund_waits] takerHonest ∧ placeB ≠ absent ∧ gotB = nobody ∧ ¬ takerRefunds → now ≤ uB + w
invariant [t_refund_due] takerHonest ∧ takerRefunds → dueB ≤ uB + w + dB ∧ (gotB = nobody → now ≤ dueB)
invariant [t_exit] takerHonest ∧ takerExitA → gotB = owner
invariant [t_payout] takerHonest ∧ takerPayoutB → gotA = claimer
invariant [t_paid] takerHonest ∧ gotB = claimer → gotA = claimer ∨ (known ∧ knownAt ≤ uB + w + dB)
invariant [t_back] takerHonest ∧ gotA = owner ∧ placeB ≠ absent → gotB = owner ∨ tA ≤ now
invariant [m_secret] makerHonest ∧ known → makerClaims
invariant [m_claims] makerHonest ∧ makerClaims → dueB < tB ∧ placeB = buried ∧ (makerExitB → gotA = owner) ∧
  (gotB = nobody → now ≤ dueB)
invariant [m_claim_wins] makerHonest ∧ makerClaims → gotB ≠ owner ∨ gotA = owner
invariant [m_payout] makerHonest ∧ makerPayoutA → gotB = claimer
invariant [m_paid] makerHonest ∧ gotA = claimer → makerClaims ∨ gotB = claimer
invariant [m_unlocked] placeA = absent → gotA = nobody
invariant [m_refund_waits] makerHonest ∧ placeA ≠ absent ∧ gotA = nobody ∧ ¬ makerRefunds → now ≤ uA + w
invariant [m_refund_due] makerHonest ∧ makerRefunds → dueA ≤ uA + w + dA ∧ (gotA = nobody → now ≤ dueA)
invariant [honest_only] (takerClaims ∨ takerRefunds → takerHonest) ∧ (makerClaims ∨ makerRefunds → makerHonest)
invariant [due_soon] (takerClaims ∨ makerRefunds → dueA ≤ now + dA) ∧ (makerClaims ∨ takerRefunds → dueB ≤ now + dB)
invariant [refunds_open] (makerRefunds → tA ≤ now) ∧ (takerRefunds → tB ≤ now)
invariant [b_time] (makerClaims ∨ takerRefunds) ∧ gotB = nobody → now ≤ dueB

#gen_spec
#check_invariants
end Swap
