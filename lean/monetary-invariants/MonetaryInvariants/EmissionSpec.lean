/-
EmissionSpec.lean

Spec-locked statements for the emission schedule in
`rfcs/specs/wave2-tier1-consensus.md` §5 (Testnet v0; the Mainnet parameters
stay open under #126).

Scope:

* All arithmetic is unbounded `Nat`. `IntermediateWidthStmt` gives the widths a
  `u128` implementation needs for every `u64` height. It does not prove that
  `crates/core-types/src/emission.rs` computes these functions:
  `verification/rules-aeneas` does, for the Lean translation of that file. CI
  also compares the two on the §5 anchors, and the Rust tests apply the
  `QuotientCheckStmt` inequality at further heights. Both are samples.
* Coinbase rules (`coinbase ≤ subsidy + fees`) belong to `SpendSpec` (#114).

This file imports nothing, so another package can state rules over
`subsidyAtHeight` without pulling in other modules.
Nothing in this file is a proof. Proofs live in `EmissionProofs.lean`.
-/

namespace MonetaryInvariants

/-! ## Constants -/

/-- `C`: hard supply cap in atoms (`21,000,000 × 10⁸`). -/
def MAX_SUPPLY_CAP : Nat := 2100000000000000

/-- `K`: ten nominal years of blocks at 120 s (`10 × 262,980`). Half the cap is
scheduled by this height. -/
def FRONTIER_PERIOD_BLOCKS : Nat := 2629800

/-- Largest height a `u64` can hold. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- `H = (C / 300 − 1) · K`: height of the last positive subsidy within `u64`. -/
def FINAL_POSITIVE_U64_HEIGHT : Nat := 18408599999997370200

/-- `(C − 1) · K`: height of the last positive subsidy over all of `Nat`. -/
def FINAL_POSITIVE_HEIGHT : Nat := (MAX_SUPPLY_CAP - 1) * FRONTIER_PERIOD_BLOCKS

/-! ## Schedule -/

/-- Total atoms scheduled by blocks `0 .. h` inclusive: `⌊C · h / (h + K)⌋`. -/
def scheduledSupplyAfter (h : Nat) : Nat :=
  MAX_SUPPLY_CAP * h / (h + FRONTIER_PERIOD_BLOCKS)

/-- Atoms block `h` may create. Genesis pays nothing. -/
def subsidyAtHeight : Nat → Nat
  | 0 => 0
  | h + 1 => scheduledSupplyAfter (h + 1) - scheduledSupplyAfter h

/-- Block-by-block sum `∑_{i=1}^h subsidyAtHeight i`. -/
def cumulativeBlockSupply : Nat → Nat
  | 0 => 0
  | h + 1 => cumulativeBlockSupply h + subsidyAtHeight (h + 1)

/-- The three schedule functions together, so that one statement can constrain them all. -/
structure Schedule where
  supplyAfter : Nat → Nat
  subsidy : Nat → Nat
  cumulative : Nat → Nat

/-- The wave 2 §5 schedule. -/
def schedule : Schedule := ⟨scheduledSupplyAfter, subsidyAtHeight, cumulativeBlockSupply⟩

/-! ## Locked statements

Each `XStmt` is a one-argument predicate `XFor` applied to the definition it
constrains. G2 requires an audited theorem `¬ XFor broken` (`L-261216-qzii`). -/

/-- Genesis has no supply and pays no subsidy under `s`. -/
def GenesisZeroFor (s : Schedule) : Prop :=
  s.supplyAfter 0 = 0 ∧ s.subsidy 0 = 0

/-- Locked Statement 1: genesis has no supply and pays no subsidy. -/
def GenesisZeroStmt : Prop := GenesisZeroFor schedule

/-- `supply` stays strictly below the cap. -/
def SupplyStrictCapFor (supply : Nat → Nat) : Prop :=
  ∀ h : Nat, supply h < MAX_SUPPLY_CAP

/-- Locked Statement 2: scheduled supply is strictly below the cap at every height. -/
def SupplyStrictCapStmt : Prop := SupplyStrictCapFor scheduledSupplyAfter

/-- `supply` never decreases. -/
def SupplyMonotoneFor (supply : Nat → Nat) : Prop :=
  ∀ h₁ h₂ : Nat, h₁ ≤ h₂ → supply h₁ ≤ supply h₂

/-- Locked Statement 3: scheduled supply never decreases, so the subsidy
subtraction never underflows. -/
def SupplyMonotoneStmt : Prop := SupplyMonotoneFor scheduledSupplyAfter

/-- The subsidies of `s` add up to its supply. -/
def SupplyTelescopesFor (s : Schedule) : Prop :=
  ∀ h : Nat, s.cumulative h = s.supplyAfter h

/-- Locked Statement 4: the subsidies paid block by block add up to exactly the
scheduled supply. -/
def SupplyTelescopesStmt : Prop := SupplyTelescopesFor schedule

/-- After genesis `subsidy` never rises by more than one atom. -/
def SubsidyAlmostAntitoneFor (subsidy : Nat → Nat) : Prop :=
  ∀ h₁ h₂ : Nat, 1 ≤ h₁ → h₁ ≤ h₂ → subsidy h₂ ≤ subsidy h₁ + 1

/-- Locked Statement 5: after genesis a later subsidy exceeds an earlier one by at
most one atom. Flooring makes a strictly non-increasing claim false. -/
def SubsidyAlmostAntitoneStmt : Prop := SubsidyAlmostAntitoneFor subsidyAtHeight

/-- `supply` meets the 14 exact milestones. -/
def DyadicMilestonesFor (supply : Nat → Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n → n ≤ 14 →
    supply (FRONTIER_PERIOD_BLOCKS * (2 ^ n - 1)) =
      MAX_SUPPLY_CAP - MAX_SUPPLY_CAP / 2 ^ n

/-- Locked Statement 6: exact milestones. After `K · (2ⁿ − 1)` blocks, all but
`C / 2ⁿ` is scheduled, for `n = 1 ..= 14`. -/
def DyadicMilestonesStmt : Prop := DyadicMilestonesFor scheduledSupplyAfter

/-- Within `u64`, `s` pays its last atom at `H`. -/
def U64PlateauFor (s : Schedule) : Prop :=
  s.subsidy FINAL_POSITIVE_U64_HEIGHT = 1 ∧
  (∀ h : Nat, FINAL_POSITIVE_U64_HEIGHT ≤ h → h ≤ U64_MAX →
    s.supplyAfter h = MAX_SUPPLY_CAP - 300) ∧
  ∀ h : Nat, FINAL_POSITIVE_U64_HEIGHT < h → h ≤ U64_MAX → s.subsidy h = 0

/-- Locked Statement 7: within `u64`, block `H` pays the last atom, leaving 300
atoms unscheduled, and every later height pays nothing. -/
def U64PlateauStmt : Prop := U64PlateauFor schedule

/-- Over all heights, `s` pays its last atom at `(C − 1) · K`. -/
def FinalPlateauFor (s : Schedule) : Prop :=
  s.subsidy FINAL_POSITIVE_HEIGHT = 1 ∧
  (∀ h : Nat, FINAL_POSITIVE_HEIGHT ≤ h →
    s.supplyAfter h = MAX_SUPPLY_CAP - 1) ∧
  ∀ h : Nat, FINAL_POSITIVE_HEIGHT < h → s.subsidy h = 0

/-- Locked Statement 8: over all heights, block `(C − 1) · K` pays the last atom,
leaving one atom unscheduled, and every later height pays nothing. -/
def FinalPlateauStmt : Prop := FinalPlateauFor schedule

/-- The division-free check accepts exactly `supply`. -/
def QuotientCheckFor (supply : Nat → Nat) : Prop :=
  ∀ h q : Nat,
    (q * (h + FRONTIER_PERIOD_BLOCKS) ≤ MAX_SUPPLY_CAP * h ∧
      MAX_SUPPLY_CAP * h < (q + 1) * (h + FRONTIER_PERIOD_BLOCKS)) ↔
    q = supply h

/-- Locked Statement 9: a division-free check that accepts exactly the scheduled
supply: `q · (h + K) ≤ C · h < (q + 1) · (h + K)`. -/
def QuotientCheckStmt : Prop := QuotientCheckFor scheduledSupplyAfter

/-- With this `cap`, the intermediates fit in 115 and 65 bits. -/
def IntermediateWidthFor (cap : Nat) : Prop :=
  ∀ h : Nat, h ≤ U64_MAX →
    cap * h < 2 ^ 115 ∧ h + FRONTIER_PERIOD_BLOCKS < 2 ^ 65

/-- Locked Statement 10: for every `u64` height the product fits in 115 bits and the
divisor in 65 bits, so widening to `u128` first cannot overflow. -/
def IntermediateWidthStmt : Prop := IntermediateWidthFor MAX_SUPPLY_CAP

end MonetaryInvariants
