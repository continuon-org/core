namespace MonetaryInvariants

/-- Architecture-neutral value transition (spent inputs, deterministic block subsidy, newly created outputs). -/
structure ValueTransition where
  inputs : List Nat
  subsidy : Nat
  outputs : List Nat
  deriving Repr, DecidableEq

/-- Value conservation predicate: total outputs equal total inputs plus deterministic subsidy. -/
def ValidValueTransition (t : ValueTransition) : Prop :=
  t.outputs.sum = t.inputs.sum + t.subsidy

/-- Hard supply cap state transition across blocks. -/
structure SupplyState where
  supplyCap : Nat
  circulatingSupply : Nat
  nextBlockSubsidy : Nat
  deriving Repr, DecidableEq

/-- Valid emission predicate: next subsidy never pushes circulating supply past the hard cap. -/
def ValidEmissionStep (s : SupplyState) : Prop :=
  s.circulatingSupply + s.nextBlockSubsidy ≤ s.supplyCap

/-- Spend-set transition preventing double-spends across confirmed history. -/
structure SpendTransition where
  spentIds : List Nat
  newSpendIds : List Nat
  deriving Repr, DecidableEq

/-- Valid spend batch: no new spend ID was previously spent and no duplicates appear in the batch. -/
def ValidSpendBatch (st : SpendTransition) : Prop :=
  (∀ id, id ∈ st.newSpendIds → id ∉ st.spentIds) ∧
  st.newSpendIds.Nodup

/-- Every transition `valid` accepts pays out exactly inputs plus subsidy. -/
def ConservationOfValueFor (valid : ValueTransition → Prop) : Prop :=
  ∀ (t : ValueTransition),
    valid t →
    t.outputs.sum ≤ t.inputs.sum + t.subsidy ∧
    t.inputs.sum + t.subsidy ≤ t.outputs.sum

/-- Locked Constitutional Statement 1: `conservation_of_value`. -/
def ConservationOfValueStmt : Prop := ConservationOfValueFor ValidValueTransition

/-- Every step `valid` accepts keeps supply within the cap. -/
def SupplyCapBoundFor (valid : SupplyState → Prop) : Prop :=
  ∀ (s : SupplyState),
    valid s →
    s.circulatingSupply ≤ s.supplyCap ∧
    s.circulatingSupply + s.nextBlockSubsidy ≤ s.supplyCap

/-- Locked Constitutional Statement 2: `supply_cap_bound`. -/
def SupplyCapBoundStmt : Prop := SupplyCapBoundFor ValidEmissionStep

/-- No batch `valid` accepts spends an ID twice, in history or in the batch. -/
def NoDoubleSpendFor (valid : SpendTransition → Prop) : Prop :=
  ∀ (st : SpendTransition) (id : Nat),
    valid st →
    id ∈ st.newSpendIds →
    id ∉ st.spentIds ∧ st.newSpendIds.count id = 1

/-- Locked Constitutional Statement 3: `no_double_spend`. A spent ID is new, and the
batch spends it once. -/
def NoDoubleSpendStmt : Prop := NoDoubleSpendFor ValidSpendBatch

end MonetaryInvariants
