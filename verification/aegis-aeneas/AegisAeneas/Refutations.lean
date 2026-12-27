import AegisAeneas.LimitsSpec

/-!
For each condition in `LimitsSpec.lean`, a wrong function that fails it. So the inputs that each
condition speaks about exist, among them an approval that counts and a payment above a limit.
-/

open Aeneas Aeneas.Std Result
open aegis_check

namespace AegisAeneas

private theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simpa using h

private def zeros : Std.Array Std.U8 32#usize := Array.repeat 32#usize 0#u8
private def ones : Std.Array Std.U8 32#usize := Array.repeat 32#usize 1#u8

/-- One satoshi to the payee "a", in an approval of its own. -/
private def earlier : rules.Approval where
  txid := ones
  time := 0#u64
  debit := 1#u64
  voided := false
  paid := .from [⟨"a", alloc.vec.Vec.new Std.U8, 1#u64⟩] (by scalar_tac)

/-- Every limit is zero, both clocks stand at zero, and one approval counts. -/
private def rust : rules.Context where
  now := 0#u64
  account := ⟨.P2wpkh, Array.repeat 4#usize 0#u8, alloc.vec.Vec.new _, ⟨none, none⟩, ⟨0#u32, 0#u32⟩⟩
  payees := alloc.vec.Vec.new _
  rules := ⟨0#u64, 0#u64, 0#u64, 0#u64, 0#u64, false⟩
  history := .from [earlier] (by scalar_tac)
  chain := ⟨0#u64, 0#u64, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    alloc.vec.Vec.new _, 0#u64⟩
  intended := none
  hold := none

private def context : Aegis.Checker.Context where
  now := 0
  account := ⟨.p2wpkh, [], [], fun _ => none, fun _ => 0⟩
  payees := []
  rules := ⟨0, 0, 0, 0, 0, false⟩
  history := [approval earlier]
  chain := ⟨0, 0, [], [], [], [], 0⟩
  intended := none

/-- One output, to nobody that the phone knows. -/
private def payment : Aegis.Checker.Psbt where
  psbtVersion := 2
  globalKeys := []
  txid := bytes zeros.val
  txVersion := 2
  locktime := 0
  inputs := []
  outputs := [⟨⟨1, []⟩, [], [], none⟩]

private theorem same : Same rust zeros context payment := by
  constructor <;> rfl

theorem window_total_refuted : WindowTotalRefutedStmt := ⟨fun _ _ _ => ok 0#u128, fun h => by
  obtain ⟨t, ht, hv⟩ := h rust zeros context payment same 1#u64
  obtain rfl := ok_inj ht
  revert hv
  decide⟩

theorem payee_window_total_refuted : PayeeWindowTotalRefutedStmt :=
  ⟨fun _ _ _ _ _ => ok 0#u128, fun h => by
    let e : Aegis.Checker.Payee := ⟨"a", [], 0, 0, none, none, none⟩
    obtain ⟨t, ht, hv⟩ := h (BuiltinFn rules.Paid Bool)
      (fun q => ok (q.payee == e.name || Aegis.Checker.onName context e (bytes q.script.val)))
      rust zeros context payment e same (fun _ => rfl) (by decide) 1#u64
    obtain rfl := ok_inj ht
    revert hv
    decide⟩

theorem waived_refuted : WaivedRefutedStmt := ⟨fun _ _ _ _ _ => ok true, fun h => by
  have := ok_inj (h (BuiltinFn rules.CapKind Bool) (fun k => ok (capKind k == .payment))
    rust zeros context payment .payment (some 0#u64) same (fun _ => rfl) rfl)
  revert this
  decide⟩

theorem broken_limits_refuted : BrokenLimitsRefutedStmt :=
  ⟨fun _ _ _ => ok ⟨none, none, none⟩, fun h => by
    obtain ⟨b, hb, hv⟩ := h rust zeros context payment 1#u128 same (by decide) (by decide)
    obtain rfl := ok_inj hb
    revert hv
    decide⟩

end AegisAeneas
