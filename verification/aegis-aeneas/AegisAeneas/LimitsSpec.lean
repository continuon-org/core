import AegisAeneas.Generated
import AegisChecker.RulesSpec

/-!
What is proved about the translated spending limits, and the definitions the statements need.

Read this file to know what the proofs say. `Generated.lean` is the translation of
`crates/aegis-check/src/limits.rs`, and `RulesSpec.lean` has the locked rules. Every statement says
that the function returns `ok`, so it never panics, never overflows and always finishes. Running out
of memory is left out.

Each `XStmt` is a condition `XFor` applied to the translated function. `XRefutedStmt` says that some
function fails `XFor`.
-/

open Aeneas Aeneas.Std Result
open aegis_check

namespace AegisAeneas

/-! ## Reading Rust values as values of the rules

A Rust `String` is a Lean `String` in the translation, so names need no conversion. -/

/-- Rust bytes. -/
def bytes (l : List Std.U8) : List UInt8 := l.map fun b => UInt8.ofNat b.val

def paid (q : rules.Paid) : Aegis.Checker.Paid where
  payee := q.payee
  script := bytes q.script.val
  amount := q.amount.val

def approval (a : rules.Approval) : Aegis.Checker.Approval where
  txid := bytes a.txid.val
  time := a.time.val
  debit := a.debit.val
  voided := a.voided
  paid := a.paid.val.map paid

def capKind : rules.CapKind → Aegis.Checker.CapKind
  | .Payee n => .payee n
  | .PayeeDay n => .payeeDay n
  | .PayeeMonth n => .payeeMonth n
  | .Payment => .payment
  | .Day => .day
  | .Month => .month

def holdRecord (h : rules.HoldRecord) : Aegis.Checker.HoldRecord where
  txid := bytes h.txid.val
  confirmedAt := h.confirmed_at.val
  tipAtConfirm := h.tip_at_confirm.val
  caps := h.caps.val.map fun c => (capKind c.1, c.2.val)

/-- The Rust context `r` and transaction hash `txid` hold what the context `ctx` and the transaction
`p` of the rules hold, in every part that the limits read. Payees, addresses and inputs are not among
them. -/
structure Same (r : rules.Context) (txid : Std.Array Std.U8 32#usize)
    (ctx : Aegis.Checker.Context) (p : Aegis.Checker.Psbt) : Prop where
  txid : p.txid = bytes txid.val
  now : ctx.now = r.now.val
  mtp : ctx.chain.mtp = r.chain.mtp.val
  syncedAt : ctx.chain.syncedAt = r.chain.synced_at.val
  paymentCap : ctx.rules.paymentCap = r.rules.payment_cap.val
  dayCap : ctx.rules.dayCap = r.rules.day_cap.val
  monthCap : ctx.rules.monthCap = r.rules.month_cap.val
  history : ctx.history = r.history.val.map approval
  hold : ctx.hold = r.hold.map holdRecord

/-- The function argument `h` always returns, and answers `g`. -/
def Answers {F α : Type} (inst : core.ops.function.Fn F α Bool) (h : F) (g : α → Bool) : Prop :=
  ∀ x, inst.call h x = ok (g x)

/-! ## What earlier approvals still count -/

/-- `f` always returns, and gives the locked `windowTotal`. -/
def WindowTotalMatchesFor
    (f : rules.Context → Std.Array Std.U8 32#usize → Std.U64 → Result Std.U128) : Prop :=
  ∀ r txid ctx p, Same r txid ctx p → ∀ len, ∃ t, f r txid len = ok t ∧
    t.val = Aegis.Checker.windowTotal ctx p len.val

def WindowTotalMatchesStmt : Prop := WindowTotalMatchesFor limits.window_total

/-- `f` always returns, and gives the locked `payeeWindowTotal` of the payee `e`. It assumes that
the caller's function picks the outputs that the rule picks, and that the history lists fewer than
2^64 paid outputs, since more do not fit in memory. -/
def PayeeWindowTotalMatchesFor
    (f : ∀ {F : Type}, core.ops.function.Fn F rules.Paid Bool → rules.Context →
      Std.Array Std.U8 32#usize → Std.U64 → F → Result Std.U128) : Prop :=
  ∀ {F : Type} (inst : core.ops.function.Fn F rules.Paid Bool) (h : F) r txid ctx p e,
    Same r txid ctx p →
    Answers inst h (fun q => q.payee == e.name || Aegis.Checker.onName ctx e (bytes q.script.val)) →
    (r.history.val.map fun a => a.paid.val.length).sum < 2 ^ 64 →
    ∀ len, ∃ t, f inst r txid len h = ok t ∧
      t.val = Aegis.Checker.payeeWindowTotal ctx p e len.val

def PayeeWindowTotalMatchesStmt : Prop := PayeeWindowTotalMatchesFor @limits.payee_window_total

/-! ## The timed hold -/

/-- `f` always returns, and gives the locked `waived` for the limit `c`. It assumes that the caller
gives what `c` is now, and a function that tells `c` from the other limits. -/
def WaivedMatchesFor
    (f : ∀ {F : Type}, core.ops.function.Fn F rules.CapKind Bool → rules.Context →
      Std.Array Std.U8 32#usize → Option Std.U64 → F → Result Bool) : Prop :=
  ∀ {F : Type} (inst : core.ops.function.Fn F rules.CapKind Bool) (h : F) r txid ctx p c limit,
    Same r txid ctx p → Answers inst h (fun k => capKind k == c) →
    limit.map (fun l : Std.U64 => l.val) = Aegis.Checker.capLimit ctx c →
    f inst r txid limit h = ok (Aegis.Checker.waived ctx p c)

def WaivedMatchesStmt : Prop := WaivedMatchesFor @limits.waived

/-! ## The wallet-wide limits -/

/-- The findings that a caller makes from the result, in its order. -/
def findings (b : limits.Broken) : List Aegis.Checker.Finding :=
  (b.payment.toList.map fun t => .paymentCapExceeded t.val) ++
  (b.day.toList.map fun t => .dayCapExceeded t.val) ++
  (b.month.toList.map fun t => .monthCapExceeded t.val)

/-- `f` always returns, and gives exactly the findings of the locked `debitCapFindings`, for every
transaction that is not a transfer to the owner alone and takes at most 21 million BTC out of the
wallet. The caller refuses larger amounts first and leaves such transfers out. -/
def BrokenLimitsMatchesFor
    (f : rules.Context → Std.Array Std.U8 32#usize → Std.U128 → Result limits.Broken) : Prop :=
  ∀ r txid ctx p debit, Same r txid ctx p → Aegis.Checker.ownerOnly ctx p = false →
    debit.val ≤ Aegis.Checker.maxMoney →
    ∃ b, f r txid debit = ok b ∧ findings b = Aegis.Checker.debitCapFindings ctx p debit.val

def BrokenLimitsMatchesStmt : Prop := BrokenLimitsMatchesFor limits.broken_limits

/-! ## The conditions are not empty

One wrong function that fails each condition. That does not show that every other one does. For that,
read the condition: it fixes the result for every input. -/

def WindowTotalRefutedStmt : Prop := ∃ f, ¬ WindowTotalMatchesFor f
def PayeeWindowTotalRefutedStmt : Prop := ∃ f, ¬ PayeeWindowTotalMatchesFor @f
def WaivedRefutedStmt : Prop := ∃ f, ¬ WaivedMatchesFor @f
def BrokenLimitsRefutedStmt : Prop := ∃ f, ¬ BrokenLimitsMatchesFor f

end AegisAeneas
