import AegisAeneas.LimitsSpec

/-! The proofs of the statements in `LimitsSpec.lean`. -/

open Aeneas Aeneas.Std Result
open aegis_check

namespace AegisAeneas

/-! ## Bytes and transaction hashes -/

theorem byte_inj {a b : Std.U8} (h : UInt8.ofNat a.val = UInt8.ofNat b.val) : a = b := by
  have h := congrArg UInt8.toNat h
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  simp only [UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact UScalar.eq_of_val_eq h

theorem bytes_inj {a b : List Std.U8} (h : bytes a = bytes b) : a = b :=
  List.map_injective_iff.mpr (fun _ _ => byte_inj) h

theorem allM_eq : ∀ l m : List Std.U8, l.length = m.length →
    List.allM (fun (x, y) => do let b ← core.cmp.PartialEqU8.ne x y; ok (¬ b)) (List.zip l m)
      = ok (decide (l = m))
  | [], [], _ => by simp [pure]
  | a :: s, b :: t, h => by
    have ih := allM_eq s t (by simpa using h)
    simp only [List.zip_cons_cons, List.allM, ih]
    by_cases e : a = b
    · simp [core.cmp.impls.PartialEqU8.ne, e]
    · simp [core.cmp.impls.PartialEqU8.ne, e, pure]

/-- Rust's comparison of two transaction hashes. -/
theorem txid_eq (a b : Std.Array Std.U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
      = ok (decide (bytes a.val = bytes b.val)) := by
  have ha : a.val.length = 32 := by scalar_tac
  have hb : b.val.length = 32 := by scalar_tac
  unfold core.array.equality.PartialEqArray.eq
  rw [ite_eq_left (by scalar_tac)]
  erw [allM_eq a.val b.val (ha.trans hb.symm)]
  congr 1
  exact decide_eq_decide.mpr ⟨fun h => by rw [h], bytes_inj⟩

/-! ## Library functions -/

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ v, m = ok v ∧ P v := by
  cases m using Result.cases with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-! ## Loops over a slice -/

/-- A loop that adds up `g` over a slice. -/
theorem sum_loop {T : Type} (s : Slice T) (g : T → Nat)
    (body : core.slice.iter.Iter T → Std.U128 →
      Result (ControlFlow (core.slice.iter.Iter T × Std.U128) Std.U128))
    (hend : ∀ total, body ⟨s, s.val.length⟩ total = ok (.done total))
    (hstep : ∀ (i : Nat) (h : i < s.val.length) (total : Std.U128),
      total.val + g s.val[i] ≤ U128.max →
      ∃ t, body ⟨s, i⟩ total = ok (.cont (⟨s, i + 1⟩, t)) ∧ t.val = total.val + g s.val[i])
    (hmax : (s.val.map g).sum ≤ U128.max) :
    ∃ t, loop (fun (it, total) => body it total) (⟨s, 0⟩, 0#u128) = ok t ∧
      t.val = (s.val.map g).sum := by
  suffices ∀ n i (total : Std.U128), i + n = s.val.length →
      total.val = ((s.val.take i).map g).sum →
      ∃ t, loop (fun (it, total) => body it total) (⟨s, i⟩, total) = ok t ∧
        t.val = (s.val.map g).sum from this s.val.length 0 0#u128 (by omega) (by simp)
  intro n
  induction n with
  | zero =>
    intro i total hi ht
    obtain rfl : i = s.val.length := by omega
    refine ⟨total, ?_, by simpa using ht⟩
    rw [loop]
    simp only [hend, bind_ok]
  | succ n ih =>
    intro i total hi ht
    have hlt : i < s.val.length := by omega
    have hsum : ((s.val.take (i + 1)).map g).sum = total.val + g s.val[i] := by
      rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append, ht]
      simp
    have hle : ((s.val.take (i + 1)).map g).sum ≤ (s.val.map g).sum := by
      conv_rhs => rw [← List.take_append_drop (i + 1) s.val, List.map_append, List.sum_append]
      omega
    obtain ⟨t, hb, hv⟩ := hstep i hlt total (by omega)
    obtain ⟨r, hr, hrv⟩ := ih (i + 1) t (by omega) (by omega)
    refine ⟨r, ?_, hrv⟩
    rw [loop]
    simp only [hb, bind_ok]
    exact hr

theorem next_end {T : Type} (s : Slice T) :
    core.slice.iter.IteratorSliceIter.next ⟨s, s.val.length⟩ = ok (none, ⟨s, s.val.length⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_right (by simp [Slice.len])]

theorem next_step {T : Type} (s : Slice T) (i : Nat) (h : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some s.val[i], ⟨s, i + 1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_left (by simpa [Slice.len] using h)]
  rfl

theorem sum_le_mul {T : Type} (l : List T) (g : T → Nat) (m : Nat) (h : ∀ x ∈ l, g x ≤ m) :
    (l.map g).sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    omega

theorem sum_filter {T : Type} (l : List T) (p : T → Bool) (g : T → Nat) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

theorem u64_max (x : Std.U64) : x.val ≤ 2 ^ 64 - 1 := by scalar_tac

theorem u128_max : U128.max = 2 ^ 128 - 1 := by simp [U128.max_eq]

theorem slice_length {T : Type} (s : Slice T) : s.val.length ≤ 2 ^ 64 - 1 := by
  have := s.property
  have : Usize.max ≤ 2 ^ 64 - 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  omega

/-! ## Clocks -/

theorem day_eq : rules.DAY.val = Aegis.Checker.day := by
  unfold rules.DAY
  rfl

theorem plus_eq (a b : Std.U64) : ∃ t, limits.plus a b = ok t ∧ t.val = a.val + b.val := by
  have ha := u64_max a
  have hb := u64_max b
  have hm := u128_max
  unfold limits.plus
  simp only [lift, bind_ok]
  obtain ⟨t, ht, hv⟩ := ok_of_spec (U128.add_spec (x := UScalar.cast .U128 a)
    (y := UScalar.cast .U128 b) (by simp only [U64.cast_U128_val_eq]; omega))
  exact ⟨t, ht, by simpa using hv⟩

/-- The rules' clock is the earlier of the two clocks. -/
theorem rule_eq (c : time.Clocks) :
    ∃ rt : Std.U64, time.Clocks.rule c = ok rt ∧ rt.val = min c.phone.val c.mtp.val := by
  unfold time.Clocks.rule
  by_cases h : c.phone < c.mtp
  · have h' : c.phone.val < c.mtp.val := h
    exact ⟨c.phone, by simp only [h, ↓reduceIte], by omega⟩
  · have h' : ¬ c.phone.val < c.mtp.val := h
    exact ⟨c.mtp, by simp only [h, ↓reduceIte], by omega⟩

theorem reached_eq (rt : Std.U64) (t : Std.U128) :
    time.RuleTime.reached rt t = ok (decide (t.val ≤ rt.val)) := by
  unfold time.RuleTime.reached
  simp only [bind_ok, lift]
  congr 1

/-! ## Approvals that still count -/

/-- The condition in the locked `counted`. -/
def countedNow (ctx : Aegis.Checker.Context) (p : Aegis.Checker.Psbt) (len : Nat)
    (h : Aegis.Checker.Approval) : Bool :=
  !h.voided && h.txid != p.txid && decide (Aegis.Checker.clock ctx p < h.time + len)

theorem counts_eq {r txid ctx p} (hs : Same r txid ctx p) (a : rules.Approval) (len : Std.U64) :
    limits.counts r txid a len = ok (countedNow ctx p len.val (approval a)) := by
  obtain ⟨t, ht, hv⟩ := plus_eq a.time len
  obtain ⟨rt, hrt, hrv⟩ := rule_eq { phone := r.now, mtp := r.chain.mtp }
  unfold limits.counts
  simp only [txid_eq, bind_ok, countedNow, approval, hs.txid, Aegis.Checker.clock, hs.now, hs.mtp,
    limits.clocks, time.Clocks.new, ht, hrt, reached_eq, hv, hrv]
  cases a.voided
  · by_cases h : bytes a.txid.val = bytes txid.val
    · simp [h]
    · have hne : (bytes a.txid.val != bytes txid.val) = true := bne_iff_ne.mpr h
      simp only [h, hne, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
        decide_eq_true_eq]
      congr 1
      apply decide_eq_decide.mpr
      show ¬ a.time.val + len.val ≤ min r.now.val r.chain.mtp.val ↔
        min r.now.val r.chain.mtp.val < a.time.val + len.val
      omega
  · simp

/-! ## Totals -/

theorem window_total_step (r : rules.Context) (txid : Std.Array Std.U8 32#usize) (len : Std.U64)
    (s : Slice rules.Approval) (i : Nat) (h : i < s.val.length) (total : Std.U128) :
    limits.window_total_loop.body r.now r.account r.payees r.history r.chain r.intended r.hold r.rules
        txid len ⟨s, i⟩ total =
      (do let b ← limits.counts r txid s.val[i] len
          if b then
            let t ← total + UScalar.cast .U128 s.val[i].debit
            ok (.cont (⟨s, i + 1⟩, t))
          else ok (.cont (⟨s, i + 1⟩, total))) := by
  unfold limits.window_total_loop.body
  simp only [next_step s i h, bind_ok, lift]
  rfl

theorem window_total_matches : WindowTotalMatchesStmt := by
  intro r txid ctx p hs len
  let g : rules.Approval → Nat := fun a =>
    if countedNow ctx p len.val (approval a) then a.debit.val else 0
  have hle : ∀ a, g a ≤ 2 ^ 64 - 1 := fun a => by
    have := u64_max a.debit
    simp only [g]; split <;> omega
  have hm := u128_max
  obtain ⟨t, ht, hv⟩ := sum_loop (alloc.vec.Vec.deref r.history) g
    (fun it total => limits.window_total_loop.body r.now r.account r.payees r.history r.chain
      r.intended r.hold r.rules txid len it total)
    (fun total => by
      unfold limits.window_total_loop.body
      simp only [next_end, bind_ok]
      rfl)
    (fun i h total hmax => by
      rw [window_total_step r txid len _ i h, counts_eq hs]
      simp only [bind_ok]
      generalize (alloc.vec.Vec.deref r.history).val[i] = a at *
      by_cases hc : countedNow ctx p len.val (approval a) = true
      · simp only [hc, ↓reduceIte, g] at hmax ⊢
        obtain ⟨t, ht, hv⟩ := ok_of_spec (U128.add_spec (x := total)
          (y := UScalar.cast .U128 a.debit) (by simpa using hmax))
        exact ⟨t, by simp only [ht, bind_ok], by simpa using hv⟩
      · simp only [hc, g] 
        exact ⟨total, rfl, rfl⟩)
    (by
      have h1 := sum_le_mul (alloc.vec.Vec.deref r.history).val g _ fun x _ => hle x
      have h2 := slice_length (alloc.vec.Vec.deref r.history)
      have h3 := Nat.mul_le_mul_right (2 ^ 64 - 1) h2
      omega)
  refine ⟨t, by
    unfold limits.window_total limits.window_total_loop
    simp only [core.slice.Slice.iter, bind_ok]
    exact ht, hv.trans ?_⟩
  have : Aegis.Checker.windowTotal ctx p len.val = ((ctx.history.filter (countedNow ctx p len.val)).map
      Aegis.Checker.Approval.debit).sum := rfl
  rw [this, sum_filter, hs.history, List.map_map, deref_val]
  rfl

theorem window_total_le {r txid ctx p} (hs : Same r txid ctx p) (len : Nat) :
    Aegis.Checker.windowTotal ctx p len ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
  have : Aegis.Checker.windowTotal ctx p len = ((ctx.history.filter (countedNow ctx p len)).map
      Aegis.Checker.Approval.debit).sum := rfl
  rw [this, sum_filter, hs.history, List.map_map]
  refine (sum_le_mul _ _ (2 ^ 64 - 1) fun a _ => ?_).trans
    (Nat.mul_le_mul_right _ (deref_val r.history ▸ slice_length (alloc.vec.Vec.deref r.history)))
  have := u64_max a.debit
  show (if countedNow ctx p len (approval a) then a.debit.val else 0) ≤ _
  split <;> omega

theorem paid_total_step {F : Type} (inst : core.ops.function.Fn F rules.Paid Bool) (f : F)
    (s : Slice rules.Paid) (i : Nat) (h : i < s.val.length) (total : Std.U128) :
    limits.paid_total_loop.body inst f ⟨s, i⟩ total =
      (do let b ← inst.call f s.val[i]
          if b then
            let t ← total + UScalar.cast .U128 s.val[i].amount
            ok (.cont (⟨s, i + 1⟩, t))
          else ok (.cont (⟨s, i + 1⟩, total))) := by
  unfold limits.paid_total_loop.body
  simp only [next_step s i h, bind_ok, lift]
  rfl

theorem paid_total_eq {F : Type} (inst : core.ops.function.Fn F rules.Paid Bool) (h : F)
    (q : rules.Paid → Bool) (hq : Answers inst h q) (s : Slice rules.Paid) :
    ∃ t, limits.paid_total inst s h = ok t ∧
      t.val = (s.val.map fun x => if q x then x.amount.val else 0).sum := by
  have hle : ∀ x : rules.Paid, (if q x then x.amount.val else 0) ≤ 2 ^ 64 - 1 := fun x => by
    have := u64_max x.amount
    split <;> omega
  have hm := u128_max
  unfold limits.paid_total limits.paid_total_loop
  simp only [core.slice.Slice.iter, bind_ok]
  exact sum_loop s (fun x => if q x then x.amount.val else 0) (fun it total => limits.paid_total_loop.body inst h it total)
    (fun total => by
      unfold limits.paid_total_loop.body
      simp only [next_end, bind_ok]
      rfl)
    (fun i hi total hmax => by
      rw [paid_total_step inst h s i hi, hq]
      simp only [bind_ok]
      generalize s.val[i] = x at *
      by_cases hc : q x = true
      · simp only [hc, ↓reduceIte] at hmax ⊢
        obtain ⟨t, ht, hv⟩ := ok_of_spec (U128.add_spec (x := total)
          (y := UScalar.cast .U128 x.amount) (by simpa using hmax))
        exact ⟨t, by simp only [ht, bind_ok], by simpa using hv⟩
      · simp only [hc]
        exact ⟨total, rfl, rfl⟩)
    (by
      have h1 := sum_le_mul s.val (fun x => if q x then x.amount.val else 0) _ fun x _ => hle x
      have h2 := slice_length s
      have h3 := Nat.mul_le_mul_right (2 ^ 64 - 1) h2
      omega)

theorem sum_le_sum {T : Type} (l : List T) (f g : T → Nat) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; simp only [List.map_cons, List.sum_cons]; omega

theorem sum_mul_right {T : Type} (l : List T) (f : T → Nat) (m : Nat) :
    (l.map fun x => f x * m).sum = (l.map f).sum * m := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem payee_window_total_step {F : Type} (inst : core.ops.function.Fn F rules.Paid Bool) (f : F)
    (r : rules.Context) (txid : Std.Array Std.U8 32#usize) (len : Std.U64)
    (s : Slice rules.Approval) (i : Nat) (h : i < s.val.length) (total : Std.U128) :
    limits.payee_window_total_loop.body inst r.now r.account r.payees r.history r.chain r.intended
        r.hold r.rules txid len f ⟨s, i⟩ total =
      (do let b ← limits.counts r txid s.val[i] len
          if b then
            let n ← limits.paid_total inst (alloc.vec.Vec.deref s.val[i].paid) f
            let t ← total + n
            ok (.cont (⟨s, i + 1⟩, t))
          else ok (.cont (⟨s, i + 1⟩, total))) := by
  unfold limits.payee_window_total_loop.body
  simp only [next_step s i h, bind_ok]
  rfl

theorem payee_window_total_matches : PayeeWindowTotalMatchesStmt := by
  intro F inst h r txid ctx p e hs hq hfew len
  generalize hqq : (fun q : rules.Paid => q.payee == e.name ||
    Aegis.Checker.onName ctx e (bytes q.script.val)) = q at hq
  let paidIn : rules.Approval → Nat := fun a =>
    (a.paid.val.map fun x => if q x then x.amount.val else 0).sum
  let g : rules.Approval → Nat := fun a =>
    if countedNow ctx p len.val (approval a) then paidIn a else 0
  have hle : ∀ a, g a ≤ a.paid.val.length * (2 ^ 64 - 1) := fun a => by
    have : paidIn a ≤ a.paid.val.length * (2 ^ 64 - 1) := sum_le_mul _ _ _ fun x _ => by
      have := u64_max x.amount
      split <;> omega
    simp only [g]; split <;> omega
  have hm := u128_max
  obtain ⟨t, ht, hv⟩ := sum_loop (alloc.vec.Vec.deref r.history) g
    (fun it total => limits.payee_window_total_loop.body inst r.now r.account r.payees r.history
      r.chain r.intended r.hold r.rules txid len h it total)
    (fun total => by
      unfold limits.payee_window_total_loop.body
      simp only [next_end, bind_ok]
      rfl)
    (fun i hi total hmax => by
      rw [payee_window_total_step inst h r txid len _ i hi, counts_eq hs]
      simp only [bind_ok]
      generalize (alloc.vec.Vec.deref r.history).val[i] = a at *
      by_cases hc : countedNow ctx p len.val (approval a) = true
      · simp only [hc, ↓reduceIte, g] at hmax ⊢
        obtain ⟨b, hb, hbv⟩ := paid_total_eq inst h q hq (alloc.vec.Vec.deref a.paid)
        rw [deref_val] at hbv
        have hbv : b.val = paidIn a := hbv
        simp only [hb, bind_ok]
        obtain ⟨t, ht, hv⟩ := ok_of_spec (U128.add_spec (x := total) (y := b)
          (by rw [hbv]; exact hmax))
        exact ⟨t, by simp only [ht, bind_ok], by rw [hv, hbv]⟩
      · simp only [hc, g]
        exact ⟨total, rfl, rfl⟩)
    (by
      have h1 := sum_le_sum r.history.val g _ hle
      rw [sum_mul_right] at h1
      have h3 := Nat.mul_le_mul_right (2 ^ 64 - 1) (Nat.le_sub_one_of_lt hfew)
      rw [deref_val]
      omega)
  refine ⟨t, by
    unfold limits.payee_window_total limits.payee_window_total_loop
    simp only [core.slice.Slice.iter, bind_ok]
    exact ht, hv.trans ?_⟩
  have : Aegis.Checker.payeeWindowTotal ctx p e len.val =
      ((ctx.history.filter (countedNow ctx p len.val)).map fun h =>
        ((h.paid.filter fun q => q.payee == e.name || Aegis.Checker.onName ctx e q.script).map
          Aegis.Checker.Paid.amount).sum).sum := rfl
  rw [this, sum_filter, hs.history, List.map_map, deref_val]
  subst hqq
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [g, paidIn, Function.comp, sum_filter]
  congr 1
  simp only [approval, List.map_map]
  rfl

/-! ## The timed hold -/

theorem covers_end {F : Type} (inst : core.ops.function.Fn F rules.CapKind Bool) (f : F)
    (l : Std.U64) (s : Slice (rules.CapKind × Std.U64)) :
    limits.covers_loop.body inst f l ⟨s, s.val.length⟩ = ok (.done false) := by
  unfold limits.covers_loop.body
  simp only [next_end, bind_ok]
  rfl

theorem covers_step {F : Type} (inst : core.ops.function.Fn F rules.CapKind Bool) (f : F)
    (l : Std.U64) (s : Slice (rules.CapKind × Std.U64)) (i : Nat) (h : i < s.val.length) :
    limits.covers_loop.body inst f l ⟨s, i⟩ =
      (do let b ← inst.call f s.val[i].1
          if b then
            if s.val[i].2 ≤ l then ok (.done true) else ok (.cont ⟨s, i + 1⟩)
          else ok (.cont ⟨s, i + 1⟩)) := by
  unfold limits.covers_loop.body
  simp only [next_step s i h, bind_ok]
  rfl

theorem covers_eq {F : Type} (inst : core.ops.function.Fn F rules.CapKind Bool) (h : F)
    (q : rules.CapKind → Bool) (hq : Answers inst h q) (s : Slice (rules.CapKind × Std.U64))
    (l : Std.U64) :
    limits.covers inst s (some l) h = ok (s.val.any fun c => q c.1 && decide (c.2.val ≤ l.val)) := by
  suffices ∀ n i, i + n = s.val.length →
      loop (fun it => limits.covers_loop.body inst h l it) ⟨s, i⟩ =
        ok ((s.val.drop i).any fun c => q c.1 && decide (c.2.val ≤ l.val)) by
    unfold limits.covers limits.covers_loop
    simp only [core.slice.Slice.iter, bind_ok]
    simpa only [List.drop_zero] using this s.val.length 0 (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = s.val.length := by omega
    rw [loop]
    simp only [covers_end, bind_ok, List.drop_length, List.any_nil]
  | succ n ih =>
    intro i hi
    have hlt : i < s.val.length := by omega
    rw [loop, List.drop_eq_getElem_cons hlt]
    simp only [covers_step inst h l s i hlt, hq _, bind_ok, List.any_cons]
    generalize s.val[i] = c at *
    have hle : (c.2 ≤ l) = (c.2.val ≤ l.val) := propext (UScalar.le_equiv _ _)
    by_cases h1 : q c.1 = true <;> by_cases h2 : c.2.val ≤ l.val <;>
      simp [h1, h2, hle, ih (i + 1) (by omega)]

theorem waived_matches : WaivedMatchesStmt := by
  intro F inst h r txid ctx p c limit hs hq hl
  unfold limits.waived Aegis.Checker.waived Aegis.Checker.holdFor
  rw [hs.hold]
  cases r.hold with
  | none => rfl
  | some rec =>
    simp only [Option.map_some, txid_eq, bind_ok, holdRecord, hs.txid]
    by_cases ht : bytes rec.txid.val = bytes txid.val
    · have hc : limits.covers inst (alloc.vec.Vec.deref rec.caps) limit h =
          ok (Aegis.Checker.covers ctx (holdRecord rec) c) := by
        unfold Aegis.Checker.covers
        rw [← hl]
        cases limit with
        | none => simp [limits.covers, holdRecord]
        | some l =>
          rw [covers_eq inst h _ hq]
          simp only [holdRecord, Option.map_some, List.any_map, deref_val]
          rfl
      obtain ⟨t, ht', hv⟩ := plus_eq rec.confirmed_at rules.DAY
      obtain ⟨rt, hrt, hrv⟩ := rule_eq { phone := r.now, mtp := r.chain.mtp }
      have hday : (rules.DAY).val = Aegis.Checker.day := day_eq
      have hsync : time.Clocks.synced_within { phone := r.now, mtp := r.chain.mtp } r.chain.synced_at 3600#u64
          = ok (decide (r.now.val ≤ r.chain.synced_at.val + 3600)) := by
        have h1 := u64_max r.chain.synced_at
        have hm := u128_max
        unfold time.Clocks.synced_within
        simp only [lift, bind_ok]
        obtain ⟨t, ht, hv⟩ := ok_of_spec (U128.add_spec
          (x := core.convert.num.FromU128U64.from r.chain.synced_at)
          (y := core.convert.num.FromU128U64.from 3600#u64)
          (by simp only [core.convert.num.FromU128U64.from_val_eq]; simp; omega))
        rw [ht]
        simp only [bind_ok]
        refine congrArg ok (decide_eq_decide.mpr ?_)
        rw [UScalar.le_equiv, hv]
        simp only [core.convert.num.FromU128U64.from_val_eq]
        exact Iff.rfl
      simp only [ht, decide_true, ↓reduceIte, hc, bind_ok, limits.clocks, time.Clocks.new, hsync, ht', hrt,
        reached_eq, hrv, hs.now, hs.mtp, hs.syncedAt, hv, hday]
      show _ = ok (Aegis.Checker.covers ctx (holdRecord rec) c && _ && _ && _)
      cases Aegis.Checker.covers ctx (holdRecord rec) c
      · simp
      · by_cases h2 : r.now.val ≤ r.chain.synced_at.val + 3600
        · simp [h2]
        · simp [h2]
    · simp [ht]

/-! ## The wallet-wide limits -/

theorem above_eq {F : Type} (inst : core.ops.function.Fn F rules.CapKind Bool) (h : F)
    {r txid ctx p} (c : Aegis.Checker.CapKind) (limit : Std.U64) (total : Std.U128)
    (hs : Same r txid ctx p) (hq : Answers inst h (fun k => capKind k == c))
    (hl : Aegis.Checker.capLimit ctx c = some limit.val) :
    limits.above inst r txid limit total h =
      ok (if decide (total.val ≤ limit.val) || Aegis.Checker.waived ctx p c then none else some total) := by
  unfold limits.above
  simp only [lift, bind_ok, waived_matches inst h r txid ctx p c (some limit) hs hq hl.symm]
  have hle : (total ≤ UScalar.cast .U128 limit) = (total.val ≤ limit.val) :=
    propext (by rw [UScalar.le_equiv, U64.cast_U128_val_eq])
  by_cases h1 : total.val ≤ limit.val
  · simp [hle, h1]
  · cases Aegis.Checker.waived ctx p c <;> simp [hle, h1]

theorem broken_limits_matches : BrokenLimitsMatchesStmt := by
  intro r txid ctx p debit hs ho hd
  have hm := u128_max
  have hmoney : Aegis.Checker.maxMoney = 2100000000000000 := rfl
  obtain ⟨d, hdt, hdv⟩ := window_total_matches r txid ctx p hs rules.DAY
  have hdle := window_total_le hs (rules.DAY).val
  obtain ⟨day, hday, hdayv⟩ := ok_of_spec (U128.add_spec (x := d) (y := debit) (by omega))
  obtain ⟨len, hlen, hlenv⟩ := ok_of_spec (U64.mul_spec (x := 30#u64) (y := rules.DAY)
    (by
      have hday : Aegis.Checker.day = 86400 := rfl
      have h30 : (30#u64).val = 30 := rfl
      rw [day_eq, hday, h30, U64.max_eq]
      omega))
  obtain ⟨m, hmt, hmv⟩ := window_total_matches r txid ctx p hs len
  have hmle := window_total_le hs len.val
  obtain ⟨month, hmonth, hmonthv⟩ := ok_of_spec (U128.add_spec (x := m) (y := debit) (by omega))
  have a1 := above_eq limits.broken_limits.closure.Insts.CoreOpsFunctionFnTupleShared2CapKindBool ()
    .payment r.rules.payment_cap debit hs (fun k => by cases k <;> rfl) (by rw [← hs.paymentCap]; rfl)
  have a2 := above_eq limits.broken_limits.closure_1.Insts.CoreOpsFunctionFnTupleShared2CapKindBool ()
    .day r.rules.day_cap day hs (fun k => by cases k <;> rfl) (by rw [← hs.dayCap]; rfl)
  have a3 := above_eq limits.broken_limits.closure_2.Insts.CoreOpsFunctionFnTupleShared2CapKindBool ()
    .month r.rules.month_cap month hs (fun k => by cases k <;> rfl) (by rw [← hs.monthCap]; rfl)
  refine ⟨_, by
    unfold limits.broken_limits
    simp only [hdt, hday, hlen, hmt, hmonth, a1, a2, a3, bind_ok]
    rfl, ?_⟩
  have h30 : len.val = 30 * Aegis.Checker.day := by
    rw [hlenv, day_eq]
    rfl
  have hd1 : day.val = Aegis.Checker.windowTotal ctx p Aegis.Checker.day + debit.val := by
    rw [hdayv, hdv, day_eq]
  have hd30 : month.val = Aegis.Checker.windowTotal ctx p (30 * Aegis.Checker.day) + debit.val := by
    rw [hmonthv, hmv, h30]
  unfold findings Aegis.Checker.debitCapFindings Aegis.Checker.need
  simp only [ho, Bool.false_eq_true, ↓reduceIte, ← hd1, ← hd30, hs.paymentCap, hs.dayCap, hs.monthCap]
  congr 1
  · congr 1
    · split <;> rfl
    · split <;> rfl
  · split <;> rfl

end AegisAeneas
