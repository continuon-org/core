import RulesAeneas.Codec

/-!
The readers of `codec.rs` against the decoders of `CodecSpec.lean`.

Every reader has one theorem that says `Agrees`. The lemmas of the first section turn a locked
decoder into a chain of `Option.bind`, one link for each field, and `question` proves one link: the
Rust reads a field and returns early on an error.
-/

open Aeneas Aeneas.Std Result
open core_types

namespace RulesAeneas

/-! ## Decoders as chains -/

section
variable {α β : Type} (c : WireCodec.Codec α) (d : WireCodec.Codec β) (bs : WireCodec.Bytes)

/-- The fixed bytes `l`, then the rest. -/
def lit (l bs : WireCodec.Bytes) : Option (Unit × WireCodec.Bytes) :=
  if bs.take l.length = l then some ((), bs.drop l.length) else none

theorem seq_decode : (WireCodec.seqCodec c d).decode bs =
    (c.decode bs).bind fun p => (d.decode p.2).bind fun q => some ((p.1, q.1), q.2) := by
  simp only [WireCodec.seqCodec]
  cases c.decode bs with
  | none => rfl
  | some p => cases h : d.decode p.2 <;> simp [h]

theorem iso_decode (f : α → β) (g : β → α) : (WireCodec.isoCodec f g c).decode bs =
    (c.decode bs).bind fun p => some (f p.1, p.2) := by
  simp only [WireCodec.isoCodec]
  cases c.decode bs <;> rfl

theorem refine_decode (p : α → Bool) : (WireCodec.refineCodec p c).decode bs =
    (c.decode bs).bind fun q => if h : p q.1 = true then some (⟨q.1, h⟩, q.2) else none := by
  simp only [WireCodec.refineCodec]
  cases c.decode bs <;> rfl

theorem prefixed_decode (l : WireCodec.Bytes) : (WireCodec.prefixed l c).decode bs =
    (lit l bs).bind fun p => c.decode p.2 := by
  simp only [WireCodec.prefixed, lit]
  split <;> rfl

theorem suffixed_decode (l : WireCodec.Bytes) : (WireCodec.suffixed c l).decode bs =
    (c.decode bs).bind fun p => (lit l p.2).bind fun q => some (p.1, q.2) := by
  simp only [WireCodec.suffixed, lit]
  cases c.decode bs with
  | none => rfl
  | some p => simp only [Option.bind_some]; split <;> rfl

theorem sum_decode (s t : UInt8) : (WireCodec.sumCodec s t c d).decode bs =
    (WireCodec.byteCodec.decode bs).bind fun p =>
      if p.1 = s then (c.decode p.2).bind fun q => some (.inl q.1, q.2)
      else if p.1 = t then (d.decode p.2).bind fun q => some (.inr q.1, q.2)
      else none := by
  cases bs with
  | nil => rfl
  | cons x rest =>
    simp only [WireCodec.sumCodec, WireCodec.byteCodec, Option.bind_some]
    split
    · cases c.decode rest <;> rfl
    · split
      · cases d.decode rest <;> rfl
      · rfl

theorem vec_decode (lo hi : Nat) : (WireCodec.vecCodec lo hi c).decode bs =
    (WireCodec.compactSizeCodec.decode bs).bind fun n =>
      if lo ≤ n.1.1 ∧ n.1.1 ≤ hi then (WireCodec.decodeN c n.1.1 n.2).bind fun p =>
        if h : lo ≤ p.1.length ∧ p.1.length ≤ hi then some (⟨p.1, h⟩, p.2) else none
      else none := by
  simp only [WireCodec.vecCodec]
  cases WireCodec.compactSizeCodec.decode bs with
  | none => rfl
  | some n =>
    simp only [Option.bind_some]
    split
    · cases WireCodec.decodeN c n.1.1 n.2 <;> rfl
    · rfl

end

/-! ## One field -/

theorem agrees_cases {α ρ : Type} {R : α → ρ → Prop} {o : Option (α × WireCodec.Bytes)}
    {x : core.result.Result ρ codec.CodecError} {r : codec.Reader} (h : Agrees R o (x, r)) :
    (o = none ∧ ∃ e, x = .Err e) ∨ ∃ a v, o = some (a, bytes r.rest.val) ∧ x = .Ok v ∧ R a v := by
  cases o with
  | none => obtain ⟨e, r', h⟩ := agrees_none h; cases h; exact .inl ⟨rfl, e, rfl⟩
  | some p =>
    obtain ⟨a, rest⟩ := p
    obtain ⟨v, r', e, hv, rfl⟩ := agrees_some h
    cases e; exact .inr ⟨a, v, rfl, rfl, hv⟩

/-- `field h as a v r e`: the Rust reads a field and returns early on an error. The theorem `h` about
that reader proves the early return. Otherwise the field is `a` in the specification and `v` in
Rust, `e` says that they are the same, and `r` is the reader after it. -/
macro "field " h:term " as " a:ident v:ident r:ident e:ident : tactic => `(tactic| (
  step with $h as ⟨x, $r:ident, hx⟩
  rcases agrees_cases hx with ⟨ho, e, he⟩ | ⟨$a:ident, $v:ident, ho, he, $e:ident⟩
  · rw [ho, he]
    simp [core.result.Result.Insts.CoreOpsTry.branch, Agrees,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rw [ho, he]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Option.bind_some]
  clear hx ho he))

/-- The end of a reader that returns a value. -/
theorem read_ok {β σ : Type} {S : β → σ → Prop} {b : β} {v : σ} {r : codec.Reader} (h : S b v) :
    (ok (core.result.Result.Ok v, r) : Result (core.result.Result σ codec.CodecError × codec.Reader))
      ⦃ out r' => Agrees S (some (b, bytes r.rest.val)) (out, r') ⦄ :=
  (WP.spec_ok _).mpr ⟨_, _, rfl, h, rfl⟩

theorem read_err {β σ : Type} {S : β → σ → Prop} {e : codec.CodecError} {r : codec.Reader} :
    (ok (core.result.Result.Err e, r) : Result (core.result.Result σ codec.CodecError × codec.Reader))
      ⦃ out r' => Agrees S none (out, r') ⦄ :=
  (WP.spec_ok _).mpr ⟨_, _, rfl⟩

@[step]
theorem out_point_read_spec (r : codec.Reader) :
    codec.OutPoint.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees SameOutPoint (WireCodec.outPointCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.OutPoint.Insts.Core_typesCodecWire.read
  simp only [WireCodec.outPointCodec, iso_decode, seq_decode, Option.bind_assoc, Option.bind_some]
  field hash_read_spec as a v r1 h1
  field u32_read_spec as b w r2 h2
  exact read_ok ⟨h1, h2⟩

@[step]
theorem tx_in_read_spec (r : codec.Reader) :
    codec.TxIn.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees SameTxIn (WireCodec.txInCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.TxIn.Insts.Core_typesCodecWire.read
  simp only [WireCodec.txInCodec, iso_decode, seq_decode, Option.bind_assoc, Option.bind_some]
  field out_point_read_spec as a v r1 h1
  field u32_read_spec as b w r2 h2
  exact read_ok ⟨h1, h2⟩

/-! ## Bytes and small integers -/

theorem array_read_spec (N : Std.Usize) (k : Nat) (hk : N.val = k) (r : codec.Reader) :
    codec.Reader.array N r ⦃ out r' =>
      Agrees (fun (a : WireCodec.FixedBytes k) (v : Std.Array Std.U8 N) => bytes v.val = a.1)
        ((WireCodec.fixedCodec k).decode (bytes r.rest.val)) (out, r') ⦄ := by
  subst hk
  step as ⟨o, r1, ho⟩
  by_cases h : N.val ≤ r.rest.val.length
  · rw [ite_eq_left h] at ho
    obtain ⟨a, rfl, ha, hr⟩ := ho
    rw [fixed_some h]
    exact ⟨_, _, rfl, congrArg bytes ha, congrArg bytes hr⟩
  · rw [ite_eq_right h] at ho
    obtain ⟨e, rfl⟩ := ho
    rw [fixed_none h]
    exact ⟨_, _, rfl⟩

theorem byte_read_spec (r : codec.Reader) :
    codec.Reader.byte r ⦃ out r' =>
      Agrees (fun (a : UInt8) (v : Std.U8) => byte v = a)
        (WireCodec.byteCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.Reader.byte
  step as ⟨o, r1, ho⟩
  cases hl : r.rest.val with
  | nil =>
    rw [hl] at ho
    obtain ⟨e, rfl⟩ := ho
    simp [core.result.Result.map, WireCodec.byteCodec, bytes, Agrees]
  | cons b t =>
    rw [hl] at ho
    simp only [List.length_cons] at ho
    rw [ite_eq_left (by omega)] at ho
    obtain ⟨a, rfl, ha, hr⟩ := ho
    simp only [core.result.Result.map,
      codec.Reader.byte.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU81U8.call_once]
    obtain ⟨x, e, hx⟩ := returns (Array.index_usize_spec a 0#usize (by simp))
    rw [e, bind_tc_ok, bind_ok]
    refine (WP.spec_ok _).mpr ⟨_, _, rfl, ?_, ?_⟩
    · rw [hx]; simp [ha]
    · rw [hr]; rfl

theorem literal_read_spec (r : codec.Reader) (want : Slice Std.U8) (l : WireCodec.Bytes)
    (hl : bytes want.val = l) :
    codec.Reader.literal r want ⦃ out r' =>
      Agrees (fun _ _ => True) (lit l (bytes r.rest.val)) (out, r') ⦄ := by
  subst hl
  step with literal_spec as ⟨o, r1, ho⟩
  rw [lit, bytes_length]
  split at ho
  · next h => obtain ⟨rfl, hr⟩ := ho; rw [ite_eq_left h]; exact ⟨_, _, rfl, trivial, hr⟩
  · next h => obtain ⟨e, rfl⟩ := ho; rw [ite_eq_right h]; exact ⟨_, _, rfl⟩

theorem max_supply : codec.MAX_SUPPLY_ATOMS.val = WireCodec.MAX_SUPPLY_ATOMS := by
  unfold codec.MAX_SUPPLY_ATOMS; rfl

@[step]
theorem amount_read_spec (r : codec.Reader) :
    codec.Amount.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees (fun (a : WireCodec.Amount) (v : Std.U64) => v.val = a.1.1)
        (WireCodec.amountCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.Amount.Insts.Core_typesCodecWire.read codec.Amount.new
  simp only [WireCodec.amountCodec, refine_decode]
  field u64_read_spec as a v r1 h1
  have hm := max_supply
  have hn : codec.MIN_SPENDABLE_ATOMS.val = WireCodec.MIN_SPENDABLE_ATOMS := by
    unfold codec.MIN_SPENDABLE_ATOMS; rfl
  by_cases h : WireCodec.MIN_SPENDABLE_ATOMS ≤ a.1 ∧ a.1 ≤ WireCodec.MAX_SUPPLY_ATOMS
  · rw [dite_eq_left (by simpa using h), ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    rw [bind_ok]; exact (WP.spec_ok _).mpr ⟨_, _, rfl, h1, rfl⟩
  · rw [dite_eq_right (by simpa using h)]
    by_cases h0 : v < codec.MIN_SPENDABLE_ATOMS
    · rw [ite_eq_left h0, bind_ok]; exact read_err
    · rw [ite_eq_right h0, ite_eq_left (by scalar_tac), bind_ok]; exact read_err

@[step]
theorem burn_amount_read_spec (r : codec.Reader) :
    codec.BurnAmount.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees (fun (a : WireCodec.BurnAmount) (v : Std.U64) => v.val = a.1.1)
        (WireCodec.burnAmountCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.BurnAmount.Insts.Core_typesCodecWire.read codec.BurnAmount.new
  simp only [WireCodec.burnAmountCodec, refine_decode]
  field u64_read_spec as a v r1 h1
  have hm := max_supply
  by_cases h : a.1 ≤ WireCodec.MAX_SUPPLY_ATOMS
  · rw [dite_eq_left (by simpa using h), ite_eq_left (by scalar_tac)]
    rw [bind_ok]; exact (WP.spec_ok _).mpr ⟨_, _, rfl, h1, rfl⟩
  · rw [dite_eq_right (by simpa using h), ite_eq_right (by scalar_tac), bind_ok]
    exact read_err

@[step]
theorem spendable_read_spec (r : codec.Reader) :
    codec.Spendable.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees SameSpendable (WireCodec.spendableCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.Spendable.Insts.Core_typesCodecWire.read
  simp only [WireCodec.spendableCodec, iso_decode, seq_decode, Option.bind_assoc, Option.bind_some]
  field amount_read_spec as a v r1 h1
  field hash_read_spec as b w r2 h2
  exact read_ok ⟨h1, h2⟩

/-! ## Lists -/

theorem u16_from_le (a : Std.Array Std.U8 2#usize) :
    (core.num.U16.from_le_bytes a).val = WireCodec.leValue (bytes a.val) := by
  rw [← leVal_eq, ← fromLEBytes_toNat]; rfl

theorem leValue_lt : ∀ l : WireCodec.Bytes, WireCodec.leValue l < 256 ^ l.length
  | [] => by decide
  | b :: l => by
    have h := leValue_lt l
    have hb := b.toNat_lt
    simp only [WireCodec.leValue, List.length_cons, Nat.pow_succ]
    omega

theorem uint_read_spec (N : Std.Usize) (k : Nat) (hk : N.val = k) (r : codec.Reader) :
    codec.Reader.array N r ⦃ out r' =>
      Agrees (fun (a : WireCodec.UInt k) (v : Std.Array Std.U8 N) =>
          WireCodec.leValue (bytes v.val) = a.1)
        ((WireCodec.uintCodec k).decode (bytes r.rest.val)) (out, r') ⦄ := by
  subst hk
  step as ⟨o, r1, ho⟩
  by_cases h : N.val ≤ r.rest.val.length
  · rw [ite_eq_left h] at ho
    obtain ⟨a, rfl, ha, hr⟩ := ho
    have hlt := leValue_lt (bytes (r.rest.val.take N.val))
    rw [bytes_length, List.length_take, Nat.min_eq_left h] at hlt
    rw [uint_some h hlt]
    exact ⟨_, _, rfl, congrArg (fun l => WireCodec.leValue (bytes l)) ha, congrArg bytes hr⟩
  · rw [ite_eq_right h] at ho
    obtain ⟨e, rfl⟩ := ho
    rw [uint_none h]
    exact ⟨_, _, rfl⟩

theorem tail_decode (k least : Nat) (bs : WireCodec.Bytes) :
    WireCodec.compactSizeTail k least bs = ((WireCodec.uintCodec k).decode bs).bind fun p =>
      if h : least ≤ p.1.1 ∧ p.1.1 < 256 ^ 8 then some (⟨p.1.1, h.2⟩, p.2) else none := by
  simp only [WireCodec.compactSizeTail]
  cases (WireCodec.uintCodec k).decode bs <;> rfl

/-- The end of the three long forms: a length that has a shorter form is refused. -/
theorem size_end (least : Std.U64) (x : Std.U64) (r : codec.Reader) {k n : Nat}
    {a : WireCodec.UInt k} (hx : x.val = a.1) (hn : least.val = n) :
    (if x < least then ok (.Err .NonMinimalCompactSize, r) else ok (.Ok x, r) :
      Result (core.result.Result Std.U64 codec.CodecError × codec.Reader)) ⦃ out r' =>
      Agrees (fun (a : WireCodec.U64) (v : Std.U64) => v.val = a.1)
        (if h : n ≤ a.1 ∧ a.1 < 256 ^ 8 then some (⟨a.1, h.2⟩, bytes r.rest.val) else none)
        (out, r') ⦄ := by
  have hlt : x.val < 256 ^ 8 := x.hBounds
  by_cases h : x < least
  · rw [ite_eq_left h, dite_eq_right (by scalar_tac)]; exact read_err
  · rw [ite_eq_right h, dite_eq_left (by constructor <;> [scalar_tac; exact hx ▸ hlt])]
    exact read_ok hx

@[step]
theorem compact_size_read_spec (r : codec.Reader) :
    codec.CompactSize.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees (fun (a : WireCodec.U64) (v : Std.U64) => v.val = a.1)
        (WireCodec.compactSizeCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.CompactSize.Insts.Core_typesCodecWire.read
  rw [show WireCodec.compactSizeCodec.decode (bytes r.rest.val) =
    (WireCodec.byteCodec.decode (bytes r.rest.val)).bind fun p =>
      if p.1 = 0xfd then WireCodec.compactSizeTail 2 0xfd p.2
      else if p.1 = 0xfe then WireCodec.compactSizeTail 4 (2 ^ 16) p.2
      else if p.1 = 0xff then WireCodec.compactSizeTail 8 (2 ^ 32) p.2
      else some (⟨p.1.toNat, Nat.lt_of_lt_of_le p.1.toNat_lt (by decide)⟩, p.2) by
    cases bytes r.rest.val <;> rfl]
  field byte_read_spec as a v r1 h1
  subst h1
  split
  · rw [ite_eq_left (by decide), tail_decode]
    field uint_read_spec 2#usize 2 rfl as a w r2 h2
    simp only [lift, bind_ok]
    exact size_end _ _ _ (by rw [core.convert.num.FromU64U16.from_val_eq, u16_from_le, h2]) (by decide)
  · rw [ite_eq_right (by decide), ite_eq_left (by decide), tail_decode]
    field uint_read_spec 4#usize 4 rfl as a w r2 h2
    simp only [lift, bind_ok]
    exact size_end _ _ _ (by rw [core.convert.num.FromU64U32.from_val_eq, u32_from_le, h2]) (by decide)
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), tail_decode]
    field uint_read_spec 8#usize 8 rfl as a w r2 h2
    simp only [lift, bind_ok]
    exact size_end _ _ _ (by rw [u64_from_le, h2]) (by decide)
  · next _ h1 h2 h3 =>
    have ne (n : Std.U8) (b : UInt8) (hb : byte n = b) (h : v ≠ n) : byte v ≠ b :=
      fun e => h (byte_inj (e.trans hb.symm))
    rw [ite_eq_right (ne 253#u8 0xfd rfl h1), ite_eq_right (ne 254#u8 0xfe rfl h2),
      ite_eq_right (ne 255#u8 0xff rfl h3)]
    simp only [lift, bind_ok]
    rw [ite_eq_right (by scalar_tac)]
    exact read_ok ((core.convert.num.FromU64U8.from_val_eq v).trans (byte_toNat v).symm)

/-- The reader `read` of `T` follows the decoder `c`. -/
def ReadsAs {T α : Type} (read : codec.Reader →
    Result (core.result.Result T codec.CodecError × codec.Reader)) (c : WireCodec.Codec α)
    (R : α → T → Prop) : Prop :=
  ∀ r, read r ⦃ out r' => Agrees R (c.decode (bytes r.rest.val)) (out, r') ⦄

theorem decodeN_succ {α : Type} (c : WireCodec.Codec α) (k : Nat) (bs : WireCodec.Bytes) :
    WireCodec.decodeN c (k + 1) bs = (c.decode bs).bind fun p =>
      (WireCodec.decodeN c k p.2).bind fun q => some (p.1 :: q.1, q.2) := by
  rw [WireCodec.decodeN]
  cases c.decode bs with
  | none => rfl
  | some p => simp only [Option.bind_some]; cases WireCodec.decodeN c k p.2 <;> rfl

/-- One turn of the loop with elements left. -/
theorem read_body_spec {T α : Type} {inst : codec.Wire T} {c : WireCodec.Codec α}
    {R : α → T → Prop} (hR : ReadsAs inst.read c R) (LO HI : Std.Usize) (i n : Std.U64)
    (r : codec.Reader) (items : alloc.vec.Vec T) (hi : i.val < n.val)
    (hlen : items.val.length < Std.Usize.max) :
    codec.BoundedVec.Insts.Core_typesCodecWire.read_loop.body LO HI inst ⟨i, n⟩ r items ⦃ res =>
      match res with
      | .done (out, _) => c.decode (bytes r.rest.val) = none ∧ ∃ e, out = .Err e
      | .cont (it, r', items') => ∃ a v, it.start.val = i.val + 1 ∧ it.end = n ∧ R a v ∧
          c.decode (bytes r.rest.val) = some (a, bytes r'.rest.val) ∧
          items'.val = items.val ++ [v] ⦄ := by
  unfold codec.BoundedVec.Insts.Core_typesCodecWire.read_loop.body
  step as ⟨o, it, hp, hn⟩
  rw [ite_eq_left hi] at hp
  obtain ⟨rfl, hs⟩ := hp
  simp only
  step with hR r as ⟨x, r2, hx⟩
  rcases agrees_cases hx with ⟨ho, e, he⟩ | ⟨a, v, ho, he, hv⟩
  · rw [ho, he]; exact (WP.spec_ok _).mpr ⟨rfl, _, rfl⟩
  · rw [ho, he]
    simp only
    step with alloc.vec.Vec.push_spec as ⟨items1, h1⟩
    exact ⟨a, v, hs, hn, hv, rfl, h1⟩

theorem read_loop_spec {T α : Type} {inst : codec.Wire T} {c : WireCodec.Codec α}
    {R : α → T → Prop} (hR : ReadsAs inst.read c R) (LO HI : Std.Usize) (n : Std.U64) :
    ∀ (k : Nat) (i : Std.U64) (r : codec.Reader) (items : alloc.vec.Vec T),
      i.val + k = n.val → items.val.length + k ≤ Std.Usize.max →
      codec.BoundedVec.Insts.Core_typesCodecWire.read_loop LO HI inst ⟨i, n⟩ r items ⦃ out r' =>
        Agrees (fun (l : List α) (v : alloc.vec.Vec T) =>
            ∃ l' : List T, v.val = items.val ++ l' ∧ List.Forall₂ R l l')
          (WireCodec.decodeN c k (bytes r.rest.val)) (out, r') ⦄ := by
  intro k
  induction k with
  | zero =>
    intro i r items hi hlen
    unfold codec.BoundedVec.Insts.Core_typesCodecWire.read_loop
    rw [loop]
    have h : codec.BoundedVec.Insts.Core_typesCodecWire.read_loop.body LO HI inst ⟨i, n⟩ r items
        ⦃ res => res = .done (.Ok items, r) ⦄ := by
      unfold codec.BoundedVec.Insts.Core_typesCodecWire.read_loop.body
      step as ⟨o, it, hp, hn⟩
      rw [ite_eq_right (by omega)] at hp
      obtain ⟨rfl, -⟩ := hp
      exact (WP.spec_ok _).mpr rfl
    refine WP.spec_bind h ?_
    rintro _ rfl
    exact read_ok ⟨[], by simp, .nil⟩
  | succ k ih =>
    intro i r items hi hlen
    unfold codec.BoundedVec.Insts.Core_typesCodecWire.read_loop
    rw [loop, decodeN_succ]
    refine WP.spec_bind (read_body_spec hR LO HI i n r items (by omega) (by omega)) ?_
    rintro (⟨⟨start, stop⟩, r2, items1⟩ | ⟨out, r2⟩) hb
    · obtain ⟨a, v, hs, rfl, hv, ho, h1⟩ := hb
      rw [ho]
      refine WP.spec_mono (ih start r2 items1 (by simp only at hs; omega)
        (by rw [h1]; simp; omega)) ?_
      rintro ⟨out, r'⟩ hx
      rcases agrees_cases hx with ⟨ho, e, he⟩ | ⟨l, v', ho, he, l', hv', hl⟩
      · rw [Option.bind_some, ho]; exact ⟨e, r', by rw [he]⟩
      · rw [Option.bind_some, ho]
        exact ⟨v', r', by rw [he], ⟨v :: l', by rw [hv', h1]; simp, .cons hv hl⟩, rfl⟩
    · obtain ⟨ho, e, rfl⟩ := hb
      rw [ho]; exact read_err

theorem cast_usize (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have h : x.val < 2 ^ System.Platform.numBits := x.hBounds
  refine Nat.mod_eq_of_lt (show x.val < 2 ^ 64 from ?_)
  rcases System.Platform.numBits_eq with e | e <;> rw [e] at h <;> omega

theorem decodeN_length {α : Type} {c : WireCodec.Codec α} : ∀ {k : Nat} {bs rest : WireCodec.Bytes}
    {l : List α}, WireCodec.decodeN c k bs = some (l, rest) → l.length = k
  | 0, _, _, _, h => by cases h; rfl
  | k + 1, bs, rest, l, h => by
    rw [decodeN_succ] at h
    cases h1 : c.decode bs with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1, Option.bind_some] at h
      cases h2 : WireCodec.decodeN c k p.2 with
      | none => rw [h2] at h; cases h
      | some q => rw [h2] at h; cases h; simp [decodeN_length (l := q.1) (rest := q.2) h2]

theorem vec_read_spec {T α : Type} {inst : codec.Wire T} {c : WireCodec.Codec α}
    {R : α → T → Prop} (hR : ReadsAs inst.read c R) (LO HI : Std.Usize) (lo hi : Nat)
    (hlo : LO.val = lo) (hhi : HI.val = hi) (r : codec.Reader) :
    codec.BoundedVec.Insts.Core_typesCodecWire.read LO HI inst r ⦃ out r' =>
      Agrees (fun (l : WireCodec.Vec α lo hi) (v : alloc.vec.Vec T) => List.Forall₂ R l.1 v.val)
        ((WireCodec.vecCodec lo hi c).decode (bytes r.rest.val)) (out, r') ⦄ := by
  subst hlo hhi
  unfold codec.BoundedVec.Insts.Core_typesCodecWire.read
  rw [vec_decode]
  step with compact_size_read_spec as ⟨x, r2, hx⟩
  rcases agrees_cases hx with ⟨ho, e, he⟩ | ⟨a, n, ho, he, hn⟩
  · rw [ho, he]; exact read_err
  rw [ho, he]
  simp only [Option.bind_some, lift, bind_ok]
  have h1 := cast_usize LO
  have h2 := cast_usize HI
  by_cases hl : n.val < LO.val
  · rw [ite_eq_left (by scalar_tac), ite_eq_right (by omega)]; exact read_err
  rw [ite_eq_right (by scalar_tac)]
  by_cases hh : HI.val < n.val
  · rw [ite_eq_left (by scalar_tac), ite_eq_right (by omega)]; exact read_err
  rw [ite_eq_right (by scalar_tac), ite_eq_left (by omega)]
  refine WP.spec_mono (read_loop_spec hR LO HI n a.1 0#u64 r2 (alloc.vec.Vec.new T)
    (by simp [hn]) (by simp; scalar_tac)) ?_
  rintro ⟨out, r'⟩ hx
  rcases agrees_cases hx with ⟨ho, e, he⟩ | ⟨l, v', ho, he, l', hv', hl'⟩
  · rw [ho]; exact ⟨e, r', by rw [he]⟩
  · have hlen := decodeN_length ho
    rw [ho, Option.bind_some, dite_eq_left (by simp only [hlen]; omega)]
    refine ⟨v', r', by rw [he], ?_, rfl⟩
    show List.Forall₂ R l v'.val
    rw [hv']; simpa using hl'

theorem u8_read_spec : ReadsAs U8.Insts.Core_typesCodecWire.read WireCodec.byteCodec
    (fun a v => byte v = a) := by
  intro r
  unfold U8.Insts.Core_typesCodecWire.read
  exact byte_read_spec r

/-- A list of bytes, compared as bytes. -/
theorem bytes_read_spec (HI : Std.Usize) (hi : Nat) (hhi : HI.val = hi) (r : codec.Reader) :
    codec.BoundedVec.Insts.Core_typesCodecWire.read 0#usize HI U8.Insts.Core_typesCodecWire r
      ⦃ out r' => Agrees (fun (l : WireCodec.Vec UInt8 0 hi) (v : alloc.vec.Vec Std.U8) =>
          bytes v.val = l.1)
        ((WireCodec.vecCodec 0 hi WireCodec.byteCodec).decode (bytes r.rest.val)) (out, r') ⦄ := by
  refine WP.spec_mono (vec_read_spec u8_read_spec 0#usize HI 0 hi
    rfl hhi r) ?_
  rintro ⟨out, r'⟩ hx
  rcases agrees_cases hx with ⟨ho, e, he⟩ | ⟨l, v, ho, he, hv⟩
  · rw [ho]; exact ⟨e, r', by rw [he]⟩
  · rw [ho]
    refine ⟨v, r', by rw [he], ?_, rfl⟩
    clear ho hx
    obtain ⟨l, hl⟩ := l
    simp only at hv ⊢
    clear he hl
    generalize v.val = v at hv
    induction hv with
    | nil => rfl
    | cons h _ ih => simp [bytes, h] at ih ⊢; exact ih

@[step]
theorem burn_read_spec (r : codec.Reader) :
    codec.Burn.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees SameBurn (WireCodec.burnCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.Burn.Insts.Core_typesCodecWire.read
  simp only [WireCodec.burnCodec, iso_decode, seq_decode, Option.bind_assoc, Option.bind_some]
  field burn_amount_read_spec as a v r1 h1
  field bytes_read_spec 80#usize WireCodec.MAX_BURN_PAYLOAD rfl as b w r2 h2
  exact read_ok ⟨h1, h2⟩

@[step]
theorem tx_out_read_spec (r : codec.Reader) :
    codec.TxOut.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees SameTxOut (WireCodec.txOutCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.TxOut.Insts.Core_typesCodecWire.read
  simp only [WireCodec.txOutCodec, iso_decode, sum_decode, Option.bind_assoc]
  field byte_read_spec as a t r1 h1
  subst h1
  split
  · rw [ite_eq_left (by decide)]
    step as ⟨x, r2, hx⟩
    rcases agrees_cases hx with ⟨ho, e, he⟩ | ⟨a, v, ho, he, hv⟩
    · rw [ho, he]; simp only [core.result.Result.map, bind_ok, Option.bind_none]; exact read_err
    · rw [ho, he]; simp only [core.result.Result.map,
        P.Insts.CoreOpsFunctionFnOnceTupleSpendableTxOut.call_once,
        codec.TxOut.Spendable.constructor, bind_tc_ok, bind_ok, Option.bind_some]; exact read_ok (S := SameTxOut) hv
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    step as ⟨x, r2, hx⟩
    rcases agrees_cases hx with ⟨ho, e, he⟩ | ⟨a, v, ho, he, hv⟩
    · rw [ho, he]; simp only [core.result.Result.map, bind_ok, Option.bind_none]; exact read_err
    · rw [ho, he]; simp only [core.result.Result.map,
        P.Insts.CoreOpsFunctionFnOnceTupleBurnTxOut.call_once,
        codec.TxOut.BurnData.constructor, bind_tc_ok, bind_ok, Option.bind_some]; exact read_ok (S := SameTxOut) hv
  · next _ h1 h2 =>
    have ne (n : Std.U8) (b : UInt8) (hb : byte n = b) (h : t ≠ n) : byte t ≠ b :=
      fun e => h (byte_inj (e.trans hb.symm))
    rw [ite_eq_right (ne 0#u8 0 rfl h1), ite_eq_right (ne 1#u8 1 rfl h2)]
    exact read_err

@[step]
theorem scheme_read_spec (r : codec.Reader) :
    codec.SchemeId.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees SameScheme (WireCodec.schemeCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.SchemeId.Insts.Core_typesCodecWire.read
  rw [show WireCodec.schemeCodec.decode (bytes r.rest.val) =
    (WireCodec.byteCodec.decode (bytes r.rest.val)).bind fun p =>
      if p.1 = 0x01 then some (.sha2_128s, p.2)
      else if p.1 = 0x02 then some (.shake_128s, p.2) else none by
    cases bytes r.rest.val <;> rfl]
  field byte_read_spec as a t r1 h1
  subst h1
  split
  · rw [ite_eq_left (by decide)]; exact read_ok (S := SameScheme) trivial
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    exact read_ok (S := SameScheme) trivial
  · next _ h1 h2 =>
    have ne (n : Std.U8) (b : UInt8) (hb : byte n = b) (h : t ≠ n) : byte t ≠ b :=
      fun e => h (byte_inj (e.trans hb.symm))
    rw [ite_eq_right (ne 1#u8 1 rfl h1), ite_eq_right (ne 2#u8 2 rfl h2)]
    exact read_err

@[step]
theorem witness_read_spec (r : codec.Reader) :
    codec.InputWitness.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees SameWitness (WireCodec.inputWitnessCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.InputWitness.Insts.Core_typesCodecWire.read ArrayU8N.Insts.Core_typesCodecWire.read
  simp only [WireCodec.inputWitnessCodec, iso_decode, seq_decode, prefixed_decode,
    Option.bind_assoc, Option.bind_some, lift, bind_ok]
  field literal_read_spec r (Array.make 1#usize [0#u8]).to_slice [0x00] rfl as u v r1 h1
  field scheme_read_spec as a v r2 h2
  field array_read_spec 32#usize 32 rfl as b w r3 h3
  field array_read_spec 7856#usize WireCodec.SIGNATURE_BYTES rfl as c x r4 h4
  exact read_ok ⟨h2, h3, h4⟩

/-! ## Transactions -/

/-- What the loop of `Coinbase::new` checks. -/
def OutputsOk (h : Std.U64) (l : List codec.TxOut) : Prop :=
  (∀ o ∈ l, ∃ s, o = .Spendable s) ∧ (h.val ≠ 0 ∨ l = [])

theorem outputs_ok_iff {h : Std.U64} {n : WireCodec.U64} (hn : h.val = n.1)
    {l : List codec.TxOut} {os : List WireCodec.TxOut} (hl : List.Forall₂ SameTxOut os l) :
    WireCodec.coinbaseOutputsOk n os = true ↔ OutputsOk h l := by
  rw [WireCodec.coinbaseOutputsOk, OutputsOk, hn, Bool.and_eq_true]
  refine and_congr ?_ ?_
  · clear hn
    induction hl with
    | nil => simp
    | @cons o v _ _ ho _ ih =>
      simp only [List.all_cons, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]
      refine and_congr_left fun _ => ?_
      cases o <;> cases v <;> simp_all [SameTxOut, WireCodec.TxOut.isSpendable]
  · cases hl <;> simp

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem slice_next_spec {T : Type} (s : Slice T) (i : Nat) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ ⦃ o it =>
      o = s.val[i]? ∧ (i < s.val.length → it = ⟨s, i + 1⟩) ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : i < s.val.length
  · rw [dite_eq_left (by simpa using h), List.getElem?_eq_getElem h]
    exact (WP.spec_ok _).mpr ⟨rfl, fun _ => rfl⟩
  · rw [dite_eq_right (by simpa using h), List.getElem?_eq_none (by omega)]
    exact (WP.spec_ok _).mpr ⟨rfl, fun h' => absurd h' h⟩

theorem coinbase_new_spec (h : Std.U64) (tag : alloc.vec.Vec Std.U8)
    (outs : alloc.vec.Vec codec.TxOut) :
    codec.Coinbase.new h tag outs ⦃ x =>
      (OutputsOk h outs.val ∧ x = .Ok ⟨h, tag, outs⟩) ∨ (¬OutputsOk h outs.val ∧ ∃ e, x = .Err e) ⦄ := by
  unfold codec.Coinbase.new codec.BoundedVec.as_slice codec.Coinbase.new_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  apply loop.spec_decr_nat
    (measure := fun (s : core.slice.iter.Iter codec.TxOut) => outs.val.length - s.i)
    (inv := fun s => s.slice.val = outs.val ∧ s.i ≤ outs.val.length ∧
      (OutputsOk h (outs.val.drop s.i) ↔ OutputsOk h outs.val))
  · rintro ⟨sl, i⟩ ⟨hsl, hi, hinv⟩
    simp only at *
    unfold codec.Coinbase.new_loop.body
    step with slice_next_spec as ⟨o, it, hx, hit⟩
    rw [hx]
    by_cases hlt : i < sl.val.length
    · rw [List.getElem?_eq_getElem hlt, hit hlt]
      simp only
      have hd : outs.val.drop i = sl.val[i] :: outs.val.drop (i + 1) := by
        rw [← hsl]; exact List.drop_eq_getElem_cons hlt
      rw [hd] at hinv
      by_cases h0 : h = 0#u64
      · rw [ite_eq_left h0]
        refine (WP.spec_ok _).mpr (.inr ⟨fun hok => ?_, _, rfl⟩)
        rcases (hinv.mpr hok).2 with hne | hnil
        · exact hne (by rw [h0]; rfl)
        · cases hnil
      · rw [ite_eq_right h0]
        cases ho : sl.val[i] with
        | BurnData b =>
          rw [ho] at hinv
          simp only [bind_ok, ↓reduceIte]
          refine (WP.spec_ok _).mpr (.inr ⟨fun hok => ?_, _, rfl⟩)
          obtain ⟨s, hs⟩ := (hinv.mpr hok).1 _ (List.mem_cons_self ..)
          cases hs
        | Spendable b =>
          rw [ho] at hinv
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          have h0' : h.val ≠ 0 := by scalar_tac
          have hlt' : i < outs.val.length := hsl ▸ hlt
          refine (WP.spec_ok _).mpr ⟨hsl, hlt', (hinv.symm.trans ?_).symm,
            Nat.sub_lt_sub_left hlt' (Nat.lt_succ_self _)⟩
          simp [OutputsOk, h0']
    · rw [List.getElem?_eq_none (by omega)]
      rw [hsl] at hlt
      rw [List.drop_of_length_le (by omega)] at hinv
      exact (WP.spec_ok _).mpr (.inl ⟨hinv.mp ⟨by simp, .inr rfl⟩, rfl⟩)
  · exact ⟨deref_val outs, Nat.zero_le _, by rw [List.drop_zero]⟩

theorem tx_out_reads : ReadsAs codec.TxOut.Insts.Core_typesCodecWire.read WireCodec.txOutCodec
    SameTxOut := tx_out_read_spec

theorem tx_in_reads : ReadsAs codec.TxIn.Insts.Core_typesCodecWire.read WireCodec.txInCodec
    SameTxIn := tx_in_read_spec

theorem witness_reads : ReadsAs codec.InputWitness.Insts.Core_typesCodecWire.read
    WireCodec.inputWitnessCodec SameWitness := witness_read_spec

@[step]
theorem base_tx_read_spec (r : codec.Reader) :
    codec.BaseTx.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees SameBaseTx (WireCodec.baseTxCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.BaseTx.Insts.Core_typesCodecWire.read
  simp only [WireCodec.baseTxCodec, iso_decode, sum_decode, Option.bind_assoc]
  field byte_read_spec as a t r1 h1
  subst h1
  split
  · rw [ite_eq_left (by decide)]
    simp only [WireCodec.coinbaseCodec, iso_decode, refine_decode, seq_decode, Option.bind_assoc,
      Option.bind_some]
    field u64_read_spec as a v r2 h2
    field bytes_read_spec 100#usize WireCodec.MAX_MINER_TAG rfl as b w r3 h3
    field vec_read_spec (inst := codec.TxOut.Insts.Core_typesCodecWire) tx_out_reads
      0#usize 1024#usize 0 WireCodec.MAX_TX_OUTPUTS rfl rfl
      as c x r4 h4
    step with coinbase_new_spec as ⟨y, hy⟩
    rcases hy with ⟨hok, rfl⟩ | ⟨hno, e, rfl⟩
    · rw [dite_eq_left ((outputs_ok_iff h2 h4).mpr hok)]
      simp only [core.result.Result.map, P.Insts.CoreOpsFunctionFnOnceTupleCoinbaseBaseTx.call_once,
        codec.BaseTx.Coinbase.constructor, bind_tc_ok, bind_ok, Option.bind_some]
      exact read_ok (S := SameBaseTx) ⟨h2, h3, h4⟩
    · rw [dite_eq_right (mt (outputs_ok_iff h2 h4).mp hno)]
      simp only [core.result.Result.map, bind_ok, Option.bind_none]
      exact read_err
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    simp only [WireCodec.spendCodec, iso_decode, prefixed_decode, seq_decode, Option.bind_assoc,
      Option.bind_some, lift, bind_ok]
    field literal_read_spec _ codec.VERSION_ONE.to_slice WireCodec.versionOne
      (by unfold codec.VERSION_ONE; rfl) as a v r2 h2
    field u64_read_spec as a v r3 h3
    field vec_read_spec (inst := codec.TxIn.Insts.Core_typesCodecWire) tx_in_reads
      1#usize 1024#usize 1 WireCodec.MAX_TX_INPUTS rfl rfl
      as b w r4 h4
    field vec_read_spec (inst := codec.TxOut.Insts.Core_typesCodecWire) tx_out_reads
      1#usize 1024#usize 1 WireCodec.MAX_TX_OUTPUTS rfl rfl
      as c x r5 h5
    exact read_ok (S := SameBaseTx) ⟨h3, h4, h5⟩
  · next _ h1 h2 =>
    have ne (n : Std.U8) (b : UInt8) (hb : byte n = b) (h : t ≠ n) : byte t ≠ b :=
      fun e => h (byte_inj (e.trans hb.symm))
    rw [ite_eq_right (ne 0#u8 0 rfl h1), ite_eq_right (ne 1#u8 1 rfl h2)]
    exact read_err

/-- The number of witnesses that `Transaction::new` wants. -/
def witnessesFor : codec.BaseTx → Nat
  | .Coinbase _ => 0
  | .Spend s => s.inputs.val.length

theorem transaction_new_spec (base : codec.BaseTx) (w : alloc.vec.Vec codec.InputWitness) :
    codec.Transaction.new base w ⦃ x =>
      x = if w.val.length = witnessesFor base then .Ok ⟨base, w⟩
        else .Err .WitnessCountMismatch ⦄ := by
  unfold codec.Transaction.new codec.BoundedVec.as_slice
  have key (want : Std.Usize) (n : Nat) (h : want.val = n) :
      (alloc.vec.Vec.deref w).len = want ↔ w.val.length = n := by
    rw [← h, ← deref_val, UScalar.eq_equiv]; rfl
  cases base with
  | Coinbase c =>
    simp only [bind_ok]
    change (if (alloc.vec.Vec.deref w).len = 0#usize then _ else _) ⦃ _ ⦄
    by_cases h : w.val.length = witnessesFor (.Coinbase c)
    · rw [ite_eq_left ((key 0#usize 0 rfl).mpr h), ite_eq_left h]; exact (WP.spec_ok _).mpr rfl
    · rw [ite_eq_right (mt (key 0#usize 0 rfl).mp h), ite_eq_right h]; exact (WP.spec_ok _).mpr rfl
  | Spend s =>
    simp only [bind_ok]
    change (if (alloc.vec.Vec.deref w).len = (alloc.vec.Vec.deref s.inputs).len then _ else _) ⦃ _ ⦄
    have hl : (alloc.vec.Vec.deref s.inputs).len.val = s.inputs.val.length := by
      rw [← deref_val]; rfl
    by_cases h : w.val.length = witnessesFor (.Spend s)
    · rw [ite_eq_left ((key _ _ hl).mpr h), ite_eq_left h]; exact (WP.spec_ok _).mpr rfl
    · rw [ite_eq_right (mt (key _ _ hl).mp h), ite_eq_right h]; exact (WP.spec_ok _).mpr rfl

@[step]
theorem transaction_read_spec (r : codec.Reader) :
    codec.Transaction.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees SameTransaction (WireCodec.transactionCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.Transaction.Insts.Core_typesCodecWire.read
  simp only [WireCodec.transactionCodec, WireCodec.txWitnessCodec, iso_decode, refine_decode,
    seq_decode, Option.bind_assoc, Option.bind_some]
  field base_tx_read_spec as a v r1 h1
  field vec_read_spec (inst := codec.InputWitness.Insts.Core_typesCodecWire) witness_reads
      0#usize 1024#usize 0 WireCodec.MAX_TX_INPUTS rfl rfl
    as b w r2 h2
  step with transaction_new_spec as ⟨y, hy⟩
  have hc : WireCodec.witnessCountOk a b = true ↔ w.val.length = witnessesFor v := by
    rw [← h2.length_eq]
    cases a <;> cases v <;> simp only [SameBaseTx] at h1 <;>
      simp only [WireCodec.witnessCountOk, witnessesFor, beq_iff_eq]
    rw [h1.inputs.length_eq]
  by_cases h : WireCodec.witnessCountOk a b = true
  · rw [ite_eq_left (hc.mp h)] at hy
    rw [dite_eq_left h, hy]
    exact ⟨_, _, rfl, ⟨h1, h2⟩, rfl⟩
  · rw [ite_eq_right (mt hc.mpr h)] at hy
    rw [dite_eq_right h, hy]
    exact ⟨_, _, rfl⟩

theorem transaction_reads : ReadsAs codec.Transaction.Insts.Core_typesCodecWire.read
    WireCodec.transactionCodec SameTransaction := transaction_read_spec

@[step]
theorem block_read_spec (r : codec.Reader) :
    codec.Block.Insts.Core_typesCodecWire.read r ⦃ out r' =>
      Agrees SameBlock (WireCodec.blockCodec.decode (bytes r.rest.val)) (out, r') ⦄ := by
  unfold codec.Block.Insts.Core_typesCodecWire.read
  simp only [WireCodec.blockCodec, iso_decode, seq_decode, Option.bind_assoc, Option.bind_some]
  field header_read_spec as a v r1 h1
  field vec_read_spec (inst := codec.Transaction.Insts.Core_typesCodecWire) transaction_reads
      1#usize 4096#usize 1 WireCodec.MAX_BLOCK_TXS rfl rfl
    as b w r2 h2
  exact read_ok ⟨h1, h2⟩

theorem finish_spec (r : codec.Reader) :
    codec.Reader.finish r ⦃ x => x = if r.rest.val = [] then .Ok () else .Err .TrailingBytes ⦄ := by
  unfold codec.Reader.finish core.slice.Slice.is_empty
  simp only [bind_ok, Slice.length, List.length_eq_zero_iff, decide_eq_true_eq]
  split <;> exact (WP.spec_ok _).mpr rfl

theorem block_decode_spec (s : Slice Std.U8) :
    codec.Wire.decode.default codec.Block.Insts.Core_typesCodecWire s ⦃ x =>
      match WireCodec.blockCodec.decodeAll (bytes s.val) with
      | some b => ∃ v, x = .Ok v ∧ SameBlock b v
      | none => ∃ e, x = .Err e ⦄ := by
  unfold codec.Wire.decode.default codec.Reader.new
  simp only [bind_ok]
  step with block_read_spec as ⟨x, r2, hx⟩
  rw [WireCodec.Codec.decodeAll]
  rcases agrees_cases hx with ⟨ho, e, he⟩ | ⟨b, v, ho, he, hv⟩
  · rw [ho, he]; exact (WP.spec_ok _).mpr ⟨e, rfl⟩
  rw [ho, he]
  simp only
  step with finish_spec as ⟨y, hy⟩
  cases hr : r2.rest.val with
  | nil => rw [hy, ite_eq_left hr]; exact (WP.spec_ok _).mpr ⟨v, rfl, hv⟩
  | cons c t =>
    rw [hy, ite_eq_right (by rw [hr]; simp)]; exact (WP.spec_ok _).mpr ⟨_, rfl⟩

end RulesAeneas
