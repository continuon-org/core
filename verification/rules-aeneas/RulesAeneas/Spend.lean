import RulesAeneas.Coins
import RulesAeneas.Header

/-! Signatures, one transaction and a whole block (`spend.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow
open core_types

namespace RulesAeneas

open ConsensusRules.Spend (UtxoEntry Utxo lookup createdFrom coinbaseWait removeSpent resolve ageOk toU32 toU64
  totalOut totalIn burnCount allFresh authorized inputMessage)

section
variable {H V : Type} {hash : HashFn H} {verify : VerifyFn V} {x : ConsensusRules.Spend.Env}
  {env : spend.Env H V}

/-! ## Signatures -/

theorem check_witness_spec (henv : SameEnv hash verify x env) {p : WireCodec.SighashPreimage}
    {q : codec.SighashPreimage} (hp : SamePreimage p q) {o : WireCodec.Spendable}
    {v : codec.Spendable} (ho : SameSpendable o v) {w : WireCodec.InputWitness}
    {z : codec.InputWitness} (hw : SameWitness w z) :
    let good := decide (WireCodec.singleSigLockingDigest x.hash w.scheme w.pubkey = o.lockingDigest) &&
      x.verify w.scheme w.pubkey (WireCodec.hashInput x.hash (.sighash p)) w.signature
    spend.check_witness hash verify env q v z ⦃ r => match r with
      | .Ok _ => good = true
      | .Err _ => good = false ⦄ := by
  intro good
  unfold spend.check_witness
  step with locking_digest_spec henv.hash hw.scheme hw.pubkey as ⟨d, hd⟩
  step with digest_ne_spec as ⟨b, hb⟩
  have hiff : d = v.locking_digest ↔
      WireCodec.singleSigLockingDigest x.hash w.scheme w.pubkey = o.lockingDigest := by
    constructor
    · rintro rfl
      exact Subtype.ext (hd.symm.trans ho.lockingDigest)
    · intro h
      refine (Array.eq_iff _ _).mpr (bytes_inj ?_)
      rw [hd, h, ho.lockingDigest]
  cases b with
  | true =>
    refine (WP.spec_ok _).mpr ?_
    have : ¬ d = v.locking_digest := by simpa using hb
    simp only [good, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (hiff.not.mp this)
  | false =>
    have : d = v.locking_digest := by simpa using hb
    have hk := hiff.mp this
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with message_spec henv.hash hp as ⟨m, hm⟩
    rw [henv.verify _ _ _ _ _ _ _ _ hw.scheme hw.pubkey hm hw.signature]
    simp only [bind_ok, good, hk, decide_true, Bool.true_and]
    cases x.verify w.scheme w.pubkey (WireCodec.hashInput x.hash (.sighash p)) w.signature <;>
      exact (WP.spec_ok _).mpr rfl

theorem toU64_of_val {n : Nat} {a : Std.U64} (h : a.val = n) : a.val = (toU64 n).1 := by
  have := a.hBounds
  simp only [UScalarTy.U64_numBits_eq] at this
  rw [ConsensusRules.Spend.toU64_val (by omega), h]

theorem check_witnesses_spec (henv : SameEnv hash verify x env) {s : WireCodec.Spend}
    {v : codec.Spend} (hs : SameSpend s v) {prev : List UtxoEntry} {p : Slice codec.Spendable}
    (hp : List.Forall₂ SameSpendable (prev.map (·.output)) p.val) {wits : List WireCodec.InputWitness}
    {w : Slice codec.InputWitness} (hw : List.Forall₂ SameWitness wits w.val)
    (hl : (prev.map (·.output)).length = s.inputs.1.length) {a f : Std.U64}
    (ha : a.val = totalIn prev) (hf : f.val = totalIn prev - totalOut s.outputs.1) :
    let good := wits.length = s.inputs.1.length ∧ ∀ (i : Nat) e w, prev[i]? = some e →
      wits[i]? = some w → authorized x s ⟨_, hl⟩ i e w = true
    spend.check_witnesses hash verify env v p w a f ⦃ r => match r with
      | .Ok _ => good
      | .Err _ => ¬ good ⦄ := by
  intro good
  have hpl := hp.length_eq
  have hwl := hw.length_eq
  have h1024 : s.inputs.1.length ≤ 1024 := s.inputs.2.2
  have hpl' : prev.length = p.val.length := by simpa using hpl
  unfold spend.check_witnesses
  simp only
  by_cases hc : wits.length = s.inputs.1.length
  swap
  · rw [ite_eq_left (by simp only [bne_iff_ne, ne_eq]; scalar_tac)]
    exact (WP.spec_ok _).mpr fun h => hc h.1
  rw [ite_eq_right (by simp only [bne_iff_ne, ne_eq]; scalar_tac)]
  step with spend_digests_spec henv.hash hs hp as ⟨r, hr⟩
  rw [dite_eq_left hl] at hr
  obtain ⟨d, rfl, hd⟩ := hr
  simp only
  unfold spend.check_witnesses_loop
  apply loop.spec_decr_nat
    (measure := fun (it : core.ops.range.Range Std.Usize) => p.val.length - it.start.val)
    (inv := fun it => it.end = p.len ∧ it.start.val ≤ p.val.length ∧ ∀ (i : Nat) e w,
      i < it.start.val → prev[i]? = some e → wits[i]? = some w →
        authorized x s ⟨_, hl⟩ i e w = true)
  · rintro ⟨i, e⟩ ⟨he, hle, hinv⟩
    simp only at *
    subst he
    unfold spend.check_witnesses_loop.body
    step as ⟨o, it', ho⟩
    by_cases hi : i.val < p.val.length
    · rw [ite_eq_left (by scalar_tac)] at ho
      obtain ⟨rfl, hs1⟩ := ho
      have hiw : i.val < w.val.length := by omega
      have h1 : SameSpendable prev[i.val].output p.val[i.val] := by
        simpa using hp.get (by omega) hi
      have h2 : SameWitness wits[i.val] w.val[i.val] := hw.get (by omega) hiw
      have hix : (UScalar.cast .U32 i : Std.U32).val = (toU32 i.val).1 := by
        rw [ConsensusRules.Spend.toU32_val (by omega)]; scalar_tac
      have hpre : SamePreimage (WireCodec.SignedSpend.preimage x.hash {
            genesisId := x.genesisId
            spend := s
            spent := ⟨_, hl⟩
            totalInputAtoms := toU64 (totalIn prev)
            feeAtoms := toU64 (totalIn prev - totalOut s.outputs.1)
            inputIndex := toU32 i.val
            scheme := wits[i.val].scheme })
          { genesis_id := env.genesis_id, min_spend_height := v.min_spend_height, digests := d,
            total_input_atoms := a, fee_atoms := f, input_index := UScalar.cast .U32 i,
            scheme := w.val[i.val].scheme } :=
        ⟨henv.genesisId, hs.minSpendHeight, hd, toU64_of_val ha, toU64_of_val hf, hix, h2.scheme⟩
      have hchk := check_witness_spec henv hpre h1 h2
      have heq : authorized x s ⟨_, hl⟩ i.val prev[i.val] wits[i.val] = (decide
          (WireCodec.singleSigLockingDigest x.hash wits[i.val].scheme wits[i.val].pubkey =
            prev[i.val].output.lockingDigest) &&
          x.verify wits[i.val].scheme wits[i.val].pubkey (WireCodec.hashInput x.hash (.sighash
            (WireCodec.SignedSpend.preimage x.hash {
              genesisId := x.genesisId
              spend := s
              spent := ⟨_, hl⟩
              totalInputAtoms := toU64 (totalIn prev)
              feeAtoms := toU64 (totalIn prev - totalOut s.outputs.1)
              inputIndex := toU32 i.val
              scheme := wits[i.val].scheme }))) wits[i.val].signature) := by
        rw [authorized, inputMessage, ConsensusRules.Spend.totalIn_eq]; rfl
      simp only [← heq] at hchk
      simp only [lift, bind_ok]
      step as ⟨iw, hiw'⟩
      step as ⟨sp, hsp'⟩
      subst hiw' hsp'
      step with hchk as ⟨r, hr⟩
      cases r with
      | Err e =>
        refine (WP.spec_ok _).mpr fun h => ?_
        simp only at hr
        rw [h.2 i.val _ _ (List.getElem?_eq_getElem (by omega))
          (List.getElem?_eq_getElem (by omega))] at hr
        cases hr
      | Ok _ =>
        refine (WP.spec_ok _).mpr ⟨by assumption, by omega, fun j e y hj he hy => ?_, by omega⟩
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_eq_getElem (by omega)] at he hy
          obtain rfl := Option.some.inj he
          obtain rfl := Option.some.inj hy
          exact hr
        · exact hinv j e y (by omega) he hy
    · rw [ite_eq_right (by scalar_tac)] at ho
      obtain ⟨rfl, -⟩ := ho
      refine (WP.spec_ok _).mpr ⟨hc, fun j e y he hy => hinv j e y ?_ he hy⟩
      have := (List.getElem?_eq_some_iff.mp he).1
      omega
  · exact ⟨rfl, Nat.zero_le _, fun i _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-! ## One transaction -/

theorem apply_none {h : Nat} {u : Utxo} {s : WireCodec.Spend} {wits : List WireCodec.InputWitness}
    (hn : ∀ prev, resolve u s.inputs.1 = some prev →
      ConsensusRules.Spend.spendOk x h s wits prev = true →
      allFresh (removeSpent u (s.inputs.1.map (·.prevout)))
        (createdFrom (WireCodec.txid x.hash (.spend s)) h (fun _ => 0) 0 0 s.outputs.1) = true → False) :
    ConsensusRules.Spend.applySpend x h u s wits = none := by
  unfold ConsensusRules.Spend.applySpend
  split
  · rfl
  · rename_i prev hp
    simp only
    split
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      exact (hn prev hp hc.1 hc.2).elim
    · rfl

theorem apply_some {h : Nat} {u : Utxo} {s : WireCodec.Spend} {wits : List WireCodec.InputWitness}
    {prev : List UtxoEntry} (hp : resolve u s.inputs.1 = some prev)
    (hk : ConsensusRules.Spend.spendOk x h s wits prev = true)
    (hf : allFresh (removeSpent u (s.inputs.1.map (·.prevout)))
        (createdFrom (WireCodec.txid x.hash (.spend s)) h (fun _ => 0) 0 0 s.outputs.1) = true) :
    ConsensusRules.Spend.applySpend x h u s wits =
      some (removeSpent u (s.inputs.1.map (·.prevout)) ++
        createdFrom (WireCodec.txid x.hash (.spend s)) h (fun _ => 0) 0 0 s.outputs.1,
        totalIn prev - totalOut s.outputs.1) := by
  unfold ConsensusRules.Spend.applySpend
  rw [hp]
  simp only
  exact ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨hk, hf⟩)

variable {C E : Type} {coins : spend.Coins C E} {view : C → View} {Fails : E → Prop}

theorem apply_spend_spec (henv : SameEnv hash verify x env) (hc : IsCoins coins view Fails)
    (h : Std.U64) {c : C} {u : Utxo} (hu : view c = lookup u) {t : WireCodec.Transaction}
    {v : codec.Transaction} (hv : SameTransaction t v) :
    spend.apply_spend hash verify coins env h c v ⦃ r =>
      let expected := match t.base with
        | .coinbase _ => none
        | .spend s => ConsensusRules.Spend.applySpend x h.val u s t.witness.1
      Outcome view Fails (fun fee u' => expected = some (u', fee.val)) (expected = none) r ⦄ := by
  unfold spend.apply_spend codec.Transaction.impl.base codec.Transaction.impl.witness
    codec.BoundedVec.as_slice
  simp only [bind_ok]
  have hb := hv.base
  cases h1 : t.base <;> cases h2 : v.base <;> rw [h1, h2] at hb <;> try exact hb.elim
  · exact (WP.spec_ok _).mpr rfl
  rename_i s b
  have hb : SameSpend s b := hb
  have hbase : SameBaseTx (.spend s) (.Spend b) := hb
  have hos : List.Forall₂ SameTxOut s.outputs.1 (alloc.vec.Vec.deref b.outputs).val := by
    rw [deref_val]; exact hb.outputs
  have his : List.Forall₂ SameTxIn s.inputs.1 (alloc.vec.Vec.deref b.inputs).val := by
    rw [deref_val]; exact hb.inputs
  have hws : List.Forall₂ SameWitness t.witness.1 (alloc.vec.Vec.deref v.witness).val := by
    rw [deref_val]; exact hv.witness
  -- `expected` is `none` as soon as one condition of `spendOk` fails.
  have bad : ∀ {P : Prop}, (∀ prev, resolve u s.inputs.1 = some prev →
      ConsensusRules.Spend.spendOk x h.val s t.witness.1 prev = true → P) → ¬ P →
      ConsensusRules.Spend.applySpend x h.val u s t.witness.1 = none := fun hP hn =>
    apply_none fun prev hp hk _ => hn (hP prev hp hk)
  simp only
  have hm := hb.minSpendHeight
  by_cases ha : h.val < s.minSpendHeight.1
  · rw [ite_eq_left (by simp only [gt_iff_lt]; scalar_tac)]
    refine (WP.spec_ok _).mpr (bad (P := s.minSpendHeight.1 ≤ h.val) (fun prev _ hk => ?_) (by omega))
    exact ((ConsensusRules.Spend.spendOk_iff ..).mp hk).2.2.2.2.2.1
  rw [ite_eq_right (by simp only [gt_iff_lt]; scalar_tac)]
  step with burn_count_spec hos as ⟨n, hn⟩
  have hmax : spend.MAX_BURN_OUTPUTS.val = 1 := by unfold spend.MAX_BURN_OUTPUTS; rfl
  by_cases hbc : 1 < burnCount s.outputs.1
  · rw [ite_eq_left (by simp only [gt_iff_lt]; scalar_tac)]
    refine (WP.spec_ok _).mpr (bad (P := burnCount s.outputs.1 ≤ 1) (fun prev _ hk => ?_) (by omega))
    exact ((ConsensusRules.Spend.spendOk_iff ..).mp hk).2.2.2.2.2.2.1
  rw [ite_eq_right (by simp only [gt_iff_lt]; scalar_tac)]
  refine WP.spec_bind (take_inputs_spec hc hu h his) ?_
  rintro ⟨r, c1⟩ hr
  cases r with
  | Err e =>
    refine (WP.spec_ok _).mpr ?_
    cases e with
    | Local e => exact hr
    | Invalid e =>
      refine bad (P := ∃ prev, Takes u h.val s.inputs.1 prev) (fun prev hp hk => ?_)
        fun ⟨prev, hp⟩ => hr prev hp
      have hk := (ConsensusRules.Spend.spendOk_iff ..).mp hk
      exact ⟨prev, hp, hk.2.1, (ConsensusRules.Spend.zip_all_iff ..).mpr hk.2.2.2.2.2.2.2.1⟩
  | Ok spent =>
  obtain ⟨u1, ⟨prev, hp, hsp, rfl⟩, hv1⟩ := hr
  have hprev : ∀ q, resolve u s.inputs.1 = some q → q = prev := fun q hq =>
    Option.some.inj (hq.symm.trans hp.resolved)
  have hsp' : List.Forall₂ SameSpendable (prev.map (·.output)) (alloc.vec.Vec.deref spent).val := by
    rw [deref_val]; exact hsp
  refine WP.spec_bind (amounts_spec hsp' hos) ?_
  rw [ConsensusRules.Spend.totalIn_eq]
  intro r hr
  cases r with
  | Err e =>
    refine (WP.spec_ok _).mpr (bad (fun q hq hk => ?_) hr)
    obtain rfl := hprev q hq
    have hk := (ConsensusRules.Spend.spendOk_iff ..).mp hk
    exact ⟨hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1⟩
  | Ok am =>
  obtain ⟨a, f⟩ := am
  obtain ⟨hgood, hai, hfi⟩ := hr
  have hl : (prev.map (·.output)).length = s.inputs.1.length := by
    rw [List.length_map]; exact ConsensusRules.Spend.resolve_length hp.resolved
  simp only
  refine WP.spec_bind (check_witnesses_spec henv hb hsp' hws hl hai hfi) ?_
  intro r hr
  cases r with
  | Err e =>
    refine (WP.spec_ok _).mpr (bad (fun q hq hk => ?_) hr)
    obtain rfl := hprev q hq
    have hk := (ConsensusRules.Spend.spendOk_iff ..).mp hk
    obtain ⟨_, hk'⟩ := hk.2.2.2.2.2.2.2.2
    exact ⟨hk.1, hk'⟩
  | Ok _ =>
  simp only
  have hok : ConsensusRules.Spend.spendOk x h.val s t.witness.1 prev = true :=
    (ConsensusRules.Spend.spendOk_iff ..).mpr ⟨hr.1, hp.distinct, hgood.1, hgood.2.1, hgood.2.2,
      by omega, by rw [ConsensusRules.Spend.MAX_BURN_OUTPUTS]; omega,
      (ConsensusRules.Spend.zip_all_iff ..).mp hp.ages, hl, hr.2⟩
  step with txid_spec henv.hash hbase ((base_tx_length_le _).trans (le_max (by decide)))
    as ⟨d, hd⟩
  refine WP.spec_bind (create_spec (w := fun _ => 0) hc hv1 hd hos s.outputs.2.2 h false fun _ => (WP.spec_ok _).mpr rfl) ?_
  rintro ⟨r, c2⟩ hr
  cases r with
  | Err e =>
    refine (WP.spec_ok _).mpr ?_
    cases e with
    | Local e => exact hr
    | Invalid e =>
      refine apply_none fun _ _ _ hf => ?_
      rw [show allFresh _ _ = false from hr] at hf
      cases hf
  | Ok _ =>
    obtain ⟨u2, ⟨hf, rfl⟩, hv2⟩ := hr
    refine (WP.spec_ok _).mpr ⟨_, ?_, hv2⟩
    show _ = some (_, f.val)
    rw [hfi]
    exact apply_some hp.resolved hok hf

/-! ## Inputs that name the same output -/

theorem out_point_eq_spec {a b : WireCodec.OutPoint} {v w : codec.OutPoint} (ha : SameOutPoint a v)
    (hb : SameOutPoint b w) :
    codec.OutPoint.Insts.CoreCmpPartialEqOutPoint.eq v w ⦃ r => r = true ↔ a = b ⦄ := by
  have e : a = b ↔ v.vout = w.vout ∧ v.txid = w.txid := by
    constructor
    · rintro rfl
      exact ⟨by have := ha.vout; have := hb.vout; scalar_tac,
        (Array.eq_iff _ _).mpr (bytes_inj (ha.txid.trans hb.txid.symm))⟩
    · rintro ⟨h2, h1⟩
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      have e1 : a1 = b1 := Subtype.ext (by rw [← ha.txid, ← hb.txid, h1])
      have e2 : a2 = b2 := Subtype.ext (by rw [← ha.vout, ← hb.vout, h2])
      rw [e1, e2]
  unfold codec.OutPoint.Insts.CoreCmpPartialEqOutPoint.eq
  split
  · rename_i hv
    refine WP.spec_mono (digest_eq_spec _ _) fun r hr => ?_
    rw [hr, e]; exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
  · rename_i hv
    refine (WP.spec_ok _).mpr ?_
    simp only [Bool.false_eq_true, false_iff, e]; exact fun h => hv h.1

theorem is_named_spec {ns : List WireCodec.OutPoint} {s : Slice codec.OutPoint}
    (hs : List.Forall₂ SameOutPoint ns s.val) {op : WireCodec.OutPoint} {v : codec.OutPoint}
    (hv : SameOutPoint op v) : spend.is_named s v ⦃ r => r = true ↔ op ∈ ns ⦄ := by
  have hl := hs.length_eq
  unfold spend.is_named spend.is_named_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  apply loop.spec_decr_nat
    (measure := fun (it : core.slice.iter.Iter codec.OutPoint) => s.val.length - it.i)
    (inv := fun it => it.slice = s ∧ it.i ≤ s.val.length ∧ op ∉ ns.take it.i)
  · rintro ⟨s', i⟩ ⟨rfl, hi, hinv⟩
    simp only at *
    unfold spend.is_named_loop.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    by_cases h : i < s'.val.length
    · rw [ho, List.getElem?_eq_getElem h, hit h]
      simp only
      step with out_point_eq_spec (hs.get (by omega) h) hv as ⟨r, hr⟩
      cases r with
      | true =>
        refine (WP.spec_ok _).mpr ?_
        simp only [true_iff]
        exact hr.mp rfl ▸ List.getElem_mem _
      | false =>
        refine (WP.spec_ok _).mpr ⟨rfl, h, ?_, by
          change s'.val.length - (i + 1) < _; omega⟩
        rw [List.take_succ_eq_append_getElem (by omega), List.mem_append, List.mem_singleton]
        rintro (h' | rfl)
        · exact hinv h'
        · exact absurd (hr.mpr rfl) (by simp)
    · obtain rfl : i = s'.val.length := by omega
      rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
      rw [List.take_of_length_le (by omega)] at hinv
      exact (WP.spec_ok _).mpr (by simpa using hinv)
  · exact ⟨rfl, Nat.zero_le _, by simp⟩

theorem name_inputs_spec {ns : List WireCodec.OutPoint} {n : alloc.vec.Vec codec.OutPoint}
    (hn : List.Forall₂ SameOutPoint ns n.val) (hd : ns.Nodup) {ins : List WireCodec.TxIn}
    {s : Slice codec.TxIn} (hs : List.Forall₂ SameTxIn ins s.val)
    (hmax : ns.length + ins.length ≤ Std.Usize.max) :
    spend.name_inputs n s ⦃ r => if r.1 = true then (ns ++ ins.map (·.prevout)).Nodup ∧
        List.Forall₂ SameOutPoint (ns ++ ins.map (·.prevout)) r.2.val
      else ¬ (ns ++ ins.map (·.prevout)).Nodup ⦄ := by
  have hl := hs.length_eq
  unfold spend.name_inputs spend.name_inputs_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  refine slice_try_loop (fun i (st : alloc.vec.Vec codec.OutPoint) =>
    (ns ++ (ins.take i).map (·.prevout)).Nodup ∧
      List.Forall₂ SameOutPoint (ns ++ (ins.take i).map (·.prevout)) st.val) _
    (by simpa using ⟨hd, hn⟩) ?_ ?_
  · rintro st ⟨h1, h2⟩
    unfold spend.name_inputs_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    rw [List.take_of_length_le (by omega)] at h1 h2
    exact (WP.spec_ok _).mpr ⟨_, rfl, by simpa using ⟨h1, h2⟩⟩
  · rintro i st hi ⟨h1, h2⟩
    have ht : SameTxIn ins[i] s.val[i] := hs.get (by omega) hi
    have hsplit : ins.take (i + 1) = ins.take i ++ [ins[i]] :=
      List.take_succ_eq_append_getElem (by omega)
    have hsl := h2.length_eq
    simp only [List.length_append, List.length_map, List.length_take] at hsl
    unfold spend.name_inputs_loop.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    step with is_named_spec (by rw [deref_val]; exact h2) ht.prevout as ⟨b, hb⟩
    have hnd : (ns ++ (ins.take (i + 1)).map (·.prevout)).Nodup ↔
        ins[i].prevout ∉ ns ++ (ins.take i).map (·.prevout) := by
      rw [hsplit, List.map_append, ← List.append_assoc, List.nodup_append]
      constructor
      · rintro ⟨-, -, h⟩ hm
        exact h _ hm _ (by simp) rfl
      · intro h
        refine ⟨h1, by simp, ?_⟩
        rintro a ha b hb rfl
        obtain rfl := List.mem_singleton.mp hb
        exact h ha
    cases b with
    | true =>
      refine (WP.spec_ok _).mpr (.inr ⟨_, rfl, ?_⟩)
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro h
      refine hnd.mp ?_ (hb.mp rfl)
      refine h.sublist (List.Sublist.append_left (List.Sublist.map _ (List.take_sublist _ _)) _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with alloc.vec.Vec.push_spec as ⟨st', hst'⟩
      refine .inl ⟨st', rfl, hnd.mpr fun h => absurd (hb.mpr h) (by simp), ?_⟩
      rw [hst', hsplit, List.map_append, ← List.append_assoc]
      exact List.rel_append h2 (by simpa using ht.prevout)

open ConsensusRules.Spend (blockSpent txSpent runSpends)

theorem block_spent_length_le (ts : List WireCodec.Transaction) :
    (blockSpent ts).length ≤ 1024 * ts.length := by
  induction ts with
  | nil => simp [blockSpent]
  | cons t ts ih =>
    have h : (txSpent t.base).length ≤ 1024 := by
      cases t.base with
      | coinbase c => simp [txSpent]
      | spend s => rw [txSpent, ConsensusRules.Spend.prevouts, List.length_map]; exact s.inputs.2.2
    rw [blockSpent, List.flatMap_cons, List.length_append, List.length_cons]
    rw [blockSpent] at ih
    omega

theorem check_inputs_differ_spec {ts : List WireCodec.Transaction} {s : Slice codec.Transaction}
    (hs : List.Forall₂ SameTransaction ts s.val) (hn : ts.length ≤ WireCodec.MAX_BLOCK_TXS) :
    let good := (∀ t ∈ ts, ∃ b, t.base = .spend b) ∧ (blockSpent ts).Nodup
    spend.check_inputs_differ s ⦃ r => match r with
      | .Ok _ => good
      | .Err _ => ¬ good ⦄ := by
  intro good
  have hl := hs.length_eq
  have h4096 : WireCodec.MAX_BLOCK_TXS = 4096 := rfl
  unfold spend.check_inputs_differ spend.check_inputs_differ_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  refine slice_try_loop (fun i (st : alloc.vec.Vec codec.OutPoint) =>
    (∀ t ∈ ts.take i, ∃ b, t.base = .spend b) ∧ (blockSpent (ts.take i)).Nodup ∧
      List.Forall₂ SameOutPoint (blockSpent (ts.take i)) st.val) _
    (by simp [blockSpent]) ?_ ?_
  · rintro st ⟨h1, h2, -⟩
    unfold spend.check_inputs_differ_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    rw [List.take_of_length_le (by omega)] at h1 h2
    exact (WP.spec_ok _).mpr ⟨_, rfl, h1, h2⟩
  · rintro i st hi ⟨h1, h2, h3⟩
    have ht : SameTransaction ts[i] s.val[i] := hs.get (by omega) hi
    have hsplit : ts.take (i + 1) = ts.take i ++ [ts[i]] :=
      List.take_succ_eq_append_getElem (by omega)
    unfold spend.check_inputs_differ_loop.body codec.Transaction.impl.base codec.BoundedVec.as_slice
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    have hb := ht.base
    cases e1 : ts[i].base <;> cases e2 : s.val[i].base <;> rw [e1, e2] at hb <;> try exact hb.elim
    · refine (WP.spec_ok _).mpr (.inr ⟨_, rfl, fun h => ?_⟩)
      obtain ⟨b, hb⟩ := h.1 ts[i] (List.getElem_mem _)
      rw [e1] at hb; cases hb
    · rename_i b v
      have hb : SameSpend b v := hb
      have hbs : blockSpent (ts.take (i + 1)) =
          blockSpent (ts.take i) ++ b.inputs.1.map (·.prevout) := by
        rw [hsplit, blockSpent, List.flatMap_append]; simp [blockSpent, e1, txSpent,
          ConsensusRules.Spend.prevouts]
      have hlen := block_spent_length_le (ts.take i)
      have hlen' : b.inputs.1.length ≤ 1024 := b.inputs.2.2
      have hti : (ts.take i).length = i := by simp; omega
      simp only
      refine WP.spec_bind (name_inputs_spec h3 h2 (ins := b.inputs.1)
        (by rw [deref_val]; exact hb.inputs) (le_max (by omega))) ?_
      rintro ⟨r, n'⟩ hr
      cases r with
      | true =>
        refine (WP.spec_ok _).mpr (.inl ⟨n', rfl, ?_, ?_⟩)
        · intro t htm
          rw [hsplit, List.mem_append, List.mem_singleton] at htm
          rcases htm with h | rfl
          · exact h1 t h
          · exact ⟨b, e1⟩
        · rw [hbs]; exact hr
      | false =>
        refine (WP.spec_ok _).mpr (.inr ⟨_, rfl, fun h => ?_⟩)
        refine (show ¬ _ from hr) (h.2.sublist ?_)
        rw [← hbs]
        conv_rhs => rw [← List.take_append_drop (i + 1) ts, blockSpent, List.flatMap_append]
        exact List.sublist_append_left _ _

/-! ## All transactions after the coinbase -/

theorem apply_spends_spec {C E : Type} {coins : spend.Coins C E} {view : C → View}
    {Fails : E → Prop} (henv : SameEnv hash verify x env) (hc : IsCoins coins view Fails)
    (h : Std.U64) {c : C} {u : Utxo} (hu : view c = lookup u) {ts : List WireCodec.Transaction}
    {s : Slice codec.Transaction} (hs : List.Forall₂ SameTransaction ts s.val)
    (hn : ts.length ≤ WireCodec.MAX_BLOCK_TXS) :
    spend.apply_spends hash verify coins env h c s ⦃ r =>
      Outcome view Fails (fun (fees : Std.U128) u' => fees.val ≤ 2 ^ 76 ∧
          runSpends x h.val u ts = some (u', fees.val)) (runSpends x h.val u ts = none) r ⦄ := by
  have hl := hs.length_eq
  have h4096 : WireCodec.MAX_BLOCK_TXS = 4096 := rfl
  unfold spend.apply_spends spend.apply_spends_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  refine slice_try_loop (σ := C × Std.U128) (fun i st => ∃ w, view st.1 = lookup w ∧
    st.2.val ≤ 2 ^ 64 * i ∧ runSpends x h.val u ts = match runSpends x h.val w (ts.drop i) with
      | none => none
      | some (w', f) => some (w', st.2.val + f)) _ ⟨u, hu, by simp, ?_⟩ ?_ ?_
  · rw [List.drop_zero]
    cases runSpends x h.val u ts <;> simp
  · rintro ⟨c, fees⟩ ⟨w, hv, hf, hr⟩
    simp only
    unfold spend.apply_spends_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    rw [List.drop_of_length_le (by omega)] at hr
    exact (WP.spec_ok _).mpr ⟨_, rfl, w, ⟨by simp only at hf; omega, hr⟩, hv⟩
  · rintro i ⟨c, fees⟩ hi ⟨w, hv, hf, hr⟩
    have ht : SameTransaction ts[i] s.val[i] := hs.get (by omega) hi
    simp only at hv hf hr ⊢
    rw [List.drop_eq_getElem_cons (by omega), runSpends] at hr
    unfold spend.apply_spends_loop.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    refine WP.spec_bind (apply_spend_spec henv hc h hv ht) ?_
    rintro ⟨r, c'⟩ hstep
    cases r with
    | Err e =>
      refine (WP.spec_ok _).mpr (.inr ⟨_, rfl, ?_⟩)
      cases e with
      | Local e => exact hstep
      | Invalid e =>
        show runSpends x h.val u ts = none
        have hstep : (match ts[i].base with
          | .coinbase _ => none
          | .spend s => ConsensusRules.Spend.applySpend x h.val w s ts[i].witness.1) = none := hstep
        rw [hr]
        split at hstep <;> rename_i e1 <;> rw [e1]
        simp only [hstep]
    | Ok fee =>
      obtain ⟨w', hstep, hv'⟩ := hstep
      have hx := cast_u128 fee
      have hfee := fee.hBounds
      simp only [UScalarTy.U64_numBits_eq] at hfee
      change (do let i1 ← lift (UScalar.cast .U128 fee); let f1 ← fees + i1
                 ok (cont ((⟨s, i + 1⟩ : core.slice.iter.Iter _), c', f1))) ⦃ _ ⦄
      simp only [lift, bind_ok]
      step as ⟨f1, hf1⟩
      refine .inl ⟨(c', f1), rfl, w', hv', by simp only; omega, ?_⟩
      simp only
      rw [hr, hf1, hx]
      split at hstep
      · cases hstep
      · rename_i e1
        rw [e1]
        simp only [hstep]
        cases runSpends x h.val w' (ts.drop (i + 1)) with
        | none => rfl
        | some p => simp only [Nat.add_assoc]

/-! ## A block -/

theorem connect_none {h : Nat} {u : Utxo} {t : WireCodec.Transaction}
    {rest : List WireCodec.Transaction} {cb : WireCodec.Coinbase} (ht : t.base = .coinbase cb)
    (hn : ∀ mid fees, runSpends x h u rest = some (mid, fees) → 1 ≤ h → cb.blockHeight.1 = h →
      (blockSpent rest).Nodup → totalOut cb.outputs.1 ≤ MonetaryInvariants.subsidyAtHeight h + fees →
      allFresh mid (createdFrom (WireCodec.txid x.hash (.coinbase cb)) h (coinbaseWait h) 0 0 cb.outputs.1) = true →
      False) : ConsensusRules.Spend.connectBlock x h u (t :: rest) = none := by
  unfold ConsensusRules.Spend.connectBlock
  simp only [ht]
  split
  · rfl
  · rename_i mid fees hr
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact (hn mid fees hr hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2).elim
    · rfl

theorem connect_some {h : Nat} {u mid : Utxo} {fees : Nat} {t : WireCodec.Transaction}
    {rest : List WireCodec.Transaction} {cb : WireCodec.Coinbase} (ht : t.base = .coinbase cb)
    (hr : runSpends x h u rest = some (mid, fees)) (h1 : 1 ≤ h) (h2 : cb.blockHeight.1 = h)
    (h3 : (blockSpent rest).Nodup)
    (h4 : totalOut cb.outputs.1 ≤ MonetaryInvariants.subsidyAtHeight h + fees)
    (h5 : allFresh mid (createdFrom (WireCodec.txid x.hash (.coinbase cb)) h (coinbaseWait h) 0 0 cb.outputs.1) =
      true) : ConsensusRules.Spend.connectBlock x h u (t :: rest) =
        some (mid ++ createdFrom (WireCodec.txid x.hash (.coinbase cb)) h (coinbaseWait h) 0 0 cb.outputs.1) := by
  unfold ConsensusRules.Spend.connectBlock
  simp only [ht]
  rw [hr]
  refine ite_eq_left ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

theorem run_spends_spend {h : Nat} {ts : List WireCodec.Transaction} :
    ∀ {u v : Utxo} {f : Nat}, runSpends x h u ts = some (v, f) → ∀ t ∈ ts, ∃ b, t.base = .spend b := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    intro u v f hr t ht
    rw [runSpends] at hr
    split at hr
    · cases hr
    · rename_i s e
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨s, e⟩
      split at hr
      · cases hr
      split at hr
      · cases hr
      · rename_i h2
        exact ih h2 t ht

theorem connect_block_spec {C E : Type} {coins : spend.Coins C E} {view : C → View}
    {Fails : E → Prop} (henv : SameEnv hash verify x env) (hc : IsCoins coins view Fails)
    (h : Std.U64) {c : C} {u : Utxo} (hu : view c = lookup u) {ts : List WireCodec.Transaction}
    {s : Slice codec.Transaction} (hs : List.Forall₂ SameTransaction ts s.val)
    (hn : ts.length ≤ WireCodec.MAX_BLOCK_TXS) :
    spend.connect_block hash verify coins env h c s ⦃ r =>
      let expected := ConsensusRules.Spend.connectBlock x h.val u ts
      Outcome view Fails (fun _ u' => expected = some u') (expected = none) r ⦄ := by
  have hl := hs.length_eq
  unfold spend.connect_block codec.Transaction.impl.base codec.Coinbase.impl.block_height
    codec.Coinbase.impl.outputs codec.BoundedVec.as_slice core.slice.Slice.is_empty
  simp only [bind_ok]
  cases ts with
  | nil =>
    rw [ite_eq_left (by simp at hl; simp [← hl])]
    exact (WP.spec_ok _).mpr rfl
  | cons t rest =>
  have hlen : s.val.length = rest.length + 1 := by simpa using hl.symm
  rw [List.length_cons] at hn
  rw [ite_eq_right (by simp only [Slice.length, decide_eq_true_eq]; omega)]
  have h0 : SameTransaction t s.val[0] := by simpa using hs.get (i := 0) (by simp) (by omega)
  have htail : List.Forall₂ SameTransaction rest (s.val.drop 1) := by
    simpa using List.forall₂_drop 1 hs
  step as ⟨first, hfirst⟩
  have hfirst : first = s.val[0] := by simpa using hfirst
  subst hfirst
  have hb := h0.base
  have none_of : ∀ {b}, t.base = .spend b →
      ConsensusRules.Spend.connectBlock x h.val u (t :: rest) = none := by
    intro b e; unfold ConsensusRules.Spend.connectBlock; simp only [e]
  cases e1 : t.base <;> cases e2 : s.val[0].base <;> rw [e1, e2] at hb <;> try exact hb.elim
  swap
  · exact (WP.spec_ok _).mpr (none_of e1)
  rename_i cb v
  have hb : SameCoinbase cb v := hb
  simp only
  by_cases hz : h.val = 0
  · rw [ite_eq_left (UScalar.eq_of_val_eq hz)]
    exact (WP.spec_ok _).mpr (connect_none e1 fun _ _ _ h1 _ _ _ _ => by omega)
  rw [ite_eq_right fun e => hz (congrArg UScalar.val e)]
  have hbh := hb.blockHeight
  by_cases hh : cb.blockHeight.1 = h.val
  swap
  · rw [ite_eq_left (bne_iff_ne.mpr fun e => hh (by rw [← hbh, e]))]
    exact (WP.spec_ok _).mpr (connect_none e1 fun _ _ _ _ h1 _ _ _ => hh h1)
  rw [ite_eq_right (by
    rw [bne_iff_ne, not_not]; exact UScalar.eq_of_val_eq (hbh.trans hh))]
  refine WP.spec_bind (Pₘ := fun tail : Slice codec.Transaction => tail.val = s.val.drop 1) ?_ ?_
  · unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
    rw [ite_eq_left (by change 1 ≤ s.val.length; omega)]
    exact (WP.spec_ok _).mpr (Slice.getElem!_val_drop _ _)
  intro tail htl
  rw [← htl] at htail
  have hrest : rest.length ≤ WireCodec.MAX_BLOCK_TXS := by omega
  refine WP.spec_bind (check_inputs_differ_spec htail hrest) ?_
  intro r hr
  cases r with
  | Err e =>
    refine (WP.spec_ok _).mpr (connect_none e1 fun mid fees hrun _ _ hnd _ _ =>
      hr ⟨run_spends_spend hrun, hnd⟩)
  | Ok _ =>
  simp only
  refine WP.spec_bind (apply_spends_spec henv hc h hu htail hrest) ?_
  rintro ⟨r, c1⟩ hrun
  cases r with
  | Err e =>
    refine (WP.spec_ok _).mpr ?_
    cases e with
    | Local e => exact hrun
    | Invalid e =>
      refine connect_none e1 fun mid fees hrun' _ _ _ _ _ => ?_
      rw [show runSpends x h.val u rest = none from hrun] at hrun'
      cases hrun'
  | Ok fees =>
  obtain ⟨mid, ⟨hf76, hrun⟩, hmid⟩ := hrun
  have hos : List.Forall₂ SameTxOut cb.outputs.1 (alloc.vec.Vec.deref v.outputs).val := by
    rw [deref_val]; exact hb.outputs
  refine WP.spec_bind (total_out_spec hos) ?_
  intro out hout
  refine WP.spec_bind (subsidy_at_height_spec h) ?_
  intro sub hsub
  have hsub' := cast_u128 sub
  have hsb := sub.hBounds
  simp only [UScalarTy.U64_numBits_eq] at hsb
  simp only [lift, bind_ok]
  step as ⟨lim, hlim⟩
  rw [hsub', hsub] at hlim
  by_cases hle : totalOut cb.outputs.1 ≤ MonetaryInvariants.subsidyAtHeight h.val + fees.val
  swap
  · rw [ite_eq_left (by change lim.val < out.val; omega)]
    refine (WP.spec_ok _).mpr (connect_none e1 fun mid' fees' hrun' _ _ _ hle' _ => hle ?_)
    rw [hrun] at hrun'
    cases hrun'
    exact hle'
  rw [ite_eq_right (by change ¬ lim.val < out.val; omega)]
  have hbase : SameBaseTx (.coinbase cb) (.Coinbase v) := hb
  step with txid_spec henv.hash hbase ((base_tx_length_le _).trans (le_max (by decide)))
    as ⟨d, hd⟩
  refine WP.spec_mono (create_spec hc hmid hd hos cb.outputs.2.2 h true (coinbase_wait_spec h)) ?_
  rintro ⟨r, c2⟩ hr2
  cases r with
  | Err e =>
    cases e with
    | Local e => exact hr2
    | Invalid e =>
      refine connect_none e1 fun mid' fees' hrun' _ _ _ _ hf => ?_
      rw [hrun] at hrun'
      cases hrun'
      rw [show allFresh _ _ = false from hr2] at hf
      cases hf
  | Ok _ =>
    obtain ⟨u2, ⟨hf, rfl⟩, hv2⟩ := hr2
    exact ⟨_, connect_some e1 hrun (by omega) hh hr.2 hle hf, hv2⟩

end

end RulesAeneas
