import RulesAeneas.Spend
import ConsensusRules.ChainProofs

/-! The four questions of a block store (`chain_rules.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow
open core_types

namespace RulesAeneas

open ConsensusRules.ValidBlock (Network headerValid nBitsOf zeroHash genesisBody)

/-! ## The chain of earlier headers -/

section
variable {M : WireCodec.Bytes → WireCodec.Hash32}

theorem parent_and_times_spec (d : Digest32) (s : Slice chain_rules.BlockLink) :
    chain_rules.parent_and_times d s ⦃ r =>
      (∀ l, s.val.getLast? = some l → r.1 = l.id) ∧ r.2.val = s.val.map (·.timestamp) ⦄ := by
  unfold chain_rules.parent_and_times chain_rules.parent_and_times_loop
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  refine slice_try_loop (σ := Digest32 × alloc.vec.Vec Std.U64)
    (fun i st => (∀ l, (s.val.take i).getLast? = some l → st.1 = l.id) ∧
      st.2.val = (s.val.take i).map (·.timestamp)) _ (by simp) ?_ ?_
  · rintro ⟨p, t⟩ hinv
    simp only
    unfold chain_rules.parent_and_times_loop.body
    step with slice_next_spec as ⟨o, it, ho, _⟩
    rw [ho, List.getElem?_eq_none (Nat.le_refl _)]
    refine (WP.spec_ok _).mpr ⟨_, rfl, ?_⟩
    simpa only [List.take_length] using hinv
  · rintro i ⟨p, t⟩ hi ⟨-, ht⟩
    simp only at ht ⊢
    unfold chain_rules.parent_and_times_loop.body
    step with slice_next_spec as ⟨o, it, ho, hit⟩
    rw [ho, List.getElem?_eq_getElem hi, hit hi]
    simp only
    have hlen : t.val.length < Std.Usize.max := by
      rw [ht, List.length_map, List.length_take]
      have : s.val.length ≤ Std.Usize.max := s.property
      omega
    step as ⟨t', ht'⟩
    left
    refine ⟨(_, _), rfl, ?_, ?_⟩
    · intro l hl
      rw [List.take_succ_eq_append_getElem hi, List.getLast?_append] at hl
      simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at hl
      rw [hl]
    · simp only
      rw [ht', ht, List.take_succ_eq_append_getElem hi, List.map_append]
      rfl

theorem getD_append_right (a b : List Nat) (i : Nat) :
    (a ++ b).getD (a.length + i) 0 = b.getD i 0 := by
  simp [List.getD, List.getElem?_append_right]

/-- The rules for a timestamp read only the last eleven. -/
theorem timestamps_suffix {a b : List Nat} (hb : b ≠ []) (h : min (a ++ b).length 11 ≤ b.length)
    (t : Nat) : ConsensusRules.timestampValid (a ++ b) t = ConsensusRules.timestampValid b t := by
  have hl := List.length_pos_iff.mpr hb
  rw [List.length_append] at h
  have h1 : ConsensusRules.parentTimestamp (a ++ b) = ConsensusRules.parentTimestamp b := by
    rw [ConsensusRules.parentTimestamp, List.length_append,
      show a.length + b.length - 1 = a.length + (b.length - 1) by omega, getD_append_right,
      ConsensusRules.parentTimestamp]
  have h2 : ConsensusRules.mtp11 (a ++ b) = ConsensusRules.mtp11 b := by
    rw [ConsensusRules.mtp11, List.length_append,
      show min (a.length + b.length) 11 = min b.length 11 by omega,
      show a.length + b.length - min b.length 11 + min b.length 11 / 2 =
        a.length + (b.length - min b.length 11 + min b.length 11 / 2) by omega,
      getD_append_right, ConsensusRules.mtp11]
  rw [ConsensusRules.timestampValid, h1, h2, ConsensusRules.timestampValid]
  cases a <;> cases b <;> simp_all

theorem links_times {last : List WireCodec.BlockHeader} {rs : List chain_rules.BlockLink}
    (h : List.Forall₂ (IsLink M) last rs) :
    (rs.map (·.timestamp)).map (·.val) = last.map (·.timestamp.1.1) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, List.map_cons, ih, h.timestamp]

/-- What the Rust keeps of the chain `hs` is enough for the rules. -/
theorem follows_iff {hs : List WireCodec.BlockHeader} {a : chain_rules.Ancestors}
    (ha : IsChain M hs a) {p : Digest32} {t : Slice Std.U64}
    (hp : ∀ l, a.recent.val.getLast? = some l → p = l.id)
    (ht : t.val = a.recent.val.map (·.timestamp)) (x : WireCodec.BlockHeader) :
    hs ≠ [] ∧ (headerFollows M hs x = true ↔ brokenBeforeMining
      ⟨p, a.parent_work, a.height, a.genesis.timestamp, a.genesis.n_bits, t⟩ x = none) := by
  obtain ⟨g, hg, hgl⟩ := ha.genesis
  obtain ⟨earlier, last, rfl, hl, hr⟩ := ha.recent
  have hne : earlier ++ last ≠ [] := by rintro h; rw [h] at hg; cases hg
  refine ⟨hne, ?_⟩
  have hpos := List.length_pos_iff.mpr hne
  have hlast : last ≠ [] := by
    rintro rfl; simp only [List.length_nil] at hl; omega
  have hh := ha.height
  have htimes : times t = last.map (·.timestamp.1.1) := by
    rw [times, ht, links_times hr]
  have hparent : bytes p.val = (WireCodec.blockId M (last.getLast hlast)).1 := by
    have hrl := hr.length_eq
    have hpos' := List.length_pos_iff.mpr hlast
    have hi := hr.get (i := last.length - 1) (by omega) (by omega)
    have h1 : a.recent.val.getLast? = some a.recent.val[last.length - 1] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [hrl]
    rw [hp _ h1, List.getLast_eq_getElem]
    exact hi.id
  have hget : (earlier ++ last).getLast? = some (last.getLast hlast) := by
    rw [List.getLast?_append, List.getLast?_eq_some_getLast hlast]; rfl
  have hsuffix := timestamps_suffix (a := earlier.map (·.timestamp.1.1))
    (b := last.map (·.timestamp.1.1)) (by simpa using hlast)
    (by simpa [List.length_append] using hl) x.timestamp.1.1
  have hcomplete : ¬ (a.height.val = 0 ∨ (last.map (·.timestamp.1.1)).length <
      min a.height.val 11) := by
    rw [List.length_map, hh]; omega
  have hgmax : g.timestamp.1.1 ≤ WireCodec.MAX_CONSENSUS_TIMESTAMP := of_decide_eq_true g.timestamp.2
  have hpt : ConsensusRules.parentTimestamp (last.map (·.timestamp.1.1)) =
      (last.getLast hlast).timestamp.1.1 := by
    rw [ConsensusRules.parentTimestamp, List.length_map, List.getLast_eq_getElem, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem (by have := List.length_pos_iff.mpr hlast; omega)]
    rfl
  have hpmax : (last.getLast hlast).timestamp.1.1 ≤ WireCodec.MAX_CONSENSUS_TIMESTAMP :=
    of_decide_eq_true (last.getLast hlast).timestamp.2
  unfold headerFollows ConsensusRules.ValidBlock.timestampOf ConsensusRules.ValidBlock.nBitsOf
    brokenBeforeMining nBitsFollow
  simp only [hg, hget, htimes, List.map_append, hsuffix, hgl.timestamp, hgl.nBits, g.nBits.2, hpt,
    hgmax, hpmax, hh, and_self, decide_true, Bool.true_and, hparent, Bool.and_eq_true]
  rw [ite_eq_right (by rw [← hh]; exact hcomplete)]
  by_cases h1 : x.prevHash = WireCodec.blockId M (last.getLast hlast)
  · rw [ite_eq_right (not_not.mpr (congrArg Subtype.val h1))]
    simp only [h1, decide_true, true_and]
    split <;> simp_all
  · rw [ite_eq_left (fun h => h1 (Subtype.ext h))]
    simp [h1]

/-- `headerFollows` leaves out nothing but the proof of work. -/
theorem header_valid_eq (net : Network) (hs : List WireCodec.BlockHeader) (x : WireCodec.BlockHeader) :
    headerValid net hs x = (headerFollows net.env.hash hs x &&
      ConsensusRules.powValid (WireCodec.powHash net.env.hash net.blake3 x).1 (nBitsOf x)) := by
  unfold headerValid headerFollows
  cases hs.head? <;> cases hs.getLast? <;> rfl

/-! ## The questions about a header -/

theorem unmined_header_spec {hs : List WireCodec.BlockHeader} {a : chain_rules.Ancestors}
    (ha : IsChain M hs a) (s : Slice Std.U8) :
    chain_rules.unmined_header_valid a s ⦃ r =>
      r = match WireCodec.headerCodec.decode (bytes s.val) with
        | some (x, _) => headerFollows M hs x
        | none => false ⦄ := by
  unfold chain_rules.unmined_header_valid codec.Reader.new chain_rules.header_context
  simp only [bind_ok]
  step with header_read_spec as ⟨o, r', h⟩
  cases hd : WireCodec.headerCodec.decode (bytes s.val) with
  | none => rw [hd] at h; obtain ⟨e, _, h⟩ := h; cases h; exact (WP.spec_ok _).mpr rfl
  | some p =>
    obtain ⟨x, rest⟩ := p
    rw [hd] at h
    obtain ⟨v, _, h, hv, -⟩ := h
    cases h
    simp only
    step with parent_and_times_spec as ⟨p, t, hp, ht⟩
    have hf := (follows_iff ha (t := alloc.vec.Vec.deref t) hp (by rw [deref_val]; exact ht) x).2
    step with check_unmined_spec _ hv as ⟨o, ho⟩
    subst ho
    cases hb : brokenBeforeMining _ x with
    | none => rw [hf.mpr hb]; exact (WP.spec_ok _).mpr rfl
    | some e =>
      rw [show headerFollows M hs x = false from
        Bool.eq_false_iff.mpr fun h => by rw [hf.mp h] at hb; cases hb]
      exact (WP.spec_ok _).mpr rfl

variable {H F : Type} {inst : HashFn H} {inst' : core.ops.function.Fn F (Slice Std.U8) Digest32}
  {h : H} {b : F} {net : Network}

theorem workOf_zero : workOf chainwork.ChainWork.ZERO = 0 := by
  unfold chainwork.ChainWork.ZERO
  simp [workOf, limbs, Array.repeat]

set_option exponentiation.threshold 384 in
theorem chain_work_spec (hh : TaggedHash inst h net.env.hash) (hb : PlainHash inst' b net.blake3)
    {id : Digest32} (hid : bytes id.val = net.env.genesisId.1)
    {chain : Option (List WireCodec.BlockHeader)} {a : Option chain_rules.Ancestors}
    (ha : Option.Rel (IsChain net.env.hash) chain a) (s : Slice Std.U8) :
    chain_rules.chain_work inst inst' h b id a s ⦃ o =>
      o.map workOf = match WireCodec.headerCodec.decode (bytes s.val) with
        | some (x, _) => chainWorkAfter net chain x
        | none => none ⦄ := by
  unfold chain_rules.chain_work codec.Reader.new chain_rules.header_context
  simp only [bind_ok]
  step with header_read_spec as ⟨o, r', h⟩
  cases hd : WireCodec.headerCodec.decode (bytes s.val) with
  | none => rw [hd] at h; obtain ⟨e, _, h⟩ := h; cases h; exact (WP.spec_ok _).mpr rfl
  | some p =>
    obtain ⟨x, rest⟩ := p
    rw [hd] at h
    obtain ⟨v, _, h, hv, -⟩ := h
    cases h
    simp only
    cases ha with
    | none =>
      simp only [chainWorkAfter]
      step with genesis_header_spec hh id hv as ⟨g, hg⟩
      subst hg
      simp only [hid, ← Subtype.ext_iff]
      by_cases hg : x.nonce = zeroHash ∧ x.prevHash = zeroHash ∧
        WireCodec.blockId net.env.hash x = net.env.genesisId
      · rw [ite_eq_left hg, ite_eq_left (decide_eq_true hg)]
        exact (WP.spec_ok _).mpr (congrArg some workOf_zero)
      · rw [ite_eq_right hg, ite_eq_right (by simpa using hg)]
        exact (WP.spec_ok _).mpr rfl
    | @some hs a ha =>
      simp only
      step with parent_and_times_spec as ⟨p, t, hp, ht⟩
      obtain ⟨hne, hf⟩ := follows_iff ha (t := alloc.vec.Vec.deref t) hp (by rw [deref_val]; exact ht) x
      step with check_header_spec hh hb _ hv as ⟨o, ho⟩
      have hwork : workOf a.parent_work +
          ConsensusRules.blockWork (ConsensusRules.expand x.nBits.1.1) =
          ConsensusRules.tipWork ((hs ++ [x]).map nBitsOf) := by
        rw [ha.work, List.map_append,
          ConsensusRules.tip_work_extend _ _ (by simpa using hne)]
        simp [ConsensusRules.segmentWork, nBitsOf]
      have hsmall : ConsensusRules.tipWork ((hs ++ [x]).map nBitsOf) < 2 ^ 319 := by
        apply ConsensusRules.work_fits
        · intro n hn
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hn
          exact (canonical_eq _).symm.trans y.nBits.2
        · have := a.height.hBounds
          have := ha.height
          rw [List.length_map, List.length_append]
          simp only [List.length_singleton]
          scalar_tac
      rw [headerVerdict] at ho
      simp only [hwork] at ho
      simp only [chainWorkAfter, header_valid_eq, Bool.and_eq_true,
        show nBitsOf x = x.nBits.1.1 from rfl]
      cases hx : brokenBeforeMining _ x with
      | some e =>
        rw [hx] at ho
        simp only at ho
        subst ho
        rw [ite_eq_right fun h => by rw [hf.mp h.1] at hx; cases hx]
        exact (WP.spec_ok _).mpr rfl
      | none =>
        rw [hx] at ho
        simp only at ho
        rw [hf.mpr hx]
        cases hw : ConsensusRules.powValid (WireCodec.powHash net.env.hash net.blake3 x).1 x.nBits.1.1 with
        | false =>
          rw [hw, ite_eq_left rfl] at ho
          simp only at ho
          subst ho
          exact (WP.spec_ok _).mpr rfl
        | true =>
          rw [hw, ite_eq_right (by decide), ite_eq_right (by
            have : (2 : Nat) ^ 319 ≤ 2 ^ 384 := Nat.pow_le_pow_right (by decide) (by decide)
            omega)] at ho
          obtain ⟨w, rfl, hw'⟩ := ho
          exact (WP.spec_ok _).mpr (congrArg some hw')

/-! ## The questions about a block -/

theorem link_spec (hh : TaggedHash inst h M) (s : Slice Std.U8) :
    chain_rules.link inst h s ⦃ o => match WireCodec.blockCodec.decodeAll (bytes s.val) with
      | some b =>
        if s.val.length ≤ ConsensusRules.Weight.W_MAX ∧ b.rootsMatch M = true then
          ∃ l, o = some l ∧ IsLink M b.header l
        else o = none
      | none => o = none ⦄ := by
  unfold chain_rules.link
  step with read_block_spec hh s as ⟨r, hr⟩
  cases hd : WireCodec.blockCodec.decodeAll (bytes s.val) with
  | none => rw [hd] at hr; obtain ⟨e, rfl⟩ := hr; exact (WP.spec_ok _).mpr rfl
  | some b =>
    rw [hd] at hr
    simp only at hr ⊢
    split at hr
    · rename_i hc
      obtain ⟨v, rfl, hv⟩ := hr
      simp only [ite_eq_left hc]
      step with block_id_spec hh hv.header as ⟨i, hi⟩
      simp only [codec.Timestamp.get, codec.NBits.get, bind_ok]
      exact (WP.spec_ok _).mpr ⟨_, rfl, hi, hv.header.prevHash, hv.header.timestamp,
        hv.header.nBits⟩
    · rename_i hc
      obtain ⟨e, rfl⟩ := hr
      simp only [ite_eq_right hc]
      exact (WP.spec_ok _).mpr rfl

theorem outworks_spec (a b : chainwork.ChainWork) :
    chain_rules.outworks a b ⦃ r => r = decide (workOf b < workOf a) ⦄ := by
  unfold chain_rules.outworks core.cmp.impls.PartialOrdShared.gt
  change (core.cmp.PartialOrd.gt_body
    chainwork.ChainWork.Insts.CoreCmpPartialOrdChainWork.partial_cmp a b) ⦃ _ ⦄
  unfold core.cmp.PartialOrd.gt_body
  step with partial_compare_work_spec as ⟨o, ho⟩
  rw [ho]
  simp [compare_gt_iff_gt]

end

section
open ConsensusRules.Spend (Utxo lookup)
variable {H V C E : Type} {hash : HashFn H} {verify : VerifyFn V} {net : Network}
  {env : spend.Env H V} {coins : spend.Coins C E} {view : C → View} {Fails : E → Prop}

theorem connect_spec (henv : SameEnv hash verify net.env env) (hc : IsCoins coins view Fails)
    {extra : weight.ExtraSigWeight} (hx : net.extraSigWeight = extraOf extra) (h : Std.U64)
    {c : C} {u : Utxo} (hu : view c = lookup u)
    (s : Slice Std.U8) :
    chain_rules.connect hash verify coins env extra h c s ⦃ r c' =>
      let expected := (WireCodec.blockCodec.decodeAll (bytes s.val)).bind
        (coinsAfter net h.val u)
      match r with
      | .Ok true => ∃ u', expected = some u' ∧ view c' = lookup u'
      | .Ok false => expected = none
      | .Err e => Fails e ⦄ := by
  unfold chain_rules.connect codec.BoundedVec.as_slice
  step with block_decode_spec as ⟨r, hr⟩
  cases hd : WireCodec.blockCodec.decodeAll (bytes s.val) with
  | none => rw [hd] at hr; obtain ⟨e, rfl⟩ := hr; exact (WP.spec_ok _).mpr rfl
  | some b =>
  rw [hd] at hr
  obtain ⟨v, rfl, hv⟩ := hr
  simp only [Option.bind_some]
  have htx : List.Forall₂ SameTransaction b.txs.1 (alloc.vec.Vec.deref v.txs).val := by
    rw [deref_val]; exact hv.txs
  have hn : b.txs.1.length ≤ WireCodec.MAX_BLOCK_TXS := b.txs.2.2
  by_cases h0 : h = 0#u64
  · subst h0
    rw [ite_eq_left rfl]
    step with genesis_body_spec htx as ⟨g, hg⟩
    have h0 : (0#u64 : Std.U64).val = 0 := rfl
    simp only [coinsAfter, h0, ite_true]
    subst hg
    cases genesisBody b.txs.1 with
    | true => exact ⟨u, rfl, hu⟩
    | false => rfl
  · rw [ite_eq_right h0]
    have h0' : h.val ≠ 0 := by scalar_tac
    step with body_weight_spec extra htx as ⟨w, hw⟩
    simp only [coinsAfter, h0', ite_false, hx, ← hw]
    cases w with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [ite_true]
      step with connect_block_spec henv hc h hu htx hn as ⟨r, c', hr⟩
      cases r with
      | Ok _ => exact (WP.spec_ok _).mpr hr
      | Err e => cases e <;> exact (WP.spec_ok _).mpr hr

end

end RulesAeneas
