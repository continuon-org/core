import RulesAeneas.Signing
import RulesAeneas.Asert
import RulesAeneas.Timestamps
import ConsensusRules.ChainProofs

/-! The rules of a header after genesis (`block.rs`), and `U256::from_be_bytes`. -/

open Aeneas Aeneas.Std Result ControlFlow
open core_types

namespace RulesAeneas

/-! ## The two copies of the compact encoding -/

theorem expand_eq : WireCodec.expand = ConsensusRules.expand := rfl

theorem byteLenFuel_eq : ∀ f t, WireCodec.byteLenFuel f t = ConsensusRules.byteLenFuel f t
  | 0, _ => rfl
  | f + 1, t => by
    rw [WireCodec.byteLenFuel, ConsensusRules.byteLenFuel, byteLenFuel_eq f]

theorem compress_eq (t : Nat) : WireCodec.compress t = ConsensusRules.compress t := by
  unfold WireCodec.compress ConsensusRules.compress WireCodec.byteLen ConsensusRules.byteLen
  rw [byteLenFuel_eq]

theorem canonical_eq (n : Nat) : WireCodec.canonicalNBits n = ConsensusRules.canonicalNBits n := by
  unfold WireCodec.canonicalNBits ConsensusRules.canonicalNBits
  rw [compress_eq]; rfl

/-- What a canonical `n_bits` stands for is a target in range. -/
theorem canonical_range {n : Nat} (h : WireCodec.canonicalNBits n = true) :
    ConsensusRules.MIN_TARGET ≤ WireCodec.expand n ∧
      WireCodec.expand n ≤ ConsensusRules.MAX_TARGET :=
  ConsensusRules.expand_canonical_range n (by rw [← canonical_eq]; exact h)

/-! ## Reading a digest as a number -/

theorem leVal_append : ∀ a b : List (BitVec 8), leVal (a ++ b) = leVal a + 256 ^ a.length * leVal b
  | [], b => by simp [leVal]
  | x :: a, b => by
    rw [List.cons_append, leVal, leVal_append a, leVal, List.length_cons, Nat.pow_succ]; ring

theorem leVal_reverse : ∀ l : List Std.U8,
    leVal (l.map U8.bv).reverse = ConsensusRules.beNat (bytes l)
  | [] => rfl
  | b :: l => by
    have hb : (byte b).toNat = BitVec.toNat (w := 8) b.bv := byte_toNat b
    rw [List.map_cons, List.reverse_cons, leVal_append, leVal_reverse l,
      show bytes (b :: l) = byte b :: bytes l from rfl, ConsensusRules.digest_big_endian, hb,
      List.length_reverse, List.length_map, bytes_length]
    simp only [leVal]; ring

theorem u64_from_be (a : Std.Array Std.U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = ConsensusRules.beNat (bytes a.val) := by
  rw [← leVal_reverse, ← fromLEBytes_toNat]; rfl

theorem beNat_append (a b : List UInt8) : ConsensusRules.beNat (a ++ b) =
    ConsensusRules.beNat a * 256 ^ b.length + ConsensusRules.beNat b := by
  rw [ConsensusRules.beNat, List.foldl_append, ConsensusRules.beNat_foldl]; rfl

@[step]
theorem from_be_bytes_inner (b : Digest32) (i : Std.Usize) (limb : Std.Array Std.U8 8#usize)
    (hi : i.val < 4) :
    u256.U256.from_be_bytes_loop0_loop0 { start := 0#usize, «end» := 8#usize } b i limb
    ⦃ out => out.val = (b.val.drop (8 * i.val)).take 8 ⦄ := by
  have hb : b.val.length = 32 := by scalar_tac
  unfold u256.U256.from_be_bytes_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : core.ops.range.Range Std.Usize × Std.Array Std.U8 8#usize) =>
      8 - s.1.start.val)
    (inv := fun s => s.1.end = 8#usize ∧ s.1.start.val ≤ 8 ∧
      s.2.val.take s.1.start.val = (b.val.drop (8 * i.val)).take s.1.start.val)
  · rintro ⟨⟨s, e⟩, o⟩ ⟨rfl, h8, hinv⟩
    simp only at *
    have ho8 : o.val.length = 8 := by scalar_tac
    unfold u256.U256.from_be_bytes_loop0_loop0.body
    step as ⟨opt, it', ho, hend⟩
    by_cases h : s.val < 8
    · rw [ite_eq_left (by simpa using h)] at ho
      obtain ⟨rfl, hs⟩ := ho
      simp only
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨a, ha⟩
      refine ⟨hend, by omega, ?_, by omega⟩
      rw [hs, ha, Array.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega),
        List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le (Nat.le_refl _), hinv,
        List.getElem_set_self, List.getElem_drop, hi3]
      congr 3; omega
    · rw [ite_eq_right (by simpa using h)] at ho
      obtain ⟨rfl, hs⟩ := ho
      have : s.val = 8 := by omega
      rw [this, List.take_of_length_le (by omega)] at hinv
      exact (WP.spec_ok _).mpr hinv
  · exact ⟨rfl, by simp, by simp⟩

@[step]
theorem from_be_bytes_spec (b : Digest32) :
    u256.U256.from_be_bytes b ⦃ x => toNat x = ConsensusRules.beNat (bytes b.val) ⦄ := by
  have hb : b.val.length = 32 := by scalar_tac
  unfold u256.U256.from_be_bytes u256.U256.from_be_bytes_loop0
  refine WP.spec_bind (Pₘ := fun o : Std.Array Std.U64 4#usize =>
    limbs o.val = ConsensusRules.beNat (bytes b.val)) ?_ fun o ho => (WP.spec_ok _).mpr ho
  apply loop.spec_decr_nat
    (measure := fun (s : core.ops.range.Range Std.Usize × Std.Array Std.U64 4#usize) =>
      4 - s.1.start.val)
    (inv := fun s => s.1.end = 4#usize ∧ s.1.start.val ≤ 4 ∧
      limbs (s.2.val.drop (4 - s.1.start.val)) =
        ConsensusRules.beNat (bytes (b.val.take (8 * s.1.start.val))))
  · rintro ⟨⟨s, e⟩, o⟩ ⟨rfl, h4, hinv⟩
    simp only at *
    have ho4 : o.val.length = 4 := by scalar_tac
    unfold u256.U256.from_be_bytes_loop0.body
    step as ⟨opt, it', ho, hend⟩
    by_cases h : s.val < 4
    · rw [ite_eq_left (by simpa using h)] at ho
      obtain ⟨rfl, hs⟩ := ho
      simp only
      step as ⟨l, hl⟩
      simp only [lift, bind_ok]
      step as ⟨i2, hi2⟩
      step as ⟨a, ha⟩
      refine ⟨hend, by omega, ?_, by omega⟩
      have hd : (a.val.drop (4 - it'.start.val)) =
          core.num.U64.from_be_bytes l :: o.val.drop (4 - s.val) := by
        rw [ha, Array.set_val_eq, hi2, show 4 - it'.start.val = 3 - s.val by omega,
          List.drop_eq_getElem_cons (by simp; omega), List.getElem_set_self,
          List.drop_set_of_lt (by omega), show 3 - s.val + 1 = 4 - s.val by omega]
      have h8 : ((b.val.drop (8 * s.val)).take 8).length = 8 := by simp; omega
      rw [hd, limbs, hinv, u64_from_be, hl, hs, Nat.mul_add, List.take_add, bytes_append,
        beNat_append, bytes_length, h8]
      ring
    · rw [ite_eq_right (by simpa using h)] at ho
      obtain ⟨rfl, hs⟩ := ho
      have : s.val = 4 := by omega
      rw [this, List.take_of_length_le (by omega)] at hinv
      exact (WP.spec_ok _).mpr hinv
  · exact ⟨rfl, by simp, by simp [limbs, bytes, ConsensusRules.beNat]⟩

theorem pow_valid_spec (d : Digest32) (n : Std.U32) :
    block.pow_valid d n ⦃ r => r = (WireCodec.canonicalNBits n.val &&
      ConsensusRules.powValid (bytes d.val) n.val) ⦄ := by
  have hd : (bytes d.val).length = ConsensusRules.POW_DIGEST_BYTES := by
    rw [bytes_length, ConsensusRules.POW_DIGEST_BYTES]; scalar_tac
  unfold block.pow_valid
  step with expand_spec as ⟨o, ho⟩
  by_cases h : WireCodec.canonicalNBits n.val = true
  · rw [ite_eq_left h] at ho
    obtain ⟨t, rfl, ht⟩ := Option.map_eq_some_iff.mp ho
    simp only
    step as ⟨x, hx⟩
    refine WP.spec_mono (le_spec x t) fun r hr => ?_
    rw [Bool.eq_iff_iff, hr, h, hx, ht, expand_eq, ConsensusRules.powValid]
    simp [hd]
  · rw [ite_eq_right h] at ho
    obtain rfl := Option.map_eq_none_iff.mp ho
    simp [h]

theorem expected_n_bits_spec (g : Std.U32) (gt pt height : Std.U64) :
    block.expected_n_bits g gt pt height ⦃ o => o.map (·.val) =
      if height.val = 0 ∨ WireCodec.MAX_CONSENSUS_TIMESTAMP < gt.val ∨
          WireCodec.MAX_CONSENSUS_TIMESTAMP < pt.val ∨ WireCodec.canonicalNBits g.val = false then none
      else some (ConsensusRules.compress
        (ConsensusRules.expectedTarget g.val gt.val pt.val height.val)) ⦄ := by
  unfold block.expected_n_bits
  split
  · rename_i h
    rw [ite_eq_left (Or.inl (by scalar_tac))]; exact (WP.spec_ok _).mpr rfl
  rename_i h0
  step with max_timestamp_spec as ⟨m, hm⟩
  replace hm : m.val = WireCodec.MAX_CONSENSUS_TIMESTAMP := hm
  split
  · rw [ite_eq_left (Or.inr (Or.inl (by rw [← hm]; scalar_tac)))]; exact (WP.spec_ok _).mpr rfl
  split
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inl (by rw [← hm]; scalar_tac))))]
    exact (WP.spec_ok _).mpr rfl
  rename_i h1 h2
  replace h0 : height.val ≠ 0 := by scalar_tac
  replace h1 : gt.val ≤ m.val := by scalar_tac
  replace h2 : pt.val ≤ m.val := by scalar_tac
  have hm' : m.val = 2 ^ 40 := hm
  step with expand_spec as ⟨o, ho⟩
  by_cases h : WireCodec.canonicalNBits g.val = true
  · rw [ite_eq_left h] at ho
    obtain ⟨t, rfl, ht⟩ := Option.map_eq_some_iff.mp ho
    simp only
    step with UScalar.hcast_inBounds_spec as ⟨i1, hi1⟩
    step with UScalar.hcast_inBounds_spec as ⟨i2, hi2⟩
    step as ⟨d, hd⟩
    step as ⟨i3, hi3⟩
    step with next_target_spec as ⟨o1, ho1⟩
    rw [ht, ite_eq_left (canonical_range h)] at ho1
    obtain ⟨t1, rfl, ht1⟩ := Option.map_eq_some_iff.mp ho1
    simp only
    step with compress_spec as ⟨n, hn⟩
    rw [ite_eq_right (by rw [← hm]; simp [h]; omega), Option.map_some, hn, ht1, compress_eq,
      ConsensusRules.expectedTarget, expand_eq, hi3, hd, hi1, hi2]
  · rw [ite_eq_right h] at ho
    obtain rfl := Option.map_eq_none_iff.mp ho
    rw [ite_eq_left (by simp [h])]; exact (WP.spec_ok _).mpr rfl

/-! ## The whole header rule -/

theorem digest_ne_spec (a b : Digest32) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b ⦃ x => x = true ↔ a ≠ b ⦄ := by
  unfold core.array.equality.PartialEqArray.ne
  step with digest_eq_spec as ⟨x, hx⟩
  simp [← hx]

section
variable {H F : Type} {inst : HashFn H} {inst' : core.ops.function.Fn F (Slice Std.U8) Digest32}
  {h : H} {b : F} {M B : WireCodec.Bytes → WireCodec.Hash32}

@[step]
theorem check_unmined_spec (c : block.HeaderContext) {x : WireCodec.BlockHeader}
    {v : codec.BlockHeader} (hv : SameHeader x v) :
    block.check_unmined_header c v ⦃ o => o = match brokenBeforeMining c x with
      | some e => .Err e
      | none => .Ok () ⦄ := by
  have hlen : (times c.timestamps).length = c.timestamps.val.length := times_length _
  have hc := x.nBits.2
  have hk : (UScalar.cast .U64 c.timestamps.len : Std.U64).val = c.timestamps.val.length :=
    cast_usize _
  unfold block.check_unmined_header brokenBeforeMining
  -- The translation writes the rest of the function twice, once for each half of the `&&`.
  simp only [lift, bind_ok, ← ite_and]
  split
  · rw [ite_eq_left (Or.inl (by scalar_tac))]; exact (WP.spec_ok _).mpr rfl
  rename_i h0
  split
  · rename_i h1
    rw [ite_eq_left (Or.inr (by rw [hlen]; scalar_tac))]; exact (WP.spec_ok _).mpr rfl
  rename_i h1
  replace h0 : c.height.val ≠ 0 := by scalar_tac
  replace h1 : min c.height.val 11 ≤ c.timestamps.val.length := by scalar_tac
  rw [ite_eq_right (by rw [hlen]; omega)]
  step with digest_ne_spec as ⟨ne, hne⟩
  by_cases hp : x.prevHash.1 = bytes c.parent_id.val
  swap
  · rw [ite_eq_left (hne.mpr fun e => hp (by rw [← hv.prevHash, e])), ite_eq_left hp]
    exact (WP.spec_ok _).mpr rfl
  rw [ite_eq_right (mt hne.mp (not_not.mpr ((Array.eq_iff _ _).mpr (bytes_inj
    (hv.prevHash.trans hp))))), ite_eq_right (not_not.mpr hp)]
  simp only [codec.Timestamp.get, codec.NBits.get, bind_ok]
  step with timestamp_valid_spec as ⟨tv, htv⟩
  rw [hv.timestamp] at htv
  rw [← htv]
  cases tv
  · exact (WP.spec_ok _).mpr rfl
  rw [ite_eq_left rfl, ite_eq_right (by decide)]
  step as ⟨i, hi⟩
  step as ⟨p, hp'⟩
  have hpt : ConsensusRules.parentTimestamp (times c.timestamps) = p.val := by
    rw [ConsensusRules.parentTimestamp, hlen, times_getD _ _ (by omega), hp']
    congr 2; scalar_tac
  step with expected_n_bits_spec as ⟨o, ho⟩
  have hf : nBitsFollow c x.nBits.1.1 = decide (o = some v.n_bits) := by
    have hi : o = some v.n_bits ↔ o.map (·.val) = some x.nBits.1.1 := by
      rw [← hv.nBits]
      cases o with
      | none => simp
      | some y => simp only [Option.some.injEq, Option.map_some]; exact ⟨fun e => by rw [e],
          fun e => by scalar_tac⟩
    rw [nBitsFollow, hpt, ConsensusRules.nBitsValid, Bool.eq_iff_iff, decide_eq_true_iff, hi, ho]
    split
    · rename_i hbad
      simp only [Bool.and_eq_true, decide_eq_true_iff, reduceCtorEq, iff_false]
      rintro ⟨⟨h2, h3, h4⟩, h5, -⟩
      rw [h2] at hbad
      simp only [Bool.true_eq_false, or_false] at hbad
      omega
    · rename_i hgood
      simp only [not_or, Bool.not_eq_false] at hgood
      simp only [Bool.and_eq_true, decide_eq_true_iff, Option.some.injEq]
      exact ⟨fun hx => hx.2.2.symm, fun hx => ⟨⟨hgood.2.2.2, by omega, by omega⟩, by omega, hx.symm⟩⟩
  by_cases hn : o = some v.n_bits
  swap
  · rw [ite_eq_left (by rw [hf]; simpa using hn)]
    split
    · exact (WP.spec_ok _).mpr rfl
    · rw [ite_eq_right (by rintro rfl; exact hn rfl)]; exact (WP.spec_ok _).mpr rfl
  subst hn
  rw [ite_eq_right (by rw [hf]; simp)]
  simp only [ite_eq_left]
  exact (WP.spec_ok _).mpr rfl

theorem check_header_spec (hh : TaggedHash inst h M) (hb : PlainHash inst' b B)
    (c : block.HeaderContext) {x : WireCodec.BlockHeader} {v : codec.BlockHeader}
    (hv : SameHeader x v) :
    block.check_header inst inst' h b c v ⦃ o => match headerVerdict M B c x with
      | .ok work => ∃ w, o = .Ok w ∧ workOf w = work
      | .error e => o = .Err e ⦄ := by
  have hc := x.nBits.2
  have hr := canonical_range hc
  unfold block.check_header headerVerdict
  step with check_unmined_spec c hv as ⟨r, hr'⟩
  subst hr'
  cases brokenBeforeMining c x with
  | some e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | none =>
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok ()) =
    ok (.Continue ()) from rfl, bind_ok]
  simp only [codec.NBits.get, bind_ok]
  step with pow_hash_spec hh hb hv as ⟨d, hd⟩
  step with pow_valid_spec as ⟨pv, hpv⟩
  rw [hd, hv.nBits, hc, Bool.true_and] at hpv
  rw [← hpv]
  cases pv
  · exact (WP.spec_ok _).mpr rfl
  rw [ite_eq_left rfl, ite_eq_right (by decide)]
  step with expand_spec as ⟨e, he⟩
  rw [hv.nBits, ite_eq_left hc] at he
  obtain ⟨t, rfl, ht⟩ := Option.map_eq_some_iff.mp he
  simp only
  step with block_work_spec as ⟨w, hw⟩
  rw [ite_eq_right (by rw [ht]; have := hr.1; simp only [ConsensusRules.MIN_TARGET] at this; omega)] at hw
  obtain ⟨w', rfl, hw'⟩ := Option.map_eq_some_iff.mp hw
  simp only
  step with add_work_spec as ⟨s, hs⟩
  rw [hw', ht, expand_eq] at hs
  split at hs
  · rename_i hlt
    obtain ⟨s', rfl, hs'⟩ := Option.map_eq_some_iff.mp hs
    rw [ite_eq_right (by omega)]
    exact (WP.spec_ok _).mpr ⟨s', rfl, hs'⟩
  · rename_i hge
    obtain rfl := Option.map_eq_none_iff.mp hs
    rw [ite_eq_left (by omega)]
    exact (WP.spec_ok _).mpr rfl

/-! ## Genesis -/

theorem genesis_header_spec (hh : TaggedHash inst h M) (id : Digest32) {x : WireCodec.BlockHeader}
    {v : codec.BlockHeader} (hv : SameHeader x v) :
    block.genesis_header_valid inst h id v ⦃ r => r =
      decide (x.nonce = ConsensusRules.ValidBlock.zeroHash ∧
        x.prevHash = ConsensusRules.ValidBlock.zeroHash ∧ (WireCodec.blockId M x).1 = bytes id.val) ⦄ := by
  simp only [Subtype.ext_iff, ConsensusRules.ValidBlock.zeroHash]
  have hz (d : Digest32) : d = Array.repeat 32#usize 0#u8 ↔ bytes d.val = List.replicate 32 0 := by
    have e : bytes (Array.repeat 32#usize 0#u8).val = List.replicate 32 0 := by
      simp [bytes, Array.repeat, byte]
    rw [← e]
    exact ⟨fun h => by rw [h], fun h => (Array.eq_iff _ _).mpr (bytes_inj h)⟩
  unfold block.genesis_header_valid
  step with digest_eq_spec as ⟨r1, h1⟩
  rw [hz, hv.nonce] at h1
  split
  · step with digest_eq_spec as ⟨r2, h2⟩
    rw [hz, hv.prevHash] at h2
    split
    · step with block_id_spec hh hv as ⟨i, hi⟩
      refine WP.spec_mono (digest_eq_spec _ _) fun r hr => ?_
      have e : i = id ↔ (WireCodec.blockId M x).1 = bytes id.val := by
        rw [← hi]; exact ⟨fun h => by rw [h], fun h => (Array.eq_iff _ _).mpr (bytes_inj h)⟩
      rw [Bool.eq_iff_iff, hr, e]; simp_all
    · refine (WP.spec_ok _).mpr ?_; simp_all
  · refine (WP.spec_ok _).mpr ?_; simp_all

end

theorem genesis_body_spec {ts : List WireCodec.Transaction} {v : Slice codec.Transaction}
    (hs : List.Forall₂ SameTransaction ts v.val) :
    block.genesis_body_valid v ⦃ r => r = ConsensusRules.ValidBlock.genesisBody ts ⦄ := by
  have hl : ts.length = v.val.length := hs.length_eq
  unfold block.genesis_body_valid codec.Transaction.impl.base codec.Coinbase.impl.block_height
  simp only [bind_ok]
  split
  · rename_i h1
    replace h1 : v.val.length ≠ 1 := by simpa using h1
    refine (WP.spec_ok _).mpr ?_
    match ts, hl with
    | [], _ => rfl
    | [_], hl => exact absurd hl.symm h1
    | _ :: _ :: _, _ => rfl
  rename_i h1
  replace h1 : v.val.length = 1 := by simpa using h1
  step as ⟨t, ht⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hl.trans h1)
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp h1
  rw [hb] at hs
  have hab : SameTransaction a b := by simpa using hs
  have htb : t = b := by rw [ht]; simp [hb]
  subst htb
  have hbase := hab.base
  cases ha : a.base <;> cases ht' : t.base <;> rw [ha, ht'] at hbase <;>
    simp only [SameBaseTx] at hbase
  · refine (WP.spec_ok _).mpr ?_
    simp only [ConsensusRules.ValidBlock.genesisBody, ha]
    have := hbase.blockHeight
    rw [decide_eq_decide, ← this]; scalar_tac
  · refine (WP.spec_ok _).mpr ?_
    simp [ConsensusRules.ValidBlock.genesisBody, ha]

end RulesAeneas
