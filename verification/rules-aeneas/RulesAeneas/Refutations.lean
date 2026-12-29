import RulesAeneas.RustSpec
import RulesAeneas.Bytes
import WireCodec.CodecProofs

/-!
For each condition in `RustSpec.lean`, a wrong function that fails it. So no condition holds for
every function, and the inputs it speaks about exist: a header that must be accepted, and a hash
and leaves that meet the assumptions about them. `Axioms.lean` requires one refutation for each
statement. That one wrong function fails does not show that every other one does. For that, read the
condition: it fixes the result for every input.
-/

open Aeneas Aeneas.Std Result
open core_types

namespace RulesAeneas

private theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simpa using h

theorem scheduled_supply_refuted : ∃ f, ¬ ScheduledSupplyMatchesFor f := ⟨fun _ => ok 0#u64, fun h => by
  obtain ⟨r, hr, hv⟩ := h 1#u64
  obtain rfl := ok_inj hr
  revert hv
  decide⟩

theorem subsidy_refuted : ∃ f, ¬ SubsidyMatchesFor f := ⟨fun _ => ok 0#u64, fun h => by
  obtain ⟨r, hr, hv⟩ := h 1#u64
  obtain rfl := ok_inj hr
  revert hv
  decide⟩

/-- The number one. -/
private def one : u256.U256 := Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]

private theorem toNat_one : toNat one = 1 := by decide

theorem div_rem_refuted : ∃ f, ¬ DivRemMatchesFor f := ⟨fun _ _ => ok none, fun h => by
  obtain ⟨o, ho, hv⟩ := h one one
  obtain rfl := ok_inj ho
  simp [toNat_one] at hv⟩

/-- One times one is not `2 ^ 256 + 1`. -/
theorem mul_wide_refuted : ∃ f, ¬ MulWideMatchesFor f := ⟨fun a b => ok (a, b), fun h => by
  obtain ⟨p, hp, hv⟩ := h one one
  obtain rfl := ok_inj hp
  simp [toNat_one] at hv⟩

theorem next_target_refuted : ∃ f, ¬ NextTargetMatchesFor f := ⟨fun _ _ _ => ok none, fun h => by
  obtain ⟨o, ho, hv⟩ := h one 0#u64 0#i64
  obtain rfl := ok_inj ho
  simp [toNat_one, ConsensusRules.MIN_TARGET, ConsensusRules.MAX_TARGET] at hv⟩

theorem compress_refuted : ∃ f, ¬ CompressMatchesFor f := ⟨fun _ => ok 0#u32, fun h => by
  obtain ⟨n, hn, hv⟩ := h one
  obtain rfl := ok_inj hn
  rw [toNat_one] at hv
  revert hv
  decide⟩

/-- `0x01010000`, the shortest encoding of the target one. -/
private def nBitsOne : Std.U32 := 16842752#u32

theorem expand_refuted : ∃ f, ¬ ExpandMatchesFor f := ⟨fun _ => ok none, fun h => by
  obtain ⟨o, ho, hv⟩ := h nBitsOne
  obtain rfl := ok_inj ho
  rw [show WireCodec.canonicalNBits nBitsOne.val = true by decide] at hv
  simp at hv⟩

/-- After one block at time 0, the next one may be at time 1. -/
theorem timestamp_valid_refuted : ∃ f, ¬ TimestampValidMatchesFor f := ⟨fun _ _ => ok false, fun h => by
  have := ok_inj (h (.from [0#u64] (by scalar_tac)) 1#u64)
  revert this
  rw [times, Slice.from_val]
  decide⟩

theorem template_timestamp_refuted : ∃ f, ¬ TemplateTimestampMatchesFor f :=
  ⟨fun _ _ => ok none, fun h => by
  obtain ⟨o, ho, hv⟩ := h (.from [0#u64] (by scalar_tac)) 1#u64
  obtain rfl := ok_inj ho
  revert hv
  rw [times, Slice.from_val]
  decide⟩

theorem block_work_refuted : ∃ f, ¬ BlockWorkMatchesFor f := ⟨fun _ => ok none, fun h => by
  obtain ⟨o, ho, hv⟩ := h one
  obtain rfl := ok_inj ho
  simp [toNat_one] at hv⟩

/-- The work of no block. -/
private def noWork : chainwork.ChainWork := Array.repeat 6#usize 0#u64

private theorem workOf_noWork : workOf noWork = 0 := by decide

set_option exponentiation.threshold 384 in
theorem add_work_refuted : ∃ f, ¬ AddWorkMatchesFor f := ⟨fun _ _ => ok none, fun h => by
  obtain ⟨o, ho, hv⟩ := h noWork one
  obtain rfl := ok_inj ho
  simp [workOf_noWork, toNat_one] at hv⟩

theorem compare_work_refuted : ∃ f, ¬ CompareWorkMatchesFor f := ⟨fun _ _ => ok .lt, fun h => by
  have := ok_inj (h noWork noWork)
  simp [workOf_noWork] at this⟩

theorem partial_compare_work_refuted : ∃ f, ¬ PartialCompareWorkMatchesFor f :=
  ⟨fun _ _ => ok none, fun h => by simpa using ok_inj (h noWork noWork)⟩

private def zeroHash : WireCodec.Hash32 := ⟨List.replicate 32 0, by decide⟩

private def header : WireCodec.BlockHeader where
  nonce := zeroHash
  prevHash := zeroHash
  txMerkleRoot := zeroHash
  witnessCommitmentRoot := zeroHash
  timestamp := ⟨⟨0, by decide⟩, by decide⟩
  nBits := ⟨⟨16842752, by decide⟩, by decide⟩

private def toRust (b : UInt8) : Std.U8 := ⟨b.toBitVec⟩

private theorem bytes_toRust (l : List UInt8) : bytes (l.map toRust) = l := by
  simp only [bytes, List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun b _ => UInt8.toNat_inj.mp ?_
  rw [Function.comp, byte_toNat]
  rfl

/-- The rules accept the encoding of every header, so refusing every input is wrong. -/
private theorem must_accept (x : WireCodec.BlockHeader) :
    ¬ HeaderReadMatchesFor fun r => ok (.Err codec.CodecError.UnexpectedEnd, r) := fun h => by
  have hl := WireCodec.header_length x
  obtain ⟨out, ho, hv⟩ := h ⟨.from ((WireCodec.headerCodec.encode x).map toRust) (by
    rw [List.length_map, hl]; scalar_tac)⟩
  obtain rfl := ok_inj ho
  have hd := WireCodec.lawful_stmt.2.1.decode_encode x []
  rw [List.append_nil] at hd
  simp only [Slice.from_val, bytes_toRust] at hv
  rw [show WireCodec.headerCodec.decode _ = _ from hd] at hv
  obtain ⟨_, _, hv, -⟩ := hv
  cases hv

theorem header_read_refuted : ∃ f, ¬ HeaderReadMatchesFor f := ⟨_, must_accept header⟩

/-- The rules refuse the empty input, so accepting every input is wrong too, whatever comes back. -/
theorem header_read_must_refuse (v : codec.BlockHeader) :
    ¬ HeaderReadMatchesFor fun r => ok (.Ok v, r) := fun h => by
  obtain ⟨out, ho, hv⟩ := h ⟨Slice.new Std.U8⟩
  obtain rfl := ok_inj ho
  rw [show WireCodec.headerCodec.decode (bytes (Slice.new Std.U8).val) = none by decide] at hv
  obtain ⟨_, _, hv⟩ := hv
  cases hv

/-- One leaf and a hash that always returns zeros: the rules give this a root. -/
theorem merkle_root_refuted : ∃ f, ¬ MerkleRootMatchesFor @f := ⟨fun _ _ _ _ => ok none, fun h => by
  let zeros : Digest32 := Array.repeat 32#usize 0#u8
  obtain ⟨o, ho, hv⟩ := h (BuiltinFn (Std.U8 × Slice Std.U8) Digest32)
    ⟨fun s : Slice Std.U8 => ok s⟩ (fun _ => ok zeros) (fun _ _ => bytes zeros.val)
    (fun s => bytes s.val) (fun _ _ => ⟨zeros, rfl, rfl⟩) (fun s => ⟨s, rfl, rfl⟩)
    (.from [Slice.new Std.U8] (by scalar_tac))
  obtain rfl := ok_inj ho
  rw [Slice.from_val, ite_eq_right (by simp)] at hv
  obtain ⟨_, hv, -⟩ := hv
  cases hv⟩

private def coinbase : WireCodec.Transaction where
  base := .coinbase ⟨⟨0, by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, by decide⟩
  witness := ⟨[], by decide⟩
  countOk := by decide

/-- Block 0 with one coinbase that pays nothing. Its roots are right for a hash that always returns
zeros. -/
private def block : WireCodec.Block where
  header := header
  txs := ⟨[coinbase], by decide⟩

private theorem block_length : (WireCodec.blockCodec.encode block).length ≤ 200 := by
  refine (List.length_append ..).trans_le (Nat.add_le_add (WireCodec.header_length _).le ?_ : _ ≤ 144 + 56)
  decide

private def zeros : Digest32 := Array.repeat 32#usize 0#u8

private theorem bytes_zeros : bytes zeros.val = zeroHash.1 := by decide

private theorem block_roots : block.rootsMatch (fun _ => zeroHash) = true := by decide

/-- The rules accept the encoding of a small block whose roots match, for a hash that always returns
zeros. So refusing every input is wrong. -/
private theorem must_accept_block (b : WireCodec.Block)
    (hl : (WireCodec.blockCodec.encode b).length ≤ 200)
    (hr : b.rootsMatch (fun _ => zeroHash) = true) :
    ¬ ReadBlockMatchesFor fun _ _ _ => ok (.Err core_types.block.BodyError.TxRoot) := fun h => by
  obtain ⟨o, ho, hv⟩ := h (BuiltinFn (Std.U8 × Slice Std.U8) Digest32) (fun _ => ok zeros)
    (fun _ => zeroHash) (fun _ _ => ⟨zeros, rfl, bytes_zeros⟩)
    (.from ((WireCodec.blockCodec.encode b).map toRust) (by
      rw [List.length_map]; exact hl.trans (by scalar_tac)))
  obtain rfl := ok_inj ho
  rw [Slice.from_val, bytes_toRust, List.length_map,
    (WireCodec.bijection_stmt _ inferInstance _ _).mpr rfl] at hv
  simp only at hv
  rw [ite_eq_left ⟨hl.trans (by decide), hr⟩] at hv
  obtain ⟨_, hv, -⟩ := hv
  cases hv

theorem read_block_refuted : ∃ f, ¬ ReadBlockMatchesFor @f :=
  ⟨fun _ _ _ => ok (.Err core_types.block.BodyError.TxRoot),
  must_accept_block block block_length block_roots⟩

/-! For the hashes below, `SHA3-256` is replaced by a function that always returns ones, and the
wrong function returns zeros. -/

private def ones : Digest32 := Array.repeat 32#usize 1#u8
private def oneHash : WireCodec.Hash32 := ⟨List.replicate 32 1, by decide⟩

private theorem ones_hash : TaggedHash (BuiltinFn (Std.U8 × Slice Std.U8) Digest32)
    (fun _ => ok ones) (fun _ => oneHash) :=
  fun _ _ => ⟨ones, rfl, show bytes ones.val = oneHash.1 by decide⟩

private theorem zeros_not_ones : ¬ Returns (ok zeros) oneHash := fun ⟨_, hd, hv⟩ => by
  obtain rfl := ok_inj hd
  revert hv
  decide

private def rustHeader : codec.BlockHeader := ⟨zeros, zeros, zeros, zeros, 0#u64, nBitsOne⟩

private theorem same_header : SameHeader header rustHeader :=
  ⟨bytes_zeros, bytes_zeros, bytes_zeros, bytes_zeros, rfl, rfl⟩

private def rustCoinbase : codec.Transaction where
  base := .Coinbase ⟨0#u64, alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new codec.TxOut⟩
  witness := alloc.vec.Vec.new codec.InputWitness

private theorem same_coinbase : SameTransaction coinbase rustCoinbase :=
  ⟨⟨rfl, rfl, .nil⟩, .nil⟩

private def rustBlock : codec.Block where
  header := rustHeader
  txs := ⟨.from [rustCoinbase] (by scalar_tac)⟩

theorem write_block_refuted : ∃ f, ¬ WriteBlockMatchesFor f := ⟨fun _ out => ok out, fun h => by
  obtain ⟨o, ho, hv⟩ := h block rustBlock (alloc.vec.Vec.new Std.U8)
    ⟨same_header, .cons same_coinbase .nil⟩ (by
      rw [show (alloc.vec.Vec.new Std.U8).val.length = 0 from rfl, Nat.zero_add]
      exact block_length.trans (by scalar_tac))
  obtain rfl := ok_inj ho
  have := congrArg List.length hv
  rw [List.length_append, show WireCodec.blockCodec.encode block = WireCodec.headerCodec.encode header
    ++ _ from rfl, List.length_append, WireCodec.header_length] at this
  omega⟩

theorem verify_proof_refuted : ∃ f, ¬ VerifyProofMatchesFor @f :=
  ⟨fun _ _ _ _ _ _ _ => ok false, fun h => by
  have := ok_inj (h (BuiltinFn (Std.U8 × Slice Std.U8) Digest32) (fun _ => ok zeros)
    (fun _ _ => zeroHash.1) (fun _ _ => ⟨zeros, rfl, bytes_zeros⟩) (.from [] (by simp)) 0#u64 1#u64
    (.from [] (by simp)) zeros)
  rw [Slice.from_val, Slice.from_val, bytes_zeros] at this
  simp [DomainMerkle.verify, DomainMerkle.depth, DomainMerkle.foldProof, DomainMerkle.leafDigest] at this⟩

theorem block_id_refuted : ∃ f, ¬ BlockIdMatchesFor @f := ⟨fun _ _ _ => ok zeros, fun h =>
  zeros_not_ones (h _ _ _ ones_hash _ _ same_header)⟩

theorem pow_hash_refuted : ∃ f, ¬ PowHashMatchesFor @f := ⟨fun _ _ _ _ _ => ok zeros, fun h =>
  zeros_not_ones (h _ (BuiltinFn (Slice Std.U8) Digest32) _ (fun _ => ok ones) _ (fun _ => oneHash)
    ones_hash (fun _ => ⟨ones, rfl, show bytes ones.val = oneHash.1 by decide⟩) _ _ same_header)⟩

theorem txid_refuted : ∃ f, ¬ TxidMatchesFor @f := ⟨fun _ _ _ => ok zeros, fun h =>
  zeros_not_ones (h _ _ _ ones_hash _ _ same_coinbase.base)⟩

theorem wtxid_refuted : ∃ f, ¬ WtxidMatchesFor @f := ⟨fun _ _ _ => ok zeros, fun h =>
  zeros_not_ones (h _ _ _ ones_hash _ _ same_coinbase)⟩

private theorem must_commit {c} (h : CommitmentMatches
    (fun _ _ _ => ok (.Err codec.CodecError.CountOutOfRange)) c) : False := by
  obtain ⟨_, ho, hv⟩ := h _ _ _ ones_hash [zeroHash] (.from [zeros] (by scalar_tac))
    (by rw [Slice.from_val]; exact congrArg (fun x => [x]) bytes_zeros)
  obtain rfl := ok_inj ho
  rw [dite_eq_left ⟨by decide, by decide⟩] at hv
  obtain ⟨_, hv, -⟩ := hv
  cases hv

theorem tx_root_refuted : ∃ f, ¬ TxRootMatchesFor @f :=
  ⟨fun _ _ _ => ok (.Err codec.CodecError.CountOutOfRange),
  must_commit⟩

theorem witness_root_refuted : ∃ f, ¬ WitnessRootMatchesFor @f :=
  ⟨fun _ _ _ => ok (.Err codec.CodecError.CountOutOfRange),
  must_commit⟩

theorem locking_digest_refuted : ∃ f, ¬ LockingDigestMatchesFor @f := ⟨fun _ _ _ _ => ok zeros, fun h =>
  zeros_not_ones (h _ _ _ ones_hash .sha2_128s .Sha2_128s zeroHash zeros trivial bytes_zeros)⟩

private def output : WireCodec.Spendable := ⟨⟨⟨1000, by decide⟩, by decide⟩, zeroHash⟩
private def rustOutput : codec.Spendable := ⟨1000#u64, zeros⟩

private theorem same_output : SameSpendable output rustOutput := ⟨rfl, bytes_zeros⟩

private def spend : WireCodec.Spend where
  minSpendHeight := ⟨0, by decide⟩
  inputs := ⟨[⟨⟨zeroHash, ⟨0, by decide⟩⟩, ⟨0, by decide⟩⟩], by decide⟩
  outputs := ⟨[.spendable output], by decide⟩

private def rustSpend : codec.Spend where
  min_spend_height := 0#u64
  inputs := ⟨.from [⟨⟨zeros, 0#u32⟩, 0#u32⟩] (by scalar_tac)⟩
  outputs := ⟨.from [.Spendable rustOutput] (by scalar_tac)⟩

theorem spend_digests_refuted : ∃ f, ¬ SpendDigestsMatchesFor @f :=
  ⟨fun _ _ _ _ => ok (.Err codec.CodecError.SpentCountMismatch), fun h => by
  obtain ⟨_, ho, hv⟩ := h _ _ _ ones_hash spend rustSpend [output] (.from [rustOutput] (by scalar_tac))
    ⟨rfl, .cons ⟨⟨bytes_zeros, rfl⟩, rfl⟩ .nil, .cons same_output .nil⟩ (by rw [Slice.from_val]; exact .cons same_output .nil)
  obtain rfl := ok_inj ho
  rw [dite_eq_left (show [output].length = spend.inputs.1.length from rfl)] at hv
  obtain ⟨_, hv, -⟩ := hv
  cases hv⟩

private def digests : WireCodec.SpendDigests := ⟨zeroHash, zeroHash, zeroHash, zeroHash, zeroHash⟩
private def preimage : WireCodec.SighashPreimage :=
  ⟨zeroHash, ⟨0, by decide⟩, digests, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, .sha2_128s⟩
private def rustPreimage : codec.SighashPreimage :=
  ⟨zeros, 0#u64, ⟨zeros, zeros, zeros, zeros, zeros⟩, 0#u64, 0#u64, 0#u32, .Sha2_128s⟩

theorem sighash_refuted : ∃ f, ¬ SighashMatchesFor @f := ⟨fun _ _ _ => ok zeros, fun h =>
  zeros_not_ones (h _ _ _ ones_hash preimage rustPreimage
    ⟨bytes_zeros, rfl, ⟨bytes_zeros, bytes_zeros, bytes_zeros, bytes_zeros, bytes_zeros⟩, rfl, rfl,
      rfl, trivial⟩)⟩

/-- A chain of one block, at time 0 and with an easy difficulty (`0x20100000`). -/
private def chain : block.HeaderContext :=
  ⟨zeros, noWork, 1#u64, 0#u64, 537919488#u32, .from [0#u64] (by scalar_tac)⟩

private def next : WireCodec.BlockHeader where
  nonce := zeroHash
  prevHash := zeroHash
  txMerkleRoot := zeroHash
  witnessCommitmentRoot := zeroHash
  timestamp := ⟨⟨1, by decide⟩, by decide⟩
  nBits := ⟨⟨537919488, by decide⟩, by decide⟩

private def rustNext : codec.BlockHeader := ⟨zeros, zeros, zeros, zeros, 1#u64, 537919488#u32⟩

set_option exponentiation.threshold 384 in
/-- `next` may follow `chain` if every proof-of-work digest is zero, so refusing it is wrong. -/
private theorem next_accepted : (headerVerdict (fun _ => zeroHash) (fun _ => zeroHash) chain next
    matches .ok _) = true := by
  decide

private theorem same_next : SameHeader next rustNext :=
  ⟨bytes_zeros, bytes_zeros, bytes_zeros, bytes_zeros, rfl, rfl⟩

theorem check_unmined_refuted : ∃ f, ¬ CheckUnminedMatchesFor f :=
  ⟨fun _ _ => ok (.Err .IncompleteContext), fun h => by
  have := ok_inj (h chain next rustNext same_next)
  rw [show brokenBeforeMining chain next = none by decide] at this
  cases this⟩

theorem check_header_refuted : ∃ f, ¬ CheckHeaderMatchesFor @f :=
  ⟨fun _ _ _ _ _ _ => ok (.Err .IncompleteContext), fun h => by
  obtain ⟨_, ho, hv⟩ := h (BuiltinFn (Std.U8 × Slice Std.U8) Digest32)
    (BuiltinFn (Slice Std.U8) Digest32) (fun _ => ok zeros) (fun _ => ok zeros)
    (fun _ => zeroHash) (fun _ => zeroHash) (fun _ _ => ⟨zeros, rfl, bytes_zeros⟩)
    (fun _ => ⟨zeros, rfl, bytes_zeros⟩) chain next rustNext same_next
  obtain rfl := ok_inj ho
  have ha := next_accepted
  revert hv ha
  cases headerVerdict (fun _ => zeroHash) (fun _ => zeroHash) chain next with
  | ok w => rintro ⟨_, hv, -⟩ -; cases hv
  | error e => intro _ ha; cases ha⟩

theorem genesis_header_refuted : ∃ f, ¬ GenesisHeaderMatchesFor @f := ⟨fun _ _ _ _ => ok false, fun h => by
  have := ok_inj (h _ _ _ ones_hash ones header rustHeader same_header)
  revert this
  decide⟩

theorem genesis_body_refuted : ∃ f, ¬ GenesisBodyMatchesFor f := ⟨fun _ => ok false, fun h => by
  have := ok_inj (h [coinbase] (.from [rustCoinbase] (by scalar_tac))
    (by rw [Slice.from_val]; exact .cons same_coinbase .nil))
  revert this
  decide⟩

/-- A block without transactions is not too heavy. -/
theorem body_weight_refuted : ∃ f, ¬ BodyWeightMatchesFor f := ⟨fun _ _ => ok false, fun h => by
  have := ok_inj (h ⟨0#u64, 0#u64⟩ [] (.from [] (by simp)) (by rw [Slice.from_val]; exact .nil))
  revert this
  decide⟩

/-! ## A set of coins

It never fails and does all that `IsCoins` asks, so the statements about spending say something. -/

private abbrev Coin :=
  { p : ConsensusRules.Spend.UtxoEntry × core_types.spend.UtxoEntry // SameEntry p.1 p.2 }

private abbrev Store := WireCodec.OutPoint → Option Coin

private def viewOf (c : Store) : View := fun op => (c op).map (·.1.1)

private def outPoint (v : codec.OutPoint) : WireCodec.OutPoint :=
  ⟨⟨bytes v.txid.val, by simp [bytes]⟩, ⟨v.vout.val, by scalar_tac⟩⟩

private theorem out_point_eq {op : WireCodec.OutPoint} {v : codec.OutPoint} (h : SameOutPoint op v) :
    outPoint v = op := by
  obtain ⟨a, b⟩ := op
  obtain ⟨h1, h2⟩ := h
  rw [outPoint, WireCodec.OutPoint.mk.injEq]
  exact ⟨Subtype.ext h1, Subtype.ext h2⟩

private theorem entry_eq {e e' : ConsensusRules.Spend.UtxoEntry} {w : core_types.spend.UtxoEntry}
    (h : SameEntry e w) (h' : SameEntry e' w) : e = e' := by
  obtain ⟨⟨a, d⟩, n, b⟩ := e
  obtain ⟨⟨a', d'⟩, n', b'⟩ := e'
  have ha : a = a' := Subtype.ext (Subtype.ext (h.output.amount.symm.trans h'.output.amount))
  have hd : d = d' := Subtype.ext (h.output.lockingDigest.symm.trans h'.output.lockingDigest)
  have hn : n = n' := h.createHeight.symm.trans h'.createHeight
  have hb : b = b' := h.isCoinbase.symm.trans h'.isCoinbase
  rw [ha, hd, hn, hb]

open Classical in
private noncomputable def store : core_types.spend.Coins Store Empty where
  take c v := ok (.Ok ((c (outPoint v)).map (·.1.2)),
    fun x => if x = outPoint v then none else c x)
  add c v w := ok (.Ok (c (outPoint v)).isNone, fun x => if x = outPoint v then
    (if h : ∃ e, SameEntry e w then some ⟨(h.choose, w), h.choose_spec⟩ else none) else c x)

private theorem store_is_coins : IsCoins store viewOf fun _ => False where
  take c op v h := by
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [out_point_eq h, viewOf]
      cases c op with
      | none => exact .none
      | some p => exact .some p.2
    · rw [out_point_eq h]
      funext x
      by_cases hx : x = op <;> simp [viewOf, hx]
  add c op v e w h he := by
    refine ⟨_, _, rfl, ?_, fun _ => ?_⟩
    · rw [out_point_eq h, viewOf, Option.isNone_map]
    · rw [out_point_eq h]
      have hw : ∃ e, SameEntry e w := ⟨e, he⟩
      funext x
      by_cases hx : x = op
      · simp [viewOf, hx, dite_eq_left hw, entry_eq hw.choose_spec he]
      · simp [viewOf, hx]

/-- Every hash is zero and every signature is valid. -/
private def network : ConsensusRules.Spend.Env := ⟨fun _ => zeroHash, fun _ _ _ _ => true, zeroHash⟩

private theorem same_env : SameEnv (BuiltinFn (Std.U8 × Slice Std.U8) Digest32)
    (BuiltinFn (codec.SchemeId × Digest32 × Digest32 × Array Std.U8 7856#usize) Bool) network
    ⟨fun _ => ok zeros, fun _ => ok true, zeros⟩ :=
  ⟨fun _ _ => ⟨zeros, rfl, bytes_zeros⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, bytes_zeros⟩

/-- The output that `spend` spends. -/
private def coin : Coin :=
  ⟨(⟨output, 0, false⟩, ⟨rustOutput, 0#u64, false⟩), ⟨same_output, rfl, rfl⟩⟩

private def signature : WireCodec.InputWitness :=
  ⟨.sha2_128s, zeroHash, ⟨List.replicate 7856 0, List.length_replicate⟩⟩

private def rustSignature : codec.InputWitness :=
  ⟨.Sha2_128s, zeros, Array.repeat 7856#usize 0#u8⟩

private theorem bytes_repeat (n : Std.Usize) :
    bytes (Array.repeat n 0#u8).val = List.replicate n.val 0 := by
  rw [Array.repeat_val, bytes, List.map_replicate]; rfl

private theorem same_signature : SameWitness signature rustSignature :=
  ⟨trivial, bytes_zeros, bytes_repeat 7856#usize⟩

private def signed : WireCodec.Transaction := ⟨.spend spend, ⟨[signature], by decide⟩, by decide⟩

private def rustSigned : codec.Transaction :=
  ⟨.Spend rustSpend, ⟨.from [rustSignature] (by scalar_tac)⟩⟩

private theorem same_signed : SameTransaction signed rustSigned :=
  ⟨⟨rfl, .cons ⟨⟨bytes_zeros, rfl⟩, rfl⟩ .nil, .cons same_output .nil⟩, .cons same_signature .nil⟩

/-- `spend` with a signature moves the one coin that there is, so refusing it is wrong. -/
theorem apply_spend_refuted : ∃ f, ¬ ApplySpendMatchesFor @f :=
  ⟨fun _ _ _ _ _ c _ => ok (.Err (.Invalid .MissingInput), c), fun h => by
  obtain ⟨r, c, ho, hv⟩ := h _ _ store viewOf _ _ _ same_env store_is_coins 1#u64
    (fun x => if x = ⟨zeroHash, ⟨0, by decide⟩⟩ then some coin else none)
    [(⟨zeroHash, ⟨0, by decide⟩⟩, coin.1.1)] signed rustSigned
    (by
      funext x
      by_cases hx : x = ⟨zeroHash, ⟨0, by decide⟩⟩
      · simp [viewOf, ConsensusRules.Spend.lookup, hx]
      · simp [viewOf, ConsensusRules.Spend.lookup, hx, Ne.symm hx]) same_signed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ho)
  revert hv
  decide⟩

/-- A block with nothing but an empty coinbase of the right height is valid. -/
theorem connect_block_refuted : ∃ f, ¬ ConnectBlockMatchesFor @f :=
  ⟨fun _ _ _ _ _ c _ => ok (.Err (.Invalid .MissingCoinbase), c), fun h => by
  obtain ⟨r, c, ho, hv⟩ := h _ _ store viewOf _ _ _ same_env store_is_coins 1#u64 (fun _ => none) []
    [⟨.coinbase ⟨⟨1, by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, by decide⟩, ⟨[], by decide⟩,
      by decide⟩]
    (.from [⟨.Coinbase ⟨1#u64, alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new codec.TxOut⟩,
      alloc.vec.Vec.new codec.InputWitness⟩] (by scalar_tac)) rfl
    (by rw [Slice.from_val]; exact .cons ⟨⟨rfl, rfl, .nil⟩, .nil⟩ .nil) (by decide)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ho)
  revert hv
  decide⟩

/-! ## The four questions of a block store -/

private def blockBytes : Slice Std.U8 :=
  .from ((WireCodec.blockCodec.encode block).map toRust) (by
    rw [List.length_map]; exact block_length.trans (by scalar_tac))

private theorem decode_block : WireCodec.blockCodec.decodeAll (bytes blockBytes.val) = some block := by
  rw [blockBytes, Slice.from_val, bytes_toRust]
  exact (WireCodec.bijection_stmt _ inferInstance _ _).mpr rfl

private theorem must_link (b : WireCodec.Block)
    (hl : (WireCodec.blockCodec.encode b).length ≤ 200)
    (hr : b.rootsMatch (fun _ => zeroHash) = true) : ¬ LinkMatchesFor fun _ _ _ => ok none := fun h => by
  obtain ⟨o, ho, hv⟩ := h (BuiltinFn (Std.U8 × Slice Std.U8) Digest32) (fun _ => ok zeros)
    (fun _ => zeroHash) (fun _ _ => ⟨zeros, rfl, bytes_zeros⟩)
    (.from ((WireCodec.blockCodec.encode b).map toRust) (by
      rw [List.length_map]; exact hl.trans (by scalar_tac)))
  obtain rfl := ok_inj ho
  rw [Slice.from_val, bytes_toRust, List.length_map,
    (WireCodec.bijection_stmt _ inferInstance _ _).mpr rfl] at hv
  simp only at hv
  rw [ite_eq_left ⟨hl.trans (by decide), hr⟩] at hv
  obtain ⟨_, hv, -⟩ := hv
  cases hv

theorem link_refuted : ∃ f, ¬ LinkMatchesFor @f :=
  ⟨fun _ _ _ => ok none, must_link block block_length block_roots⟩

private def nextBytes : Slice Std.U8 :=
  .from ((WireCodec.headerCodec.encode next).map toRust) (by
    rw [List.length_map, WireCodec.header_length]; scalar_tac)

private theorem decode_next :
    WireCodec.headerCodec.decode (bytes nextBytes.val) = some (next, []) := by
  rw [nextBytes, Slice.from_val, bytes_toRust]
  have := WireCodec.lawful_stmt.2.1.decode_encode next []
  rwa [List.append_nil] at this

/-- The first block of the chain that `next` extends, at time 0. -/
private def first : WireCodec.BlockHeader := { next with timestamp := ⟨⟨0, by decide⟩, by decide⟩ }

private def firstLink : chain_rules.BlockLink := ⟨zeros, zeros, 0#u64, 537919488#u32⟩

private theorem is_link : IsLink (fun _ => zeroHash) first firstLink :=
  ⟨bytes_zeros, bytes_zeros, rfl, rfl⟩

private def ancestors : chain_rules.Ancestors :=
  ⟨1#u64, noWork, firstLink, .from [firstLink] (by scalar_tac)⟩

private theorem is_chain : IsChain (fun _ => zeroHash) [first] ancestors where
  height := rfl
  work := workOf_noWork
  genesis := ⟨first, rfl, is_link⟩
  recent := ⟨[], [first], rfl, by decide, by
    rw [ancestors, Slice.from_val]; exact .cons is_link .nil⟩

theorem unmined_header_refuted : ∃ f, ¬ UnminedHeaderMatchesFor f := ⟨fun _ _ => ok false, fun h => by
  have := ok_inj (h _ _ _ is_chain nextBytes)
  rw [decode_next] at this
  revert this
  decide⟩

/-- Every hash is zero and every signature is valid. -/
private def wholeNetwork : ConsensusRules.ValidBlock.Network :=
  ⟨network, fun _ => zeroHash, extraOf ⟨0#u64, 0#u64⟩⟩

theorem chain_work_refuted : ∃ f, ¬ ChainWorkMatchesFor @f := ⟨fun _ _ _ _ _ _ _ => ok none, fun h => by
  obtain ⟨o, ho, hv⟩ := h (BuiltinFn (Std.U8 × Slice Std.U8) Digest32)
    (BuiltinFn (Slice Std.U8) Digest32) (fun _ => ok zeros) (fun _ => ok zeros)
    wholeNetwork (fun _ _ => ⟨zeros, rfl, bytes_zeros⟩)
    (fun _ => ⟨zeros, rfl, bytes_zeros⟩) zeros bytes_zeros (some [first]) (some ancestors) (.some is_chain)
    nextBytes
  obtain rfl := ok_inj ho
  rw [decode_next] at hv
  have ha : (chainWorkAfter wholeNetwork (some [first]) next).isSome = true := by decide
  simp only at hv
  rw [← hv] at ha
  cases ha⟩

/-- A chain is not better than one with the same work. -/
theorem outworks_refuted : ∃ f, ¬ OutworksMatchesFor f := ⟨fun _ _ => ok true, fun h => by
  have := ok_inj (h noWork noWork [] [] workOf_noWork workOf_noWork)
  revert this
  decide⟩

/-- The first block takes no coins and is valid. -/
theorem connect_refuted : ∃ f, ¬ ConnectMatchesFor @f := ⟨fun _ _ _ _ _ _ c _ => ok (.Ok false, c), fun h => by
  obtain ⟨r, c, ho, hv⟩ := h _ _ store viewOf _ wholeNetwork _ same_env store_is_coins ⟨0#u64, 0#u64⟩ rfl 0#u64
    (fun _ => none) [] rfl blockBytes
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ho)
  rw [decode_block] at hv
  revert hv
  decide⟩

/-- The same block is a valid genesis block, so the three checks together must accept it. -/
theorem whole_block_refuted : ∃ f, ¬ WholeBlockMatchesFor @f :=
  ⟨fun _ _ _ _ _ _ c _ => ok (.Ok false, c), fun h => by
  obtain ⟨l, w, r, c, -, -, ho, hv⟩ := h (BuiltinFn (Std.U8 × Slice Std.U8) Digest32)
    (BuiltinFn (Slice Std.U8) Digest32) _ store viewOf _ wholeNetwork _ (fun _ => ok zeros)
    ⟨0#u64, 0#u64⟩ same_env (fun _ => ⟨zeros, rfl, bytes_zeros⟩) rfl store_is_coins none none 0#u64
    (fun _ => none) ⟨rfl, rfl, rfl⟩ blockBytes
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ho)
  have hg : (ConsensusRules.ValidBlock.validGenesis wholeNetwork (bytes blockBytes.val)).isSome =
      true := by
    rw [ConsensusRules.ValidBlock.validGenesis, decode_block]
    decide
  simp only at hv
  cases hs : ConsensusRules.ValidBlock.validGenesis wholeNetwork (bytes blockBytes.val) with
  | none => rw [hs] at hg; cases hg
  | some st => rw [hs] at hv; cases hv.2.2.1⟩

end RulesAeneas
