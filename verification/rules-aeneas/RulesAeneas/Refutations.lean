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

end RulesAeneas
