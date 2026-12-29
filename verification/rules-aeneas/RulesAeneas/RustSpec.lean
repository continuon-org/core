import RulesAeneas.Generated
import ConsensusRules.ChainSpec
import ConsensusRules.ValidBlockSpec
import MonetaryInvariants.EmissionSpec
import WireCodec.CodecSpec
import DomainMerkle.DomainMerkleSpec

/-!
What is proved about the translated Rust, and the definitions the statements need.

Read this file to know what the proofs say. `Generated.lean` is the translation of the Rust. The
imported `*Spec` files are the locked rules. Every statement starts with "the function returns
`ok`", so it also says that the Rust never panics, never overflows and always finishes. Running out
of memory is left out: a translated `Vec` can hold more than a real one.

Each `XStmt` is a condition `XFor` applied to the translated function. `Refutations.lean` shows a
wrong function that fails each `XFor`, so none of them holds for every function.
-/

-- Names from the Rust start with `core_types`, so that no new name there can change what this file says.
open Aeneas Aeneas.Std Result

namespace RulesAeneas

/-! ## Reading Rust values -/

/-- The value of little-endian 64-bit limbs. -/
def limbs : List Std.U64 → Nat
  | [] => 0
  | a :: t => a.val + 2 ^ 64 * limbs t

/-- The number a Rust `U256` stands for. -/
def toNat (x : core_types.u256.U256) : Nat := limbs x.val

/-- A Rust byte. -/
def byte (b : Std.U8) : UInt8 := UInt8.ofNat b.val

/-- Rust bytes. -/
def bytes (l : List Std.U8) : List UInt8 := l.map byte

/-! ## Emission (`emission.rs`) -/

/-- `f` always returns, and gives the locked scheduled supply. -/
def ScheduledSupplyMatchesFor (f : Std.U64 → Result Std.U64) : Prop := ∀ h,
  ∃ r, f h = ok r ∧ r.val = MonetaryInvariants.scheduledSupplyAfter h.val

def ScheduledSupplyMatchesStmt : Prop :=
  ScheduledSupplyMatchesFor core_types.emission.scheduled_supply_after

/-- `f` always returns, and gives the locked subsidy. -/
def SubsidyMatchesFor (f : Std.U64 → Result Std.U64) : Prop := ∀ h,
  ∃ r, f h = ok r ∧ r.val = MonetaryInvariants.subsidyAtHeight h.val

def SubsidyMatchesStmt : Prop := SubsidyMatchesFor core_types.emission.subsidy_at_height

/-! ## Timestamps (`timestamps.rs`) -/

/-- Rust timestamps as numbers, oldest first. -/
def times (ts : Slice Std.U64) : List Nat := ts.val.map (·.val)

/-- `f` always returns, and accepts exactly the timestamps that the locked rule accepts. -/
def TimestampValidMatchesFor (f : Slice Std.U64 → Std.U64 → Result Bool) : Prop := ∀ ts t,
  f ts t = ok (ConsensusRules.timestampValid (times ts) t.val)

def TimestampValidMatchesStmt : Prop := TimestampValidMatchesFor core_types.timestamps.timestamp_valid

/-- `f` is the locked template timestamp. It answers `None` without ancestors, and when that
timestamp is above the ceiling. -/
def TemplateTimestampMatchesFor (f : Slice Std.U64 → Std.U64 → Result (Option Std.U64)) : Prop :=
  ∀ ts clock, ∃ o, f ts clock = ok o ∧
    let t := ConsensusRules.templateTimestamp (times ts) clock.val
    o.map (·.val) =
      if times ts = [] ∨ ConsensusRules.MAX_CONSENSUS_TIMESTAMP < t then none else some t

def TemplateTimestampMatchesStmt : Prop :=
  TemplateTimestampMatchesFor core_types.timestamps.template_timestamp

/-! ## 256-bit numbers (`u256.rs`, `asert.rs`) -/

/-- `f` is division of natural numbers, and refuses only a zero divisor. -/
def DivRemMatchesFor (f : core_types.u256.U256 → core_types.u256.U256 →
    Result (Option (core_types.u256.U256 × core_types.u256.U256))) : Prop := ∀ n d, ∃ o, f n d = ok o ∧
  o.map (fun p => (toNat p.1, toNat p.2)) =
    if toNat d = 0 then none else some (toNat n / toNat d, toNat n % toNat d)

def DivRemMatchesStmt : Prop := DivRemMatchesFor core_types.u256.U256.div_rem

/-- `f` is multiplication of natural numbers. It returns the high half first. -/
def MulWideMatchesFor (f : core_types.u256.U256 → core_types.u256.U256 →
    Result (core_types.u256.U256 × core_types.u256.U256)) : Prop :=
  ∀ a b, ∃ p, f a b = ok p ∧ toNat p.1 * 2 ^ 256 + toNat p.2 = toNat a * toNat b

def MulWideMatchesStmt : Prop := MulWideMatchesFor core_types.u256.U256.mul_wide

/-- `f` is the locked difficulty adjustment. It refuses exactly the anchors outside
`[1, 2 ^ 252]`. -/
def NextTargetMatchesFor (f : core_types.u256.U256 → Std.U64 → Std.I64 →
    Result (Option core_types.u256.U256)) : Prop :=
  ∀ anchor height time, ∃ o, f anchor height time = ok o ∧
    o.map toNat =
      if ConsensusRules.MIN_TARGET ≤ toNat anchor ∧ toNat anchor ≤ ConsensusRules.MAX_TARGET then
        some (ConsensusRules.asertNextTarget (toNat anchor) height.val time.val)
      else none

def NextTargetMatchesStmt : Prop := NextTargetMatchesFor core_types.asert.asert_next_target

/-- `f` is the locked `compress`. -/
def CompressMatchesFor (f : core_types.u256.U256 → Result Std.U32) : Prop := ∀ t, ∃ n, f t = ok n ∧
  n.val = WireCodec.compress (toNat t)

def CompressMatchesStmt : Prop := CompressMatchesFor core_types.asert.compress

/-- `f` accepts exactly the canonical `n_bits`, and its target is the locked `expand`. -/
def ExpandMatchesFor (f : Std.U32 → Result (Option core_types.u256.U256)) : Prop := ∀ n, ∃ o,
  f n = ok o ∧
  o.map toNat = if WireCodec.canonicalNBits n.val then some (WireCodec.expand n.val) else none

def ExpandMatchesStmt : Prop := ExpandMatchesFor core_types.asert.expand

/-! ## Chain work (`chainwork.rs`) -/

/-- The number a Rust `ChainWork` stands for. -/
def workOf (x : core_types.chainwork.ChainWork) : Nat := limbs x.val

/-- `f` is the locked work of a target. It refuses only the target zero, whose work `2 ^ 256` does
not fit. -/
def BlockWorkMatchesFor (f : core_types.u256.U256 → Result (Option core_types.u256.U256)) : Prop := ∀ t,
  ∃ o, f t = ok o ∧
    o.map toNat = if toNat t = 0 then none else some (ConsensusRules.blockWork (toNat t))

def BlockWorkMatchesStmt : Prop := BlockWorkMatchesFor core_types.chainwork.block_work

/-- `f` is addition, and refuses only a sum that needs more than 384 bits. -/
def AddWorkMatchesFor (f : core_types.chainwork.ChainWork → core_types.u256.U256 →
    Result (Option core_types.chainwork.ChainWork)) :
    Prop := ∀ a w, ∃ o, f a w = ok o ∧
  o.map workOf =
    if workOf a + toNat w < 2 ^ 384 then some (workOf a + toNat w) else none

def AddWorkMatchesStmt : Prop := AddWorkMatchesFor core_types.chainwork.ChainWork.checked_add

/-- `f` compares as numbers. -/
def CompareWorkMatchesFor (f : core_types.chainwork.ChainWork → core_types.chainwork.ChainWork →
    Result Ordering) :
    Prop := ∀ a b, f a b = ok (compare (workOf a) (workOf b))

def CompareWorkMatchesStmt : Prop :=
  CompareWorkMatchesFor core_types.chainwork.ChainWork.Insts.CoreCmpOrd.cmp

/-- `f`, which `<` and `>` use, compares as numbers and always has an answer. -/
def PartialCompareWorkMatchesFor
    (f : core_types.chainwork.ChainWork → core_types.chainwork.ChainWork →
    Result (Option Ordering)) : Prop := ∀ a b,
  f a b = ok (some (compare (workOf a) (workOf b)))

def PartialCompareWorkMatchesStmt : Prop :=
  PartialCompareWorkMatchesFor core_types.chainwork.ChainWork.Insts.CoreCmpPartialOrdChainWork.partial_cmp

/-! ## The block header (`codec.rs`) -/

/-- The Rust reader accepts exactly when the locked decoder does. It then returns the same
value, as far as `R` can tell, and leaves the same bytes unread. -/
def Agrees {α ρ : Type} (R : α → ρ → Prop) (spec : Option (α × WireCodec.Bytes))
    (out : core.result.Result ρ core_types.codec.CodecError × core_types.codec.Reader) : Prop :=
  match spec with
  | some (a, rest) => ∃ v r, out = (.Ok v, r) ∧ R a v ∧ bytes r.rest.val = rest
  | none => ∃ e r, out = (.Err e, r)

/-- A Rust header and a header of the specification hold the same fields. -/
structure SameHeader (h : WireCodec.BlockHeader) (v : core_types.codec.BlockHeader) : Prop where
  nonce : bytes v.nonce.val = h.nonce.1
  prevHash : bytes v.prev_hash.val = h.prevHash.1
  txMerkleRoot : bytes v.tx_merkle_root.val = h.txMerkleRoot.1
  witnessCommitmentRoot : bytes v.witness_commitment_root.val = h.witnessCommitmentRoot.1
  timestamp : v.timestamp.val = h.timestamp.1.1
  nBits : v.n_bits.val = h.nBits.1.1

/-- `f` is the locked header decoder. -/
def HeaderReadMatchesFor (f : core_types.codec.Reader → Result
    (core.result.Result core_types.codec.BlockHeader core_types.codec.CodecError ×
    core_types.codec.Reader)) :
    Prop :=
  ∀ r, ∃ out, f r = ok out ∧
    Agrees SameHeader (WireCodec.headerCodec.decode (bytes r.rest.val)) out

def HeaderReadMatchesStmt : Prop :=
  HeaderReadMatchesFor core_types.codec.BlockHeader.Insts.Core_typesCodecWire.read

/-! ## The Merkle root (`merkle.rs`) -/

abbrev Digest32 := Array Std.U8 32#usize
abbrev HashFn (H : Type) := core.ops.function.Fn H (Std.U8 × Slice Std.U8) Digest32

/-- The hash argument always returns, and its result is `M` of the tag and the data. -/
def Hashes {H : Type} (inst : HashFn H) (h : H) (M : UInt8 → List UInt8 → List UInt8) : Prop :=
  ∀ t s, ∃ d, inst.call h (t, s) = ok d ∧ bytes d.val = M (byte t) (bytes s.val)

/-- Reading a leaf as bytes always returns, and `f` gives the bytes. -/
def Reads {L : Type} (inst : core.convert.AsRef L (Slice Std.U8)) (f : L → List UInt8) : Prop :=
  ∀ l, ∃ s, inst.as_ref l = ok s ∧ bytes s.val = f l

/-- `root` is the locked `root`, for every hash function and every kind of leaf that always return, with the
same answer for the same input. It answers `None` for no leaves, and for more leaves than half the address space. -/
def MerkleRootMatchesFor (root : ∀ {H L : Type}, HashFn H → core.convert.AsRef L (Slice Std.U8) →
    H → Slice L → Result (Option Digest32)) : Prop :=
  ∀ {H L : Type} (inst : HashFn H) (ref : core.convert.AsRef L (Slice Std.U8)) (h : H)
    (M : UInt8 → List UInt8 → List UInt8) (f : L → List UInt8),
    Hashes inst h M → Reads ref f → ∀ leaves : Slice L,
      ∃ o, root inst ref h leaves = ok o ∧
        if leaves.val.length = 0 ∨ 2 ^ (System.Platform.numBits - 1) < leaves.val.length then
          o = none
        else ∃ r, o = some r ∧ bytes r.val = DomainMerkle.root M (leaves.val.map f)

def MerkleRootMatchesStmt : Prop := MerkleRootMatchesFor @core_types.merkle.domain_merkle_root

/-- `f` is the locked `verify`, for every hash function that always returns. -/
def VerifyProofMatchesFor (f : ∀ {H : Type}, HashFn H → H → Slice Std.U8 → Std.U64 → Std.U64 →
    Slice Digest32 → Digest32 → Result Bool) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : UInt8 → List UInt8 → List UInt8), Hashes inst h M →
    ∀ leaf index count proof root, f inst h leaf index count proof root =
      ok (DomainMerkle.verify M (bytes leaf.val) index.val count.val
        (proof.val.map fun d => bytes d.val) (bytes root.val))

def VerifyProofMatchesStmt : Prop := VerifyProofMatchesFor @core_types.merkle.verify_domain_merkle_proof

/-! ## A whole block (`codec.rs`, `block.rs`)

What it means that a Rust value holds the same object as a value of the specification. A `u8` list
is compared as bytes, and every other list element by element. -/

structure SameSpendable (o : WireCodec.Spendable) (v : core_types.codec.Spendable) : Prop where
  amount : v.amount.val = o.amount.1.1
  lockingDigest : bytes v.locking_digest.val = o.lockingDigest.1

structure SameBurn (b : WireCodec.Burn) (v : core_types.codec.Burn) : Prop where
  amount : v.amount.val = b.amount.1.1
  payload : bytes v.payload.val = b.payload.1

def SameTxOut : WireCodec.TxOut → core_types.codec.TxOut → Prop
  | .spendable o, .Spendable v => SameSpendable o v
  | .burnData b, .BurnData v => SameBurn b v
  | _, _ => False

structure SameOutPoint (o : WireCodec.OutPoint) (v : core_types.codec.OutPoint) : Prop where
  txid : bytes v.txid.val = o.txid.1
  vout : v.vout.val = o.vout.1

structure SameTxIn (i : WireCodec.TxIn) (v : core_types.codec.TxIn) : Prop where
  prevout : SameOutPoint i.prevout v.prevout
  minAge : v.min_input_age_blocks.val = i.minAge.1

structure SameCoinbase (c : WireCodec.Coinbase) (v : core_types.codec.Coinbase) : Prop where
  blockHeight : v.block_height.val = c.blockHeight.1
  minerTag : bytes v.miner_tag.val = c.minerTag.1
  outputs : List.Forall₂ SameTxOut c.outputs.1 v.outputs.val

structure SameSpend (s : WireCodec.Spend) (v : core_types.codec.Spend) : Prop where
  minSpendHeight : v.min_spend_height.val = s.minSpendHeight.1
  inputs : List.Forall₂ SameTxIn s.inputs.1 v.inputs.val
  outputs : List.Forall₂ SameTxOut s.outputs.1 v.outputs.val

def SameBaseTx : WireCodec.BaseTx → core_types.codec.BaseTx → Prop
  | .coinbase c, .Coinbase v => SameCoinbase c v
  | .spend s, .Spend v => SameSpend s v
  | _, _ => False

def SameScheme : WireCodec.SchemeId → core_types.codec.SchemeId → Prop
  | .sha2_128s, .Sha2_128s => True
  | .shake_128s, .Shake128s => True
  | _, _ => False

structure SameWitness (w : WireCodec.InputWitness) (v : core_types.codec.InputWitness) : Prop where
  scheme : SameScheme w.scheme v.scheme
  pubkey : bytes v.pubkey.val = w.pubkey.1
  signature : bytes v.signature.val = w.signature.1

structure SameTransaction (t : WireCodec.Transaction) (v : core_types.codec.Transaction) : Prop where
  base : SameBaseTx t.base v.base
  witness : List.Forall₂ SameWitness t.witness.1 v.witness.val

structure SameBlock (b : WireCodec.Block) (v : core_types.codec.Block) : Prop where
  header : SameHeader b.header v.header
  txs : List.Forall₂ SameTransaction b.txs.1 v.txs.val

/-- `f` appends the locked encoding of the block, as long as the result fits in memory. -/
def WriteBlockMatchesFor
    (f : core_types.codec.Block → alloc.vec.Vec Std.U8 → Result (alloc.vec.Vec Std.U8)) : Prop :=
  ∀ b v out, SameBlock b v →
    out.val.length + (WireCodec.blockCodec.encode b).length ≤ Std.Usize.max →
    ∃ o, f v out = ok o ∧ bytes o.val = bytes out.val ++ WireCodec.blockCodec.encode b

def WriteBlockMatchesStmt : Prop :=
  WriteBlockMatchesFor core_types.codec.Block.Insts.Core_typesCodecWire.write

/-- The hash argument of a `codec.rs` function always returns, and its result is `M` of the tag byte
followed by the data. `M` stands for `SHA3-256`. -/
abbrev TaggedHash {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32) :
    Prop :=
  Hashes inst h fun t s => (M (t :: s)).1

/-- `f` accepts exactly the bytes, at most `W_MAX` of them, that are one locked encoding of a block
whose header commits to its transactions and witnesses, and it returns that block. -/
def ReadBlockMatchesFor (f : ∀ {H : Type}, HashFn H → H → Slice Std.U8 →
    Result (core.result.Result core_types.codec.Block core_types.block.BodyError)) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → ∀ s : Slice Std.U8, ∃ o, f inst h s = ok o ∧
      match WireCodec.blockCodec.decodeAll (bytes s.val) with
      | some b =>
        if s.val.length ≤ ConsensusRules.Weight.W_MAX ∧ b.rootsMatch M = true then
          ∃ v, o = .Ok v ∧ SameBlock b v
        else ∃ e, o = .Err e
      | none => ∃ e, o = .Err e

def ReadBlockMatchesStmt : Prop := ReadBlockMatchesFor @core_types.block.read_block

/-! ## Identifiers, commitments and what a signature covers (`codec.rs`) -/

/-- `r` returns the 32 bytes of `x`. -/
def Returns (r : Result Digest32) (x : WireCodec.Hash32) : Prop := ∃ d, r = ok d ∧ bytes d.val = x.1

def BlockIdMatchesFor
    (f : ∀ {H : Type}, HashFn H → H → core_types.codec.BlockHeader → Result Digest32) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → ∀ x v, SameHeader x v → Returns (f inst h v) (WireCodec.blockId M x)

def BlockIdMatchesStmt : Prop := BlockIdMatchesFor @core_types.codec.block_id

/-- The hash argument always returns, and its result is `B` of the data. `B` stands for `BLAKE3`. -/
def PlainHash {F : Type} (inst : core.ops.function.Fn F (Slice Std.U8) Digest32) (h : F)
    (B : WireCodec.Bytes → WireCodec.Hash32) : Prop :=
  ∀ s, ∃ d, inst.call h s = ok d ∧ bytes d.val = (B (bytes s.val)).1

def PowHashMatchesFor (f : ∀ {H F : Type}, HashFn H → core.ops.function.Fn F (Slice Std.U8) Digest32 →
    H → F → core_types.codec.BlockHeader → Result Digest32) : Prop :=
  ∀ {H F : Type} (inst : HashFn H) (inst' : core.ops.function.Fn F (Slice Std.U8) Digest32)
    (h : H) (b : F) (M B : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → PlainHash inst' b B → ∀ x v, SameHeader x v →
      Returns (f inst inst' h b v) (WireCodec.powHash M B x)

def PowHashMatchesStmt : Prop := PowHashMatchesFor @core_types.block.pow_hash

def TxidMatchesFor (f : ∀ {H : Type}, HashFn H → H → core_types.codec.BaseTx → Result Digest32) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → ∀ b v, SameBaseTx b v → Returns (f inst h v) (WireCodec.txid M b)

def TxidMatchesStmt : Prop := TxidMatchesFor @core_types.codec.txid

def WtxidMatchesFor
    (f : ∀ {H : Type}, HashFn H → H → core_types.codec.Transaction → Result Digest32) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → ∀ t v, SameTransaction t v → Returns (f inst h v) (WireCodec.wtxid M t)

def WtxidMatchesStmt : Prop := WtxidMatchesFor @core_types.codec.wtxid

/-- `f` is the locked commitment `c` for 1 to `MAX_BLOCK_TXS` identifiers, and an error for any other
number. -/
def CommitmentMatches
    (f : ∀ {H : Type}, HashFn H → H → Slice Digest32 → Result (core.result.Result Digest32
      core_types.codec.CodecError))
    (c : (WireCodec.Bytes → WireCodec.Hash32) →
      WireCodec.Vec WireCodec.Hash32 1 WireCodec.MAX_BLOCK_TXS → WireCodec.Hash32) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → ∀ (ids : List WireCodec.Hash32) (v : Slice Digest32),
      v.val.map (fun d => bytes d.val) = ids.map (·.1) → ∃ o, f inst h v = ok o ∧
        if hl : 1 ≤ ids.length ∧ ids.length ≤ WireCodec.MAX_BLOCK_TXS then
          ∃ d, o = .Ok d ∧ bytes d.val = (c M ⟨ids, hl⟩).1
        else ∃ e, o = .Err e

def TxRootMatchesFor (f : ∀ {H : Type}, HashFn H → H → Slice Digest32 →
    Result (core.result.Result Digest32 core_types.codec.CodecError)) : Prop :=
  CommitmentMatches @f WireCodec.txMerkleRoot

def TxRootMatchesStmt : Prop := TxRootMatchesFor @core_types.codec.tx_merkle_root

def WitnessRootMatchesFor (f : ∀ {H : Type}, HashFn H → H → Slice Digest32 →
    Result (core.result.Result Digest32 core_types.codec.CodecError)) : Prop :=
  CommitmentMatches @f WireCodec.witnessCommitmentRoot

def WitnessRootMatchesStmt : Prop := WitnessRootMatchesFor @core_types.codec.witness_commitment_root

def LockingDigestMatchesFor
    (f : ∀ {H : Type}, HashFn H → H → core_types.codec.SchemeId → Digest32 → Result Digest32) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → ∀ s v (k : WireCodec.FixedBytes 32) (key : Digest32), SameScheme s v →
      bytes key.val = k.1 → Returns (f inst h v key) (WireCodec.singleSigLockingDigest M s k)

def LockingDigestMatchesStmt : Prop := LockingDigestMatchesFor @core_types.codec.single_sig_locking_digest

structure SameDigests (x : WireCodec.SpendDigests) (v : core_types.codec.SpendDigests) : Prop where
  prevouts : bytes v.prevouts.val = x.prevouts.1
  amounts : bytes v.amounts.val = x.amounts.1
  lockingDigests : bytes v.locking_digests.val = x.lockingDigests.1
  inputAges : bytes v.input_ages.val = x.inputAges.1
  outputs : bytes v.outputs.val = x.outputs.1

/-- `f` gives the five locked digests of a `Spend` and the outputs that it spends, and an error if
their number is not the number of inputs. -/
def SpendDigestsMatchesFor (f : ∀ {H : Type}, HashFn H → H → core_types.codec.Spend →
    Slice core_types.codec.Spendable →
    Result (core.result.Result core_types.codec.SpendDigests core_types.codec.CodecError)) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → ∀ (s : WireCodec.Spend) (v : core_types.codec.Spend)
      (spent : List WireCodec.Spendable) (w : Slice core_types.codec.Spendable), SameSpend s v →
      List.Forall₂ SameSpendable spent w.val → ∃ o, f inst h v w = ok o ∧
        if hl : spent.length = s.inputs.1.length then
          ∃ d, o = .Ok d ∧ SameDigests (WireCodec.spendDigests M s ⟨spent, hl⟩) d
        else ∃ e, o = .Err e

def SpendDigestsMatchesStmt : Prop := SpendDigestsMatchesFor @core_types.codec.SpendDigests.compute

structure SamePreimage (x : WireCodec.SighashPreimage) (v : core_types.codec.SighashPreimage) : Prop where
  genesisId : bytes v.genesis_id.val = x.genesisId.1
  minSpendHeight : v.min_spend_height.val = x.minSpendHeight.1
  digests : SameDigests x.digests v.digests
  totalInputAtoms : v.total_input_atoms.val = x.totalInputAtoms.1
  feeAtoms : v.fee_atoms.val = x.feeAtoms.1
  inputIndex : v.input_index.val = x.inputIndex.1
  scheme : SameScheme x.scheme v.scheme

/-- `f` is the message that a signature signs, the hash of the locked preimage. -/
def SighashMatchesFor
    (f : ∀ {H : Type}, HashFn H → core_types.codec.SighashPreimage → H → Result Digest32) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → ∀ x v, SamePreimage x v →
      Returns (f inst v h) (WireCodec.hashInput M (.sighash x))

def SighashMatchesStmt : Prop := SighashMatchesFor @core_types.codec.SighashPreimage.message

/-! ## A header and the chain that it extends, and genesis (`block.rs`) -/

/-- `n_bits` is the one that the genesis header and the parent's timestamp set. The first line holds
for every chain whose headers were decoded. -/
def nBitsFollow (c : core_types.block.HeaderContext) (n : Nat) : Bool :=
  let genesis := c.genesis_timestamp.val
  let parent := ConsensusRules.parentTimestamp (times c.timestamps)
  WireCodec.canonicalNBits c.genesis_n_bits.val &&
    decide (genesis ≤ WireCodec.MAX_CONSENSUS_TIMESTAMP ∧ parent ≤ WireCodec.MAX_CONSENSUS_TIMESTAMP) &&
  ConsensusRules.nBitsValid c.genesis_n_bits.val genesis parent c.height.val n

/-- The first rule that the header `x` breaks as the next one after the chain `c`, proof of work
and chain work left out. -/
def brokenBeforeMining (c : core_types.block.HeaderContext) (x : WireCodec.BlockHeader) :
    Option core_types.block.HeaderError :=
  let ts := times c.timestamps
  if c.height.val = 0 ∨ ts.length < min c.height.val 11 then some .IncompleteContext
  else if x.prevHash.1 ≠ bytes c.parent_id.val then some .WrongParent
  else if ConsensusRules.timestampValid ts x.timestamp.1.1 = false then some .Timestamp
  else if nBitsFollow c x.nBits.1.1 = false then some .NBits
  else none

/-- `f` finds the first rule that a header breaks which is not mined yet. -/
def CheckUnminedMatchesFor (f : core_types.block.HeaderContext → core_types.codec.BlockHeader →
    Result (core.result.Result Unit core_types.block.HeaderError)) : Prop :=
  ∀ c x v, SameHeader x v → f c v = ok (match brokenBeforeMining c x with
    | some e => .Err e
    | none => .Ok ())

def CheckUnminedMatchesStmt : Prop := CheckUnminedMatchesFor core_types.block.check_unmined_header

/-- The first rule that `x` breaks, or else the chain work up to `x`. -/
def headerVerdict (M B : WireCodec.Bytes → WireCodec.Hash32) (c : core_types.block.HeaderContext)
    (x : WireCodec.BlockHeader) : Except core_types.block.HeaderError Nat :=
  let n := x.nBits.1.1
  let work := workOf c.parent_work + ConsensusRules.blockWork (ConsensusRules.expand n)
  match brokenBeforeMining c x with
  | some e => .error e
  | none =>
    if ConsensusRules.powValid (WireCodec.powHash M B x).1 n = false then .error .ProofOfWork
    else if 2 ^ 384 ≤ work then .error .WorkOverflow
    else .ok work

/-- `f` finds the first rule that a header breaks, and otherwise returns the new chain work. -/
def CheckHeaderMatchesFor (f : ∀ {H F : Type}, HashFn H →
    core.ops.function.Fn F (Slice Std.U8) Digest32 → H → F → core_types.block.HeaderContext →
    core_types.codec.BlockHeader →
    Result (core.result.Result core_types.chainwork.ChainWork core_types.block.HeaderError)) : Prop :=
  ∀ {H F : Type} (inst : HashFn H) (inst' : core.ops.function.Fn F (Slice Std.U8) Digest32)
    (h : H) (b : F) (M B : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → PlainHash inst' b B → ∀ c x v, SameHeader x v →
      ∃ o, f inst inst' h b c v = ok o ∧
        match headerVerdict M B c x with
        | .ok work => ∃ w, o = .Ok w ∧ workOf w = work
        | .error e => o = .Err e

def CheckHeaderMatchesStmt : Prop := CheckHeaderMatchesFor @core_types.block.check_header

/-- `f` accepts exactly the genesis header: a zero nonce, a zero `prev_hash` and the pinned
identifier (`validGenesis` in `ValidBlockSpec.lean`). -/
def GenesisHeaderMatchesFor (f : ∀ {H : Type}, HashFn H → H → Digest32 →
    core_types.codec.BlockHeader → Result Bool) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → ∀ id x v, SameHeader x v → f inst h id v =
      ok (decide (x.nonce = ConsensusRules.ValidBlock.zeroHash ∧
        x.prevHash = ConsensusRules.ValidBlock.zeroHash ∧ (WireCodec.blockId M x).1 = bytes id.val))

def GenesisHeaderMatchesStmt : Prop := GenesisHeaderMatchesFor @core_types.block.genesis_header_valid

/-- `f` is the locked rule for the transactions of the genesis block. -/
def GenesisBodyMatchesFor (f : Slice core_types.codec.Transaction → Result Bool) : Prop :=
  ∀ ts v, List.Forall₂ SameTransaction ts v.val → f v = ok (ConsensusRules.ValidBlock.genesisBody ts)

def GenesisBodyMatchesStmt : Prop := GenesisBodyMatchesFor core_types.block.genesis_body_valid

/-! ## The weight of a block (`weight.rs`, `block.rs`) -/

/-- The surcharge for each scheme. -/
def extraOf (e : core_types.weight.ExtraSigWeight) : ConsensusRules.Weight.SchemeId → Nat
  | .slhDsaSha2_128s => e.sha2_128s.val
  | .slhDsaShake_128s => e.shake_128s.val

/-- `f` is the locked weight rule for the transactions of a block. -/
def BodyWeightMatchesFor
    (f : core_types.weight.ExtraSigWeight → Slice core_types.codec.Transaction → Result Bool) : Prop :=
  ∀ e ts v, List.Forall₂ SameTransaction ts v.val →
    f e v = ok (ConsensusRules.Weight.weightValid (extraOf e) (ts.map ConsensusRules.ValidBlock.txMeasure))

def BodyWeightMatchesStmt : Prop := BodyWeightMatchesFor core_types.block.body_weight_valid

/-! ## Spending coins (`spend.rs`) -/

abbrev VerifyFn (V : Type) := core.ops.function.Fn V
  (core_types.codec.SchemeId × Digest32 × Digest32 × Array Std.U8 7856#usize) Bool

/-- The Rust environment: the hash and the signature check always return, and `x` has their results.
-/
structure SameEnv {H V : Type} (hash : HashFn H) (verify : VerifyFn V)
    (x : ConsensusRules.Spend.Env) (env : core_types.spend.Env H V) : Prop where
  hash : TaggedHash hash env.hash x.hash
  verify : ∀ s v (k : WireCodec.FixedBytes 32) key (m : WireCodec.Hash32) msg
    (g : WireCodec.FixedBytes WireCodec.SIGNATURE_BYTES) sig, SameScheme s v →
      bytes key.val = k.1 → bytes msg.val = m.1 → bytes sig.val = g.1 →
        verify.call env.verify (v, key, msg, sig) = ok (x.verify s k m g)
  genesisId : bytes env.genesis_id.val = x.genesisId.1

/-- The blocks that each wait stands for: none, a day, and three, six, nine and twelve months. -/
def waitBlocks : core_types.spend.Wait → Nat
  | .NoWait => 0
  | .OneDay => 720
  | .ThreeMonths => 65745
  | .SixMonths => 131490
  | .NineMonths => 197235
  | .TwelveMonths => 262980

/-- The Rust can write only the waits that the rules give to an output, and Lean any number. -/
structure SameEntry (e : ConsensusRules.Spend.UtxoEntry) (v : core_types.spend.UtxoEntry) : Prop where
  output : SameSpendable e.output v.output
  createHeight : v.create_height.val = e.createHeight
  wait : waitBlocks v.wait = e.wait

/-- The unspent outputs at each `OutPoint`. -/
abbrev View := WireCodec.OutPoint → Option ConsensusRules.Spend.UtxoEntry

/-- What the proof expects of a set of coins, which is code outside `core-types`. `view c` is what
`c` holds, and `Fails` says which errors the set can give. An operation gives such an error or does
what it should. -/
structure IsCoins {C E : Type} (coins : core_types.spend.Coins C E) (view : C → View) (Fails : E → Prop) :
    Prop where
  take : ∀ c op v, SameOutPoint op v → ∃ r c', coins.take c v = ok (r, c') ∧ match r with
    | .Ok o => Option.Rel SameEntry (view c op) o ∧
        view c' = fun x => if x = op then none else view c x
    | .Err e => Fails e
  add : ∀ c op v e w, SameOutPoint op v → SameEntry e w → ∃ r c', coins.add c v w = ok (r, c') ∧
    match r with
    | .Ok new => new = (view c op).isNone ∧
        (new = true → view c' = fun x => if x = op then some e else view c x)
    | .Err e => Fails e

/-- `f` is the locked rule for one transaction after the coinbase. It accepts exactly the valid ones
and returns the fee and the new coins. If it does not know, because the set of coins failed, it
passes the error on. Which `SpendError` it gives is not proved. -/
def ApplySpendMatchesFor (f : ∀ {H V C E : Type}, HashFn H → VerifyFn V → core_types.spend.Coins C E →
    core_types.spend.Env H V → Std.U64 → C → core_types.codec.Transaction →
    Result (core.result.Result Std.U64 (core_types.spend.Failure E) × C)) : Prop :=
  ∀ {H V C E : Type} (hash : HashFn H) (verify : VerifyFn V) (coins : core_types.spend.Coins C E)
    (view : C → View) (Fails : E → Prop) x env, SameEnv hash verify x env →
    IsCoins coins view Fails → ∀ (h : Std.U64) c u t v, view c = ConsensusRules.Spend.lookup u →
      SameTransaction t v → ∃ r c', f hash verify coins env h c v = ok (r, c') ∧
        let expected := match t.base with
          | .coinbase _ => none
          | .spend s => ConsensusRules.Spend.applySpend x h.val u s t.witness.1
        match r with
        | .Ok fee => ∃ u', expected = some (u', fee.val) ∧
            view c' = ConsensusRules.Spend.lookup u'
        | .Err (.Invalid _) => expected = none
        | .Err (.Local e) => Fails e

def ApplySpendMatchesStmt : Prop := ApplySpendMatchesFor @core_types.spend.apply_spend

/-- `f` is the locked rule for the transactions of a block, for no more of them than a decoded block
can have. -/
def ConnectBlockMatchesFor (f : ∀ {H V C E : Type}, HashFn H → VerifyFn V → core_types.spend.Coins C E →
    core_types.spend.Env H V → Std.U64 → C → Slice core_types.codec.Transaction →
    Result (core.result.Result Unit (core_types.spend.Failure E) × C)) : Prop :=
  ∀ {H V C E : Type} (hash : HashFn H) (verify : VerifyFn V) (coins : core_types.spend.Coins C E)
    (view : C → View) (Fails : E → Prop) x env, SameEnv hash verify x env →
    IsCoins coins view Fails → ∀ (h : Std.U64) c u ts v, view c = ConsensusRules.Spend.lookup u →
      List.Forall₂ SameTransaction ts v.val → ts.length ≤ WireCodec.MAX_BLOCK_TXS →
        ∃ r c', f hash verify coins env h c v = ok (r, c') ∧
          let expected := ConsensusRules.Spend.connectBlock x h.val u ts
          match r with
          | .Ok _ => ∃ u', expected = some u' ∧ view c' = ConsensusRules.Spend.lookup u'
          | .Err (.Invalid _) => expected = none
          | .Err (.Local e) => Fails e

def ConnectBlockMatchesStmt : Prop := ConnectBlockMatchesFor @core_types.spend.connect_block

/-! ## The four questions of a block store (`chain_rules.rs`)

`HeaderContext` above is what the Rust keeps of a chain. Here the rules read the earlier headers
themselves, so these statements also say that the Rust takes the right parts from them. -/

/-- `l` holds the identifier of the header `x` and the fields that later blocks need. -/
structure IsLink (M : WireCodec.Bytes → WireCodec.Hash32) (x : WireCodec.BlockHeader)
    (l : core_types.chain_rules.BlockLink) : Prop where
  id : bytes l.id.val = (WireCodec.blockId M x).1
  parent : bytes l.parent.val = x.prevHash.1
  timestamp : l.timestamp.val = x.timestamp.1.1
  nBits : l.n_bits.val = x.nBits.1.1

/-- `f` accepts exactly the blocks that `read_block` accepts, and returns the link of the header. -/
def LinkMatchesFor (f : ∀ {H : Type}, HashFn H → H → Slice Std.U8 →
    Result (Option core_types.chain_rules.BlockLink)) : Prop :=
  ∀ {H : Type} (inst : HashFn H) (h : H) (M : WireCodec.Bytes → WireCodec.Hash32),
    TaggedHash inst h M → ∀ s : Slice Std.U8, ∃ o, f inst h s = ok o ∧
      match WireCodec.blockCodec.decodeAll (bytes s.val) with
      | some b =>
        if s.val.length ≤ ConsensusRules.Weight.W_MAX ∧ b.rootsMatch M = true then
          ∃ l, o = some l ∧ IsLink M b.header l
        else o = none
      | none => o = none

def LinkMatchesStmt : Prop := LinkMatchesFor @core_types.chain_rules.link

/-- `a` describes the chain `hs`, whose genesis header comes first. The caller, code outside
`core-types`, has to give it like this. -/
structure IsChain (M : WireCodec.Bytes → WireCodec.Hash32) (hs : List WireCodec.BlockHeader)
    (a : core_types.chain_rules.Ancestors) : Prop where
  height : a.height.val = hs.length
  work : workOf a.parent_work = ConsensusRules.tipWork (hs.map ConsensusRules.ValidBlock.nBitsOf)
  genesis : ∃ g, hs.head? = some g ∧ IsLink M g a.genesis
  recent : ∃ earlier last, hs = earlier ++ last ∧ min hs.length 11 ≤ last.length ∧
    List.Forall₂ (IsLink M) last a.recent.val

/-- The header `x` may follow the chain `hs`: every rule in `ConsensusRules.ValidBlock.headerValid`
but the proof of work. -/
def headerFollows (M : WireCodec.Bytes → WireCodec.Hash32) (hs : List WireCodec.BlockHeader)
    (x : WireCodec.BlockHeader) : Bool :=
  let time := ConsensusRules.ValidBlock.timestampOf
  let nBits := ConsensusRules.ValidBlock.nBitsOf
  match hs.head?, hs.getLast? with
  | some genesis, some parent =>
    decide (x.prevHash = WireCodec.blockId M parent) &&
      ConsensusRules.timestampValid (hs.map time) (time x) &&
      ConsensusRules.nBitsValid (nBits genesis) (time genesis) (time parent) hs.length (nBits x)
  | _, _ => false

/-- `f` answers whether the header at the start of the bytes may follow the chain, proof of work left
out. -/
def UnminedHeaderMatchesFor (f : core_types.chain_rules.Ancestors → Slice Std.U8 → Result Bool) :
    Prop :=
  ∀ M hs a, IsChain M hs a → ∀ s : Slice Std.U8,
    f a s = ok (match WireCodec.headerCodec.decode (bytes s.val) with
      | some (x, _) => headerFollows M hs x
      | none => false)

def UnminedHeaderMatchesStmt : Prop :=
  UnminedHeaderMatchesFor core_types.chain_rules.unmined_header_valid

/-- The work of the chain `chain` with `x` at its end, or `none` if `x` is not valid there. Without a
chain, `x` must be the genesis header of the network, by the rules in
`ConsensusRules.ValidBlock.validGenesis`. -/
def chainWorkAfter (net : ConsensusRules.ValidBlock.Network)
    (chain : Option (List WireCodec.BlockHeader)) (x : WireCodec.BlockHeader) : Option Nat :=
  match chain with
  | none =>
    if x.nonce = ConsensusRules.ValidBlock.zeroHash ∧
      x.prevHash = ConsensusRules.ValidBlock.zeroHash ∧
      WireCodec.blockId net.env.hash x = net.env.genesisId then some 0 else none
  | some hs =>
    if ConsensusRules.ValidBlock.headerValid net hs x = true then
      some (ConsensusRules.tipWork ((hs ++ [x]).map ConsensusRules.ValidBlock.nBitsOf)) else none

/-- `f` checks the header at the start of the bytes and returns the work of the new chain. -/
def ChainWorkMatchesFor (f : ∀ {H F : Type}, HashFn H →
    core.ops.function.Fn F (Slice Std.U8) Digest32 → H → F → Digest32 →
    Option core_types.chain_rules.Ancestors → Slice Std.U8 →
    Result (Option core_types.chainwork.ChainWork)) : Prop :=
  ∀ {H F : Type} (inst : HashFn H) (inst' : core.ops.function.Fn F (Slice Std.U8) Digest32)
    (h : H) (b : F) (net : ConsensusRules.ValidBlock.Network), TaggedHash inst h net.env.hash →
    PlainHash inst' b net.blake3 → ∀ id, bytes id.val = net.env.genesisId.1 →
      ∀ chain a, Option.Rel (IsChain net.env.hash) chain a →
        ∀ s : Slice Std.U8, ∃ o, f inst inst' h b id a s = ok o ∧
          o.map workOf = match WireCodec.headerCodec.decode (bytes s.val) with
            | some (x, _) => chainWorkAfter net chain x
            | none => none

def ChainWorkMatchesStmt : Prop := ChainWorkMatchesFor @core_types.chain_rules.chain_work

/-- `f` is the locked comparison of two chains, given the work of each. -/
def OutworksMatchesFor
    (f : core_types.chainwork.ChainWork → core_types.chainwork.ChainWork → Result Bool) : Prop :=
  ∀ a b ns ms, workOf a = ConsensusRules.tipWork ns → workOf b = ConsensusRules.tipWork ms →
    f a b = ok (ConsensusRules.outworks ns ms)

def OutworksMatchesStmt : Prop := OutworksMatchesFor core_types.chain_rules.outworks

/-- The coins after the transactions of the block `b` at height `h`, or `none` if they are not valid:
the rules in `ConsensusRules.ValidBlock.validBlock` and `validGenesis` that read them, but for the two
roots in the header. The genesis block changes no coins. -/
def coinsAfter (net : ConsensusRules.ValidBlock.Network) (h : Nat) (u : ConsensusRules.Spend.Utxo)
    (b : WireCodec.Block) : Option ConsensusRules.Spend.Utxo :=
  let ts : List WireCodec.Transaction := b.txs.1
  if h = 0 then
    if ConsensusRules.ValidBlock.genesisBody ts = true then some u else none
  else if ConsensusRules.Weight.weightValid net.extraSigWeight
      (ts.map ConsensusRules.ValidBlock.txMeasure) = true then
    ConsensusRules.Spend.connectBlock net.env h u ts
  else none

/-- `f` answers whether the transactions of a block are valid, and leaves the coins that the rules
say. If it does not know, because the set of coins failed, it passes the error on. -/
def ConnectMatchesFor (f : ∀ {H V C E : Type}, HashFn H → VerifyFn V → core_types.spend.Coins C E →
    core_types.spend.Env H V → core_types.weight.ExtraSigWeight → Std.U64 → C → Slice Std.U8 →
    Result (core.result.Result Bool E × C)) : Prop :=
  ∀ {H V C E : Type} (hash : HashFn H) (verify : VerifyFn V) (coins : core_types.spend.Coins C E)
    (view : C → View) (Fails : E → Prop) (net : ConsensusRules.ValidBlock.Network) env,
    SameEnv hash verify net.env env → IsCoins coins view Fails →
      ∀ extra, net.extraSigWeight = extraOf extra →
      ∀ (h : Std.U64) c u, view c = ConsensusRules.Spend.lookup u →
      ∀ s : Slice Std.U8, ∃ r c', f hash verify coins env extra h c s = ok (r, c') ∧
        let expected := (WireCodec.blockCodec.decodeAll (bytes s.val)).bind (coinsAfter net h.val u)
        match r with
        | .Ok true => ∃ u', expected = some u' ∧ view c' = ConsensusRules.Spend.lookup u'
        | .Ok false => expected = none
        | .Err e => Fails e

def ConnectMatchesStmt : Prop := ConnectMatchesFor @core_types.chain_rules.connect

/-! ## A whole block (`ARCHITECTURE.md` §8)

A block passes `link`, `chain_work` and `connect` exactly when the locked definition of a valid block
accepts it, and then leaves the headers, the work and the coins of that definition. -/

/-- What a block store keeps when `chain` is its chain: `a` describes the headers, `h` is the height of
the next block, and `v` has the unspent outputs. Without a chain, the next block is the genesis block. -/
def IsStored (M : WireCodec.Bytes → WireCodec.Hash32)
    (chain : Option ConsensusRules.ValidBlock.ChainState)
    (a : Option core_types.chain_rules.Ancestors) (h : Std.U64) (v : View) : Prop :=
  match chain with
  | none => a = none ∧ h.val = 0 ∧ v = ConsensusRules.Spend.lookup []
  | some st => (∃ k, a = some k ∧ IsChain M st.headers k) ∧ h.val = st.headers.length ∧
      v = ConsensusRules.Spend.lookup st.utxo

/-- `connect`, together with `link` and `chain_work` of the Rust, is the locked rule for a whole block.
All three get the same bytes. If the set of coins failed, nothing is known about the block. -/
def WholeBlockMatchesFor (connect : ∀ {H V C E : Type}, HashFn H → VerifyFn V →
    core_types.spend.Coins C E → core_types.spend.Env H V → core_types.weight.ExtraSigWeight →
    Std.U64 → C → Slice Std.U8 → Result (core.result.Result Bool E × C)) : Prop :=
  ∀ {H F V C E : Type} (hash : HashFn H) (blake3 : core.ops.function.Fn F (Slice Std.U8) Digest32)
    (verify : VerifyFn V) (coins : core_types.spend.Coins C E) (view : C → View) (Fails : E → Prop)
    (net : ConsensusRules.ValidBlock.Network) env b extra, SameEnv hash verify net.env env →
    PlainHash blake3 b net.blake3 → net.extraSigWeight = extraOf extra → IsCoins coins view Fails →
      ∀ chain a h c, IsStored net.env.hash chain a h (view c) →
        ∀ s : Slice Std.U8, ∃ l w r c',
          core_types.chain_rules.link hash env.hash s = ok l ∧
          core_types.chain_rules.chain_work hash blake3 env.hash b env.genesis_id a s = ok w ∧
          connect hash verify coins env extra h c s = ok (r, c') ∧
          let expected := match chain with
            | none => ConsensusRules.ValidBlock.validGenesis net (bytes s.val)
            | some st => ConsensusRules.ValidBlock.validBlock net st (bytes s.val)
          match r, expected with
          | .Ok valid, some st =>
            (∃ k x, l = some k ∧ st.headers.getLast? = some x ∧ IsLink net.env.hash x k) ∧
              w.map workOf =
                some (ConsensusRules.tipWork (st.headers.map ConsensusRules.ValidBlock.nBitsOf)) ∧
              valid = true ∧ view c' = ConsensusRules.Spend.lookup st.utxo
          | .Ok valid, none => l = none ∨ w = none ∨ valid = false
          | .Err e, _ => Fails e

def WholeBlockMatchesStmt : Prop := WholeBlockMatchesFor @core_types.chain_rules.connect

end RulesAeneas
