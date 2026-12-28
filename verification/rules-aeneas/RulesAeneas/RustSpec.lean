import RulesAeneas.Generated
import ConsensusRules.ChainSpec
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

end RulesAeneas
