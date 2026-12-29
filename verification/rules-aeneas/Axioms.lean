import LeanExport.Basic

/-!
What the proofs have to show. This file reads the compiled statements in `RulesAeneas/RustSpec.lean` with
`importModules`, checks that they are about the right functions, and writes a challenge: the theorems in the list
of claims below, without their proofs. `check.sh` then lets `lake comparator` judge the proofs against it. Nothing
here loads a proof file, because such a file can run code while it is built and so change any compiled file.

This file and `RulesAeneas/RustSpec.lean` are G1-locked, so a statement cannot be weakened, or left
out of this list, without a maintainer's approval.
-/

open Lean

structure Claim where
  /-- The theorem that proves `stmt`. -/
  thm : Name
  /-- The statement: a condition from `RustSpec.lean` applied to `rust`. -/
  stmt : Name
  /-- The translated Rust function. -/
  rust : Name
  /-- Its path in the Rust. `check.sh` gives it to Charon as a place to start from. -/
  path : String
  /-- The theorem that some function fails the condition. -/
  refutation : Name

/-- Every statement in `RustSpec.lean`. -/
def claims : List Claim := [
  ⟨`RulesAeneas.scheduled_supply_matches, `RulesAeneas.ScheduledSupplyMatchesStmt,
    `core_types.emission.scheduled_supply_after,
    "core_types::emission::scheduled_supply_after",
    `RulesAeneas.scheduled_supply_refuted⟩,
  ⟨`RulesAeneas.subsidy_matches, `RulesAeneas.SubsidyMatchesStmt,
    `core_types.emission.subsidy_at_height,
    "core_types::emission::subsidy_at_height",
    `RulesAeneas.subsidy_refuted⟩,
  ⟨`RulesAeneas.div_rem_matches, `RulesAeneas.DivRemMatchesStmt,
    `core_types.u256.U256.div_rem,
    "core_types::u256::{core_types::u256::U256}::div_rem",
    `RulesAeneas.div_rem_refuted⟩,
  ⟨`RulesAeneas.mul_wide_matches, `RulesAeneas.MulWideMatchesStmt,
    `core_types.u256.U256.mul_wide,
    "core_types::u256::{core_types::u256::U256}::mul_wide",
    `RulesAeneas.mul_wide_refuted⟩,
  ⟨`RulesAeneas.next_target_matches, `RulesAeneas.NextTargetMatchesStmt,
    `core_types.asert.asert_next_target,
    "core_types::asert::asert_next_target",
    `RulesAeneas.next_target_refuted⟩,
  ⟨`RulesAeneas.compress_matches, `RulesAeneas.CompressMatchesStmt,
    `core_types.asert.compress,
    "core_types::asert::compress",
    `RulesAeneas.compress_refuted⟩,
  ⟨`RulesAeneas.expand_matches, `RulesAeneas.ExpandMatchesStmt,
    `core_types.asert.expand,
    "core_types::asert::expand",
    `RulesAeneas.expand_refuted⟩,
  ⟨`RulesAeneas.timestamp_valid_matches, `RulesAeneas.TimestampValidMatchesStmt,
    `core_types.timestamps.timestamp_valid,
    "core_types::timestamps::timestamp_valid",
    `RulesAeneas.timestamp_valid_refuted⟩,
  ⟨`RulesAeneas.template_timestamp_matches, `RulesAeneas.TemplateTimestampMatchesStmt,
    `core_types.timestamps.template_timestamp,
    "core_types::timestamps::template_timestamp",
    `RulesAeneas.template_timestamp_refuted⟩,
  ⟨`RulesAeneas.block_work_matches, `RulesAeneas.BlockWorkMatchesStmt,
    `core_types.chainwork.block_work,
    "core_types::chainwork::block_work",
    `RulesAeneas.block_work_refuted⟩,
  ⟨`RulesAeneas.add_work_matches, `RulesAeneas.AddWorkMatchesStmt,
    `core_types.chainwork.ChainWork.checked_add,
    "core_types::chainwork::{core_types::chainwork::ChainWork}::checked_add",
    `RulesAeneas.add_work_refuted⟩,
  ⟨`RulesAeneas.compare_work_matches, `RulesAeneas.CompareWorkMatchesStmt,
    `core_types.chainwork.ChainWork.Insts.CoreCmpOrd.cmp,
    "core_types::chainwork::{impl core::cmp::Ord for core_types::chainwork::ChainWork}::cmp",
    `RulesAeneas.compare_work_refuted⟩,
  ⟨`RulesAeneas.partial_compare_work_matches, `RulesAeneas.PartialCompareWorkMatchesStmt,
    `core_types.chainwork.ChainWork.Insts.CoreCmpPartialOrdChainWork.partial_cmp,
    "core_types::chainwork::{impl core::cmp::PartialOrd<core_types::chainwork::ChainWork> for core_types::chainwork::ChainWork}::partial_cmp",
    `RulesAeneas.partial_compare_work_refuted⟩,
  ⟨`RulesAeneas.header_read_matches, `RulesAeneas.HeaderReadMatchesStmt,
    `core_types.codec.BlockHeader.Insts.Core_typesCodecWire.read,
    "core_types::codec::{impl core_types::codec::Wire for core_types::codec::BlockHeader}::read",
    `RulesAeneas.header_read_refuted⟩,
  ⟨`RulesAeneas.merkle_root_matches, `RulesAeneas.MerkleRootMatchesStmt,
    `core_types.merkle.domain_merkle_root,
    "core_types::merkle::domain_merkle_root",
    `RulesAeneas.merkle_root_refuted⟩,
  ⟨`RulesAeneas.read_block_matches, `RulesAeneas.ReadBlockMatchesStmt,
    `core_types.block.read_block,
    "core_types::block::read_block",
    `RulesAeneas.read_block_refuted⟩,
  ⟨`RulesAeneas.write_block_matches, `RulesAeneas.WriteBlockMatchesStmt,
    `core_types.codec.Block.Insts.Core_typesCodecWire.write,
    "core_types::codec::{impl core_types::codec::Wire for core_types::codec::Block}::write",
    `RulesAeneas.write_block_refuted⟩,
  ⟨`RulesAeneas.verify_proof_matches, `RulesAeneas.VerifyProofMatchesStmt,
    `core_types.merkle.verify_domain_merkle_proof,
    "core_types::merkle::verify_domain_merkle_proof",
    `RulesAeneas.verify_proof_refuted⟩,
  ⟨`RulesAeneas.block_id_matches, `RulesAeneas.BlockIdMatchesStmt,
    `core_types.codec.block_id,
    "core_types::codec::block_id",
    `RulesAeneas.block_id_refuted⟩,
  ⟨`RulesAeneas.pow_hash_matches, `RulesAeneas.PowHashMatchesStmt,
    `core_types.block.pow_hash,
    "core_types::block::pow_hash",
    `RulesAeneas.pow_hash_refuted⟩,
  ⟨`RulesAeneas.txid_matches, `RulesAeneas.TxidMatchesStmt,
    `core_types.codec.txid,
    "core_types::codec::txid",
    `RulesAeneas.txid_refuted⟩,
  ⟨`RulesAeneas.wtxid_matches, `RulesAeneas.WtxidMatchesStmt,
    `core_types.codec.wtxid,
    "core_types::codec::wtxid",
    `RulesAeneas.wtxid_refuted⟩,
  ⟨`RulesAeneas.tx_root_matches, `RulesAeneas.TxRootMatchesStmt,
    `core_types.codec.tx_merkle_root,
    "core_types::codec::tx_merkle_root",
    `RulesAeneas.tx_root_refuted⟩,
  ⟨`RulesAeneas.witness_root_matches, `RulesAeneas.WitnessRootMatchesStmt,
    `core_types.codec.witness_commitment_root,
    "core_types::codec::witness_commitment_root",
    `RulesAeneas.witness_root_refuted⟩,
  ⟨`RulesAeneas.locking_digest_matches, `RulesAeneas.LockingDigestMatchesStmt,
    `core_types.codec.single_sig_locking_digest,
    "core_types::codec::single_sig_locking_digest",
    `RulesAeneas.locking_digest_refuted⟩,
  ⟨`RulesAeneas.spend_digests_matches, `RulesAeneas.SpendDigestsMatchesStmt,
    `core_types.codec.SpendDigests.compute,
    "core_types::codec::{core_types::codec::SpendDigests}::compute",
    `RulesAeneas.spend_digests_refuted⟩,
  ⟨`RulesAeneas.sighash_matches, `RulesAeneas.SighashMatchesStmt,
    `core_types.codec.SighashPreimage.message,
    "core_types::codec::{core_types::codec::SighashPreimage}::message",
    `RulesAeneas.sighash_refuted⟩,
  ⟨`RulesAeneas.check_unmined_matches, `RulesAeneas.CheckUnminedMatchesStmt,
    `core_types.block.check_unmined_header, "core_types::block::check_unmined_header",
    `RulesAeneas.check_unmined_refuted⟩,
  ⟨`RulesAeneas.check_header_matches, `RulesAeneas.CheckHeaderMatchesStmt,
    `core_types.block.check_header, "core_types::block::check_header",
    `RulesAeneas.check_header_refuted⟩,
  ⟨`RulesAeneas.genesis_header_matches, `RulesAeneas.GenesisHeaderMatchesStmt,
    `core_types.block.genesis_header_valid, "core_types::block::genesis_header_valid",
    `RulesAeneas.genesis_header_refuted⟩,
  ⟨`RulesAeneas.genesis_body_matches, `RulesAeneas.GenesisBodyMatchesStmt,
    `core_types.block.genesis_body_valid, "core_types::block::genesis_body_valid",
    `RulesAeneas.genesis_body_refuted⟩,
  ⟨`RulesAeneas.body_weight_matches, `RulesAeneas.BodyWeightMatchesStmt,
    `core_types.block.body_weight_valid, "core_types::block::body_weight_valid",
    `RulesAeneas.body_weight_refuted⟩,
  ⟨`RulesAeneas.apply_spend_matches, `RulesAeneas.ApplySpendMatchesStmt,
    `core_types.spend.apply_spend, "core_types::spend::apply_spend",
    `RulesAeneas.apply_spend_refuted⟩,
  ⟨`RulesAeneas.connect_block_matches, `RulesAeneas.ConnectBlockMatchesStmt,
    `core_types.spend.connect_block, "core_types::spend::connect_block",
    `RulesAeneas.connect_block_refuted⟩,
  ⟨`RulesAeneas.link_matches, `RulesAeneas.LinkMatchesStmt,
    `core_types.chain_rules.link, "core_types::chain_rules::link",
    `RulesAeneas.link_refuted⟩,
  ⟨`RulesAeneas.chain_work_matches, `RulesAeneas.ChainWorkMatchesStmt,
    `core_types.chain_rules.chain_work, "core_types::chain_rules::chain_work",
    `RulesAeneas.chain_work_refuted⟩,
  ⟨`RulesAeneas.connect_matches, `RulesAeneas.ConnectMatchesStmt,
    `core_types.chain_rules.connect, "core_types::chain_rules::connect",
    `RulesAeneas.connect_refuted⟩,
  ⟨`RulesAeneas.whole_block_matches, `RulesAeneas.WholeBlockMatchesStmt,
    `core_types.chain_rules.connect, "core_types::chain_rules::connect",
    `RulesAeneas.whole_block_refuted⟩,
  ⟨`RulesAeneas.outworks_matches, `RulesAeneas.OutworksMatchesStmt,
    `core_types.chain_rules.outworks, "core_types::chain_rules::outworks",
    `RulesAeneas.outworks_refuted⟩,
  ⟨`RulesAeneas.unmined_header_matches, `RulesAeneas.UnminedHeaderMatchesStmt,
    `core_types.chain_rules.unmined_header_valid, "core_types::chain_rules::unmined_header_valid",
    `RulesAeneas.unmined_header_refuted⟩]

/-- All definitions of Aeneas that `Generated.lean` may use, without `Aeneas.Std` in front. Aeneas wrote them
by hand, so the proofs trust that each does the same as the part of Rust that it stands for, such as
`core.slice.Slice.split_at`. That is not true for all that Aeneas has, so these two are not here:
`alloc.vec.from_elem`, for `vec![x; n]`, clones `x` once more than Rust does, and `instHModIScalarResult`, for `%` on
signed numbers, gives 0 for `i128::MIN % -1`, where Rust panics. Before you add one, compare it with the Rust in the
standard library. -/
def models : List Name := [
  `Array.Insts.CoreConvertAsRefSlice, `Array._sizeOf_inst, `Array.empty, `Array.index_mut_usize,
  `Array.index_usize, `Array.make, `Array.repeat, `Array.to_slice, `Array.to_slice_mut, `Array.update,
  `HNeg.hNeg, `I128, `I128.ofInt, `I32.ofInt, `I64, `IScalar.hcast, `IScalarDecidableLE, `Isize, `Isize.ofInt,
  `Result, `Result.ok, `SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
  `Slice._sizeOf_inst, `Slice.index_usize, `Slice.len, `U128, `U128.checked_sub, `U128.ofNat, `U16, `U32,
  `U32.ofNat, `U64, `U64.checked_add, `U64.checked_mul, `U64.checked_sub, `U64.ofNat, `U8, `U8.ofNat,
  `UScalar._sizeOf_inst, `UScalar.casesOn, `UScalar.cast, `UScalar.decLt, `UScalar.hcast, `UScalarDecidableLE,
  `UScalarTy.numBits, `Usize, `Usize.ofNat, `alloc.slice.Slice.to_vec, `alloc.vec.CloneVec.clone,
  `alloc.vec.Vec._sizeOf_inst, `alloc.vec.Vec.deref, `alloc.vec.Vec.extend_from_slice, `alloc.vec.Vec.index,
  `alloc.vec.Vec.len, `alloc.vec.Vec.new, `alloc.vec.Vec.push, `alloc.vec.Vec.resize, `bind,
  `core.array.Array.index, `core.array.Array.index_mut, `core.array.equality.PartialEqArray.eq,
  `core.array.equality.PartialEqArray.ne, `core.clone.CloneArray, `core.clone.CloneU8,
  `core.cmp.Ord.clamp.default, `core.cmp.Ord.clamp.trait_default, `core.cmp.Ord.max.default,
  `core.cmp.Ord.min.default, `core.cmp.PartialEq.ne.default, `core.cmp.PartialEqU64, `core.cmp.PartialEqU8,
  `core.cmp.PartialOrd.ge.default, `core.cmp.PartialOrd.ge.trait_default, `core.cmp.PartialOrd.gt,
  `core.cmp.PartialOrd.gt.default, `core.cmp.PartialOrd.gt.trait_default, `core.cmp.PartialOrd.le,
  `core.cmp.PartialOrd.le.default, `core.cmp.PartialOrd.le.trait_default, `core.cmp.PartialOrd.lt,
  `core.cmp.PartialOrd.lt.default, `core.cmp.PartialOrd.lt.trait_default, `core.cmp.impls.OrdI128.min,
  `core.cmp.impls.OrdU64.cmp, `core.cmp.impls.OrdU64.max, `core.cmp.impls.OrdUsize.min,
  `core.cmp.impls.PartialOrdShared.gt, `core.convert.AsRef.as_ref, `core.convert.FromSame,
  `core.convert.num.FromI128I64.from, `core.convert.num.FromU64U16.from, `core.convert.num.FromU64U32.from,
  `core.convert.num.FromU64U8.from, `core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
  `core.iter.range.IteratorRange.next, `core.iter.range.StepU64, `core.iter.range.StepUsize,
  `core.iter.traits.iterator.Iterator.rev.trait_default, `core.iter.traits.iterator.IteratorRange,
  `core.marker.CopyU8, `core.num.U16.from_le_bytes, `core.num.U32.from_be_bytes, `core.num.U32.from_le_bytes,
  `core.num.U32.to_le_bytes, `core.num.U64.MAX, `core.num.U64.from_be_bytes, `core.num.U64.from_le_bytes,
  `core.num.U64.leading_zeros, `core.num.U64.to_be_bytes, `core.num.U64.to_le_bytes, `core.num.Usize.BITS,
  `core.ops.control_flow.ControlFlow.casesOn, `core.ops.function.Fn.call, `core.ops.index.IndexMutSlice,
  `core.ops.index.IndexSlice, `core.ops.range.Range.Insts.DoubleEndedIterator, `core.option.Option.map,
  `core.option.Option.ok_or, `core.result.Result.Insts.CoreOpsTry.branch,
  `core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, `core.result.Result.casesOn,
  `core.result.Result.is_ok, `core.result.Result.map, `core.slice.Slice.chunks_exact,
  `core.slice.Slice.copy_from_slice, `core.slice.Slice.is_empty, `core.slice.Slice.split_at,
  `core.slice.cmp.PartialEqSlice.eq, `core.slice.index.Slice.index,
  `core.slice.index.SliceIndexRangeFromUsizeSlice, `core.slice.index.SliceIndexRangeToUsizeSlice,
  `core.slice.index.SliceIndexRangeUsizeSlice, `core.slice.index.SliceIndexUsizeSlice,
  `core.slice.iter.IteratorChunksExact.next, `core.slice.iter.IteratorSliceIter.next, `instBEqUScalar_1,
  `instDecidableEqUScalar_1, `instHAddIScalarResult, `instHAddUScalarResult, `instHAndUScalar,
  `instHDivUScalarResult, `instHModUScalarResult, `instHMulIScalarResult, `instHMulUScalarResult,
  `instHNegIScalarResult, `instHShiftLeftUScalarIScalarResult, `instHShiftLeftUScalarResult,
  `instHShiftRightUScalarIScalarResult, `instHShiftRightUScalarResult, `instHSubIScalarResult,
  `instHSubUScalarResult, `instLEIScalar, `instLEUScalar, `instLTUScalar, `instMonadResult, `lift, `loop,
  `uncurry]

def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Checks that `Generated.lean` uses only the definitions in `models`, and those that come with Lean. -/
def checkModels (env : Environment) : List String := Id.run do
  let mut found : NameSet := {}
  for (n, info) in env.constants.map₁.toList do
    if moduleOf? env n != some `RulesAeneas.Generated || info matches .thmInfo _ then continue
    for used in info.getUsedConstantsAsSet do
      let some module := moduleOf? env used | continue
      if module == `RulesAeneas.Generated || module.getRoot == `Init then continue
      if (env.find? used).any fun i => i matches .defnInfo _ || i matches .opaqueInfo _ || i matches .axiomInfo _ then
        found := found.insert used
  return found.toList.filter (fun n => !models.any (`Aeneas.Std ++ · == n))
    |>.map (s!"{·} is not in the list of models")

/-- `P` and `c`, when the expression is the constant `P` applied to the one argument `c`. -/
def app? : Expr → Option (Name × Expr)
  | .app (.const p _) c => some (p, c)
  | _ => none

/-- Checks one claim, and gives the theorems for it. `started` has the name in Lean and the path of each function
that Charon found when it looked up the paths in `check.sh`. -/
def checkClaim (env : Environment) (started : Array String) (c : Claim) : IO (List String × List (Name × Expr)) := do
  let mut errors : List String := []
  -- Two functions in the Rust can have the same name in Lean, such as `emission::f` and a method `f` of a
  -- type `emission`. If `emission.rs` has only `pub use other::f`, the translation leaves out `other::f`.
  unless started.contains s!"{c.rust} {c.path}" do
    errors := s!"{c.rust} is not the function that users call as {c.path}" :: errors
  let some (p, .const f _) := ((env.find? c.stmt).bind (·.value?)).bind app?
    | return (s!"{c.stmt} is not a condition applied to one function" :: errors, [])
  for (n, mod) in [(c.stmt, `RulesAeneas.RustSpec), (p, `RulesAeneas.RustSpec), (c.rust, `RulesAeneas.Generated)] do
    if moduleOf? env n != some mod then errors := s!"{n} is not defined in {mod}" :: errors
  if f != c.rust then errors := s!"{c.stmt} is not about {c.rust}" :: errors
  let some (.forallE _ function _ _) := (env.find? p).map ConstantInfo.type
    | return (s!"{p} is not a condition on one function" :: errors, [])
  let (u, _) ← (Meta.getLevel function).toIO { fileName := "", fileMap := default } { env }
  -- `∃ f, ¬ p f`
  let refuted := mkApp2 (.const ``Exists [u]) function (.lam `f function (mkNot (.app (.const p []) (.bvar 0))) .default)
  return (errors, [(c.thm, .const c.stmt []), (c.refutation, refuted)])

/-- The name that Aeneas gave to each item of the Rust, from the list that it writes next to a translation.
The keys do not depend on the names. -/
def namesIn (folder : System.FilePath) : IO (Std.HashMap String Name) := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile (folder / "translation.json")))
  let mut names := {}
  for kind in ["types", "functions", "globals", "trait_decls", "trait_impls"] do
    for item in ← IO.ofExcept (json.getObjValAs? (Array Json) kind) do
      let id ← IO.ofExcept (item.getObjVal? "def_id")
      let loop := (item.getObjVal? "loop").toOption.getD .null
      let name ← IO.ofExcept (item.getObjValAs? String "lean_name")
      names := names.insert s!"{kind} {id.compress} {loop.compress}" name.toName
  return names

/-- What a declaration says: its kind and numbers, the declarations that belong to it, and its expressions.
The proof of a theorem is not needed, because any other proof is as good. -/
def contents : ConstantInfo → List Nat × List Name × List Expr
  | .defnInfo i => ([0], [], [i.type, i.value])
  | .thmInfo i => ([1], [], [i.type])
  | .opaqueInfo i => ([2], [], [i.type, i.value])
  | .axiomInfo i => ([3], [], [i.type])
  | .inductInfo i => ([4, i.numParams, i.numIndices], i.ctors, [i.type])
  | .ctorInfo i => ([5, i.cidx, i.numParams, i.numFields], [i.induct], [i.type])
  | .recInfo i => ([6, i.numParams, i.numIndices, i.numMotives, i.numMinors], i.all, [i.type])
  | .quotInfo i => ([7], [], [i.type])

/-- Checks that Lean reads every name in `Generated.lean` as Aeneas means it.

Aeneas writes the names of the Rust as they are. So with a Rust function `emission::ok`, Lean takes every
`ok` in `emission.rs` for that function, and with a parameter `alloc`, `alloc.vec.Vec.push` is a field of
it. There are many more ways, so this does not look for them. `check.sh` also translates the Rust with
all its names replaced by ones that mean nothing to Lean, such as `item7x`. Lean must read both
translations as the same declarations, apart from the names.

`ours` and `theirs` find a declaration of each translation. `pairs` has both names of every item. -/
def compareReadings (ours theirs : Name → Option ConstantInfo) (pairs : List (Name × Name)) :
    List String := Id.run do
  let items := pairs.foldl (fun m (n, n') => m.insert n' n) ({} : NameMap Name)
  let mut errors : List String := []
  let mut todo := pairs
  let mut done : Std.HashSet (Name × Name) := {}
  while true do
    let (n, n') :: rest := todo | break
    todo := rest
    if done.contains (n, n') then continue
    done := done.insert (n, n')
    let (some info, some info') := (ours n, theirs n')
      | errors := s!"{n} is not in Generated.lean under that name, or {n'} is not in Renamed.lean" :: errors
        continue
    let (numbers, names, exprs) := contents info
    let (numbers', names', exprs') := contents info'
    let mut detail := ""
    let mut same := numbers == numbers' && names.length == names'.length &&
      info.levelParams == info'.levelParams
    let mut parts := (names.map mkConst ++ exprs).zip (names'.map mkConst ++ exprs')
    let mut seen : Std.HashSet (Expr × Expr) := {}
    while same do
      let (e, e') :: rest := parts | break
      parts := rest
      if seen.contains (e, e') then continue
      seen := seen.insert (e, e')
      match e, e' with
      | .mdata _ e, e' | e, .mdata _ e' => parts := (e, e') :: parts
      | .app f a, .app f' a' => parts := (f, f') :: (a, a') :: parts
      | .lam _ t b _, .lam _ t' b' _ | .forallE _ t b _, .forallE _ t' b' _ =>
        parts := (t, t') :: (b, b') :: parts
      | .letE _ t v b _, .letE _ t' v' b' _ => parts := (t, t') :: (v, v') :: (b, b') :: parts
      | .proj s i e, .proj s' i' e' =>
        same := i == i'
        parts := (mkConst s, mkConst s') :: (e, e') :: parts
      | .const c us, .const c' us' =>
        -- The name in Generated.lean of what the Rust means. A part of an item, such as a field, is not in
        -- `pairs`, so its declaration is compared too.
        let new := (theirs c').isSome
        let meant := (items.find? c').getD (if new then c else c')
        same := c == meant && us == us' && (ours c).isSome == new
        if same && new then todo := (c, c') :: todo
      | e, e' => same := e == e'
      if !same then
        let name (n : Name) := ((items.find? n).getD n)
        let head (e : Expr) := (e.getAppFn.constName?.map (toString ∘ name)).getD "a variable"
        detail := s!": it takes {head e'} for {head e}"
    if !same then errors := s!"Lean misreads {n}{detail}" :: errors
  return errors

/-- Lean's kernel has its own code for these and does not look at their definitions. So `lake comparator` wants them
in the challenge and in the proofs, and compares them. It stops if one is missing here. -/
def builtin : List Name := [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Nat, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow,
  ``Nat.gcd, ``Nat.div, ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
  ``Nat.shiftRight, ``String, ``String.ofList, ``String.mk, ``Char, ``Char.ofNat, ``List, ``eagerReduce, ``optParam,
  ``autoParam, ``semiOutParam, ``outParam]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def main (args : List String) : IO UInt32 := do
  let [folder] := args | throw (IO.userError "usage: Axioms.lean FOLDER, with the translations that check.sh makes")
  let folder : System.FilePath := folder
  let started ← IO.FS.lines (folder / "started")
  initSearchPath (← findSysroot)
  let mut env ← importModules #[{ module := `RulesAeneas.RustSpec }] {} 0
  let mut errors := checkModels env
  for (n, _) in env.constants.map₁.toList do
    if moduleOf? env n == some `RulesAeneas.RustSpec && n.toString.endsWith "Stmt" &&
        !claims.any (·.stmt == n) then
      errors := s!"{n} is not in the list of claims" :: errors
  let mut theorems := []
  for c in claims do
    let (wrong, found) ← checkClaim env started c
    errors := errors ++ wrong
    theorems := theorems ++ found
  -- Only the file with the second translation, without Mathlib and Aeneas once more.
  let file := folder / "renamed" / "Renamed.olean"
  let files ← #[file, file.addExtension "server", file.addExtension "private"].filterM (·.pathExists)
  let mut theirs : NameMap ConstantInfo := {}
  for (data, _) in ← readModuleDataParts files do
    for c in data.constants do theirs := theirs.insert c.name c
  let statements := env
  let ours (n : Name) := if moduleOf? statements n == some `RulesAeneas.Generated then statements.find? n else none
  let renamed ← namesIn (folder / "renamed")
  let pairs := (← namesIn (folder / "release" / "out")).toList.map fun (item, n) => (n, renamed.getD item .anonymous)
  errors := errors ++ compareReadings ours theirs.find? pairs
  for e in errors do IO.eprintln s!"error: {e}"
  unless errors.isEmpty do return 1
  for (name, type) in theorems do
    -- Nothing reads the value, because the challenge has no proofs.
    match env.addDeclCore 0 0 (.thmDecl { name, type, levelParams := [], value := type }) none (doCheck := false) with
    | .ok more => env := more
    | .error _ => throw (IO.userError s!"cannot add {name}")
  let names := theorems.map (·.1)
  let all := names ++ allowedAxioms ++ builtin
  IO.FS.writeFile (folder / "names") ("\n".intercalate (all.map toString) ++ "\n")
  IO.FS.writeFile (folder / "comparator.json") <| Json.compress <| json% {
    challenge_module: "RulesAeneas.RustSpec",
    solution_module: "RulesAeneas",
    theorem_names: $(names.map toString),
    permitted_axioms: $(allowedAxioms.map toString)
  }
  LeanExport.dumpEnv env all
  IO.eprintln s!"{claims.length} statements"
  return 0
