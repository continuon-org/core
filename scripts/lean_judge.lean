/-
Compare what the external checkers read with the locked statements (#748). Used by
scripts/lean_check.py after scripts/lean_export.lean and `lake check --from-export`:
lean --run scripts/lean_judge.lean EXPORT [--audit AxiomCheck.lean] -- A/BSpec C ... -- D ...
EXPORT is the text that the checkers accepted. The modules are the package's G1-locked ones, then
those that they import from required packages, all compiled from clean sources. They and the toolchain's library are the only compiled files that
this program can load: a file that a proof wrote while it was built could take over the program
that loads it, but the export is only text here.
It fails if
- a declaration in the export has the name of one in the toolchain's library or in a locked
  module, and differs from it. So `Nat.add`, `propext` and every definition that a locked
  statement uses mean in the proofs what they mean here;
- a name that AxiomCheck.lean lists is not a theorem in the export. The exporter can leave out
  a theorem without an error, and then no checker has seen it;
- no listed theorem has exactly a locked statement as its type. The locked statements are the
  closed propositions in the package's own `*Spec` modules, and everything named `*Stmt` there;
- a locked statement `P c` has no listed theorem with a conjunct `¬ P c'` (L-261216-qzii).
Without `--audit` only the first is checked.
The package's Axioms.lean checks more, such as the form of the locked files and the reasons for
exemptions. But it loads the proofs, so nothing here relies on it.
-/
import LeanExport.Basic
import LeanExport.Parse
open Lean

/-- Names on `#print axioms` lines, read as in lean/*/Axioms.lean. -/
def listedTheorems (text : String) : Except String (List Name) := do
  let mut names := []
  for raw in text.splitOn "\n" do
    let line := ((raw.replace "\r" "").replace "\t" " ").splitOn "--" |>.headD ""
    match (line.splitOn " ").filter (· ≠ "") with
    | [] => pure ()
    | ["import", _] => pure ()
    | ["#print", "axioms", n] => names := names ++ [n.toName]
    | _ => throw s!"unexpected line in AxiomCheck.lean: {raw}"
  if names.isEmpty then throw "AxiomCheck.lean lists no theorem"
  return names

/-- Whether `c` is a closed proposition, also when its type only unfolds to `Prop`. -/
def isClosedProp (env : Environment) (c : ConstantInfo) : Bool :=
  !(c matches .thmInfo _) && match Kernel.whnf env {} c.type with
    | .ok t => t == .sort .zero
    | .error _ => false

/-- Whether the last part of a name ends so. Not asked of the printed name, which can end in `»`. -/
def endsIn (n : Name) (suffix : String) : Bool :=
  match n with
  | .str _ last => last.endsWith suffix
  | _ => false

/-- The conjuncts of a proposition, with `∧` flattened. -/
partial def conjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then conjuncts e.appFn!.appArg! ++ conjuncts e.appArg! else [e]

/-- `e` is `¬ P c'` at the same universe levels, for a candidate `c'` other than `cand`. -/
def refutes (p : Name) (us : List Level) (cand e : Expr) : Bool :=
  e.isAppOfArity ``Not 1 &&
    match e.appArg! with
    | .app (.const q us') cand' => q == p && us' == us && cand' != cand
    | _ => false

/-- Whether two declarations say the same. Any proof of a theorem is as good as another. -/
def same : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => a.toConstantVal == b.toConstantVal
  | a, b => a == b

def main (args : List String) : IO UInt32 := do
  let (file, manifest?, modules) ← match args with
    | file :: "--audit" :: manifest :: "--" :: mods => pure (file, some manifest, mods)
    | file :: "--" :: mods => pure (file, none, mods)
    | _ => throw <| IO.userError "usage: lean_judge.lean EXPORT [--audit AxiomCheck.lean] -- A/BSpec ... -- D ..."
  let toNames (l : List String) := l.toArray.map fun s => (s.splitOn "/").foldl Name.str .anonymous
  let own := toNames (modules.takeWhile (· != "--"))
  let mods := own ++ toNames ((modules.dropWhile (· != "--")).drop 1)
  let given ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk file .read)

  initSearchPath (← findSysroot)
  let env ← importModules ((#[`Init, `Std, `Lean] ++ mods).map ({ module := ·, importAll := true })) {}
  -- Write out what the export has to agree with and read it again, so that both went through the
  -- same steps (the exporter drops `mdata`, for example).
  let out ← IO.mkRef { : IO.FS.Stream.Buffer }
  let stdout ← IO.setStdout (.ofBuffer out)
  try LeanExport.dumpEnv env (given.constOrder.toList.filter env.contains)
  finally discard <| IO.setStdout stdout
  let known ← LeanExport.parseStream <| .ofBuffer (← IO.mkRef { data := (← out.get).data })

  let mut errors : Array String := #[]
  for (n, c) in given.constMap.toList do
    if env.contains n && !(known.constMap[n]?).any (same c) then
      errors := errors.push s!"{n}: the export declares it otherwise than Lean's library or the locked files"
  if let some manifest := manifest? then
    let listed ← IO.ofExcept <| (listedTheorems (← IO.FS.readFile manifest)).mapError IO.userError
    let mut types := #[]
    for n in listed do
      match given.constMap[n]? with
      | some (.thmInfo t) => types := types.push t.type
      | _ => errors := errors.push s!"{n}: AxiomCheck.lean lists it, but no checker has seen a theorem of that name"
    let specs := own.filter (endsIn · "Spec")
    let inSpec (n : Name) : Bool :=
      (env.getModuleIdxFor? n).any fun i => specs.contains env.header.moduleNames[i.toNat]!
    let facts := types.toList.flatMap conjuncts
    for (n, c) in env.constants.map₁.toList do
      unless inSpec n && (isClosedProp env c || endsIn n "Stmt") do
        continue
      unless types.contains (mkConst n) do
        errors := errors.push s!"{n}: no listed theorem that the checkers have seen proves this locked statement"
      if let some (.app (.const p us) cand) := c.value? then
        if inSpec p && cand.constName?.any inSpec && !facts.any (refutes p us cand) then
          errors := errors.push s!"{n}: no listed theorem proves ¬ {p} for another candidate (L-261216-qzii)"
  for e in errors do IO.eprintln s!"lean_judge: {e}"
  return if errors.isEmpty then 0 else 1
