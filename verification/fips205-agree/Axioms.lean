import Lean

/-!
Axiom audit, in the style of `../slh-verify-aeneas/Axioms.lean`: the compiled environment is read
with `importModules`, never from the printed output of an elaborated file. Run `lake build` first.
-/

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Claim where
  thm : Name
  stmt : Name
  /-- The constants the statement must mention, each with the module that must define it. -/
  about : List (Name × Name)

def ours (n : Name) : Name × Name := (n, `SlhVerifyAeneas.Fips205)

/-- The statements in `Statements.lean`. Each must compare our text with theirs, over their hash. -/
def claims : List Claim := [
  ⟨`Fips205Agree.sha2_agree, `Fips205Agree.Sha2AgreeStmt,
    [ours `Fips205.slh_verify, ours `Fips205.sha2_128s, (`Spec.slhVerify, `Spec.SlhDsa),
      (`Spec.sha2_128s, `Spec.SlhDsa), (`Spec.SHA256.sha256, `Spec.Sha256)]⟩,
  ⟨`Fips205Agree.shake_agree, `Fips205Agree.ShakeAgreeStmt,
    [ours `Fips205.slh_verify, ours `Fips205.shake_128s, (`Spec.slhVerify, `Spec.SlhDsa),
      (`Spec.shake_128s, `Spec.SlhDsa), (`Spec.shake256, `Spec.Shake256)]⟩]

/-- The modules that may declare anything, besides Lean's own. A new one must be added here and in check.sh. -/
def checked : List Name := [`SlhVerifyAeneas.Fips205, `Spec.Sha256, `Spec.Sha512, `Spec.Shake256, `Spec.SlhDsa,
  `Fips205Agree.Statements, `Fips205Agree.Basic, `Fips205Agree.Proofs]

abbrev EnvM := StateM Environment

instance : MonadEnv EnvM where
  getEnv := get
  modifyEnv := modify

def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

def checkClaim (env : Environment) (c : Claim) : IO (List String) := do
  let mut errors : List String := []
  match env.find? c.thm with
  | some (.thmInfo ti) =>
    if ti.type != mkConst c.stmt then errors := s!"{c.thm} does not prove {c.stmt}" :: errors
  | _ => return [s!"{c.thm} is not a theorem"]
  if moduleOf? env c.stmt != some `Fips205Agree.Statements then
    errors := s!"{c.stmt} is not defined in Statements.lean" :: errors
  for (n, mod) in c.about do
    if moduleOf? env n != some mod then errors := s!"{n} is not defined in {mod}" :: errors
    unless ((env.find? c.stmt).bind (·.value?)).any (·.getUsedConstants.contains n) do
      errors := s!"{c.stmt} does not mention {n}" :: errors
  -- Every axiom that the theorem depends on, also through the two texts.
  let used := ((collectAxioms c.thm : EnvM (Array Name)).run' env).toList
  IO.println s!"'{c.thm}' depends on axioms: {used}"
  return errors ++ (used.filter (!allowedAxioms.contains ·)).map (s!"{c.thm} uses the non-standard axiom {·}")

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Fips205Agree }] {} 0
  let mut errors : List String := []
  for c in claims do errors := errors ++ (← checkClaim env c)
  -- Read each module by itself: when two modules have the same theorem, `env` keeps only one proof.
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if [`Init, `Std, `Lean].contains mod.getRoot then continue
    unless checked.contains mod || data.constants.isEmpty do
      errors := s!"{mod} may not declare anything" :: errors
    -- Every statement must be proved, and nothing in either text or the proof may be assumed.
    for info in data.constants do
      if info matches .axiomInfo _ then errors := s!"{info.name} in {mod} is an axiom" :: errors
      if info.getUsedConstantsAsSet.contains ``sorryAx then errors := s!"{info.name} in {mod} uses sorry" :: errors
      if mod == `Fips205Agree.Statements && info.name.toString.endsWith "Stmt" && !claims.any (·.stmt == info.name) then
        errors := s!"{info.name} is not in the list of claims" :: errors
  for e in errors do IO.eprintln s!"error: {e}"
  return if errors.isEmpty then 0 else 1
