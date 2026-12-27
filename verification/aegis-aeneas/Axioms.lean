import Lean

/-!
Axiom audit, in the style of `lean/monetary-invariants/Axioms.lean`: the compiled environment is
read with `importModules`, never from the printed output of an elaborated file. Run `lake build`
first.
-/

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Claim where
  thm : Name
  stmt : Name
  /-- The constants the statement must mention, each with the module that must define it. -/
  about : List (Name × Name)

def rust (n : Name) : Name × Name := (n, `AegisAeneas.Generated)
def rule (n : Name) : Name × Name := (n, `AegisChecker.RulesSpec)
/-- A condition in `LimitsSpec.lean`, by its short name. The full one would read as a theorem to
`scripts/test_axiom_audits.py`. -/
def condition (n : Name) : Name × Name := (`AegisAeneas ++ n, `AegisAeneas.LimitsSpec)

/-- The statements in `LimitsSpec.lean`. For each translated function: it meets its condition, and some
other function does not, so the condition is not empty. -/
def claims : List Claim := [
  ⟨`AegisAeneas.window_total_matches, `AegisAeneas.WindowTotalMatchesStmt,
    [condition `WindowTotalMatchesFor, rust `aegis_check.limits.window_total]⟩,
  ⟨`AegisAeneas.payee_window_total_matches, `AegisAeneas.PayeeWindowTotalMatchesStmt,
    [condition `PayeeWindowTotalMatchesFor, rust `aegis_check.limits.payee_window_total]⟩,
  ⟨`AegisAeneas.waived_matches, `AegisAeneas.WaivedMatchesStmt,
    [condition `WaivedMatchesFor, rust `aegis_check.limits.waived]⟩,
  ⟨`AegisAeneas.broken_limits_matches, `AegisAeneas.BrokenLimitsMatchesStmt,
    [condition `BrokenLimitsMatchesFor, rust `aegis_check.limits.broken_limits]⟩,
  ⟨`AegisAeneas.window_total_refuted, `AegisAeneas.WindowTotalRefutedStmt,
    [condition `WindowTotalMatchesFor]⟩,
  ⟨`AegisAeneas.payee_window_total_refuted, `AegisAeneas.PayeeWindowTotalRefutedStmt,
    [condition `PayeeWindowTotalMatchesFor]⟩,
  ⟨`AegisAeneas.waived_refuted, `AegisAeneas.WaivedRefutedStmt,
    [condition `WaivedMatchesFor]⟩,
  ⟨`AegisAeneas.broken_limits_refuted, `AegisAeneas.BrokenLimitsRefutedStmt,
    [condition `BrokenLimitsMatchesFor]⟩]

/-- The modules that may declare anything. A new one must be added here and in check.sh. -/
def checked : List Name := [`AegisAeneas.Generated, `AegisAeneas.LimitsSpec, `AegisAeneas.Proofs,
  `AegisAeneas.Refutations]

/-- The locked rules that the conditions compare with. -/
def rules : List ((Name × Name) × List (Name × Name)) := [
  (condition `WindowTotalMatchesFor, [rule `Aegis.Checker.windowTotal]),
  (condition `PayeeWindowTotalMatchesFor, [rule `Aegis.Checker.payeeWindowTotal]),
  (condition `WaivedMatchesFor, [rule `Aegis.Checker.waived, rule `Aegis.Checker.capLimit]),
  (condition `BrokenLimitsMatchesFor, [rule `Aegis.Checker.debitCapFindings])]

abbrev EnvM := StateM Environment

instance : MonadEnv EnvM where
  getEnv := get
  modifyEnv := modify

def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Checks every axiom that `n` depends on, also through other packages. -/
def checkAxioms (env : Environment) (n : Name) : IO (List String) := do
  let used := ((collectAxioms n : EnvM (Array Name)).run' env).toList
  IO.println s!"'{n}' depends on axioms: {used}"
  return used.filter (!allowedAxioms.contains ·) |>.map (s!"{n} uses the non-standard axiom {·}")

/-- Checks that `n` mentions each constant, and that the constant comes from the module next to it. -/
def mentions (env : Environment) (n : Name) (about : List (Name × Name)) : List String := Id.run do
  let mut errors : List String := []
  for (used, mod) in about do
    if moduleOf? env used != some mod then errors := s!"{used} is not defined in {mod}" :: errors
    unless ((env.find? n).bind (·.value?)).any (·.getUsedConstants.contains used) do
      errors := s!"{n} does not mention {used}" :: errors
  return errors

def checkClaim (env : Environment) (c : Claim) : IO (List String) := do
  let mut errors : List String := []
  match env.find? c.thm with
  | some (.thmInfo ti) =>
    if ti.type != mkConst c.stmt then errors := s!"{c.thm} does not prove {c.stmt}" :: errors
  | _ => return [s!"{c.thm} is not a theorem"]
  if moduleOf? env c.stmt != some `AegisAeneas.LimitsSpec then
    errors := s!"{c.stmt} is not defined in LimitsSpec.lean" :: errors
  return errors ++ mentions env c.stmt c.about ++ (← checkAxioms env c.thm)

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `AegisAeneas }] {} 0
  let mut errors : List String := []
  for c in claims do errors := errors ++ (← checkClaim env c)
  for ((n, _), about) in rules do errors := errors ++ mentions env n about
  -- Every statement must be proved, and nothing in this package may be assumed.
  let names := env.constants.map₁.toList.filter fun (n, _) =>
    ((moduleOf? env n).map (·.getRoot)) == some `AegisAeneas
  for (n, info) in names do
    if info matches .axiomInfo _ then errors := s!"{n} is an axiom" :: errors
    if moduleOf? env n == some `AegisAeneas.LimitsSpec && n.toString.endsWith "Stmt" &&
        !claims.any (·.stmt == n) then
      errors := s!"{n} is not in the list of claims" :: errors
  -- Read each module by itself: when two modules have the same theorem, `env` keeps only one proof.
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if mod.getRoot == `AegisAeneas then
      -- check.sh gives only these modules to leanchecker.
      if !checked.contains mod && !data.constants.isEmpty then
        errors := s!"{mod} may not declare anything" :: errors
      for info in data.constants do
        if info.getUsedConstantsAsSet.contains ``sorryAx then
          errors := s!"{info.name} in {mod} uses sorry" :: errors
  IO.println s!"{claims.length} statements, {names.length} constants checked"
  for e in errors do IO.eprintln s!"error: {e}"
  return if errors.isEmpty then 0 else 1
