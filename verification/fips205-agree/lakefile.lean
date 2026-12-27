import Lake
open Lake DSL

package «fips205-agree»

/-- Our text, read where the proof of `crates/slh-verify` reads it. There is no second copy. -/
lean_lib Ours where
  srcDir := "../slh-verify-aeneas"
  roots := #[`SlhVerifyAeneas.Fips205]

/-- The text of rust-pq, unmodified. -/
lean_lib Spec where
  srcDir := "rust-pq"
  roots := #[`Spec.Sha256, `Spec.Sha512, `Spec.Shake256, `Spec.SlhDsa]

@[default_target]
lean_lib Fips205Agree

@[default_target]
lean_exe axioms where
  root := `Axioms
  supportInterpreter := true
