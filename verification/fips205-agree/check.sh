#!/usr/bin/env bash
# Builds the proof that the two texts of FIPS 205 agree, checks its axioms, then gives every module
# to the kernel again. Needs the Lean release in lean-toolchain on PATH, and nothing else.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"
sha256sum --check --strict rust-pq/SHA256SUMS
lake build --no-cache
lake exe axioms

# lake build accepts a theorem that was added without the kernel's check. leanchecker does not. It
# fails on more than one module at a time. Axioms.lean refuses a declaration in any other module.
for module in SlhVerifyAeneas.Fips205 Spec.{Sha256,Sha512,Shake256,SlhDsa} \
  Fips205Agree.{Statements,Basic,Proofs}; do
  lake env leanchecker "$module"
done
echo "OK"
