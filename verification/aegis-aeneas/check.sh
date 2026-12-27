#!/usr/bin/env bash
# Translates the Rust named below to Lean again, compares the result with the committed
# Generated.lean, then builds the proofs and checks their axioms.
#
# usage: check.sh            fail if Generated.lean is out of date or a proof fails
#        check.sh --bless    write the new translation to Generated.lean first
#
# Needs the tools from ../rules-aeneas/install.sh on PATH.
set -euo pipefail

bless=false
case "${1-}" in
  "") ;;
  --bless) bless=true ;;
  *) echo "usage: check.sh [--bless]" >&2; exit 2 ;;
esac

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "=== Translating the spending limits ==="
# Charon follows calls and types, so everything that these four use is translated too.
(
  cd "$here/../../crates/aegis-check"
  CARGO_TARGET_DIR="$tmp/target" charon cargo --preset=aeneas \
    --start-from aegis_check::limits::window_total \
    --start-from aegis_check::limits::payee_window_total \
    --start-from aegis_check::limits::waived \
    --start-from aegis_check::limits::broken_limits \
    --dest-file "$tmp/generated.llbc" -- --locked
)
aeneas -backend lean "$tmp/generated.llbc" -dest "$tmp/out"

if $bless; then
  cp "$tmp/out/Generated.lean" "$here/AegisAeneas/Generated.lean"
elif ! diff -u "$here/AegisAeneas/Generated.lean" "$tmp/out/Generated.lean"; then
  echo "error: Generated.lean is out of date. Run check.sh --bless and check the proofs." >&2
  exit 1
fi

echo "=== Building the proofs ==="
cd "$here"
# --no-cache and the variable: compile Mathlib and Aeneas here instead of downloading built files.
export MATHLIB_NO_CACHE_ON_UPDATE=1
# Aeneas's lakefile builds differently when CI is set. Always set it, so every machine does the same.
export CI=true
lake build --no-cache
lake exe axioms

echo "=== Checking every module with the kernel ==="
# lake build accepts a theorem that was added without the kernel's check. leanchecker does not. It
# fails on more than one module at a time.
# Axioms.lean refuses a declaration in any other module.
for module in Generated LimitsSpec Proofs Refutations; do
  lake env leanchecker "AegisAeneas.$module"
done
