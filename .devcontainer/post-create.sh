#!/usr/bin/env bash
set -euo pipefail

rust=$(sed -n 's/^RUST_VERSION=//p' scripts/release-toolchain.env)
echo "=== Installing Rust $rust, which CI's tests use (Gate G3) ==="
rustup toolchain install "$rust" --profile default
rustup default "$rust"

echo "=== Installing cargo-deny (Gate G0) ==="
cargo install --locked cargo-deny --version "=0.22.2"

lean_toolchain="$(<lean/CoreLemmas/lean-toolchain)"
echo "=== Installing elan & $lean_toolchain (Gate G2) ==="
if ! command -v elan >/dev/null 2>&1; then
  elan=v4.5.0
  case "$(uname -m)" in
    x86_64) sha256=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 ;;
    aarch64) sha256=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695 ;;
    *) echo "No pinned elan for $(uname -m)" >&2; exit 1 ;;
  esac
  dir=$(mktemp -d)
  curl -fsSL -o "$dir/elan.tar.gz" \
    "https://github.com/leanprover/elan/releases/download/$elan/elan-$(uname -m)-unknown-linux-gnu.tar.gz"
  echo "$sha256  $dir/elan.tar.gz" | sha256sum -c -
  tar -xzf "$dir/elan.tar.gz" -C "$dir"
  "$dir/elan-init" -y --default-toolchain "$lean_toolchain"
else
  elan toolchain install "$lean_toolchain"
fi
export PATH="$HOME/.elan/bin:$PATH"

echo "=== Warming Rust workspace & Lean 4 packages ==="
cargo test --workspace --locked
(cd lean/CoreLemmas && lake build)
(cd lean/mersenne31 && lake build)
(cd lean/monetary-invariants && lake build)
(cd lean/open-challenges && lake build)

echo "Dev container ready! Run 'cargo test --workspace --locked' or prove an open challenge in lean/open-challenges/."
