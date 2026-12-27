#!/usr/bin/env bash
# Build the programs that people download, for x86_64 Linux: the node, the pool with its miner, and
# both wallets. It publishes nothing.
#
# Usage: scripts/release_build.sh <new folder>
#
# scripts/repro_build.sh builds each program twice and must get the same bytes. The folder then holds the
# programs, LICENSES.txt with the licences of all code in them, RUST-COPYRIGHT.html for Rust's own
# library, and SHA256SUMS. Anyone who builds the same commit must get the same SHA256SUMS. Needs what
# repro_build.sh needs, and python3.
set -euo pipefail

[ $# = 1 ] || { echo "usage: scripts/release_build.sh <new folder>" >&2; exit 2; }
here="$(cd "$(dirname "$0")" && pwd -P)"
mkdir "$1"
out="$(cd "$1" && pwd -P)"

while read -r package program; do
  "$here/repro_build.sh" "$package" "$program" "$out" </dev/null
done <<'LIST'
node-cli continuon-node
mining-pool continuon-pool
wallet continuon-wallet
wallet-online continuon-wallet-online
LIST

python3 -I "$here/release_licences.py" "$out" node-cli mining-pool wallet wallet-online
cd "$out"
# In byte order, so that every machine writes the same file.
find . -type f ! -name SHA256SUMS -printf '%P\n' | LC_ALL=C sort | xargs -d '\n' sha256sum >SHA256SUMS
cat SHA256SUMS
