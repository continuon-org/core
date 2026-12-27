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

die() {
  echo "$*" >&2
  exit 2
}

[ $# = 1 ] || die "usage: scripts/release_build.sh <new folder>"
here="$(cd "$(dirname "$0")" && pwd -P)"
mkdir "$1"
out="$(cd "$1" && pwd -P)"
head="$(git -C "$here" rev-parse --verify HEAD)" || die "no commit to build"

compared=
while read -r package program; do
  report="$("$here/repro_build.sh" "$package" "$program" "$out" </dev/null)" || die "no comparison of $program"
  echo "$report"
  # It reads HEAD again for each program, and somebody may commit meanwhile.
  [ "$(sed -n 's/^commit: *//p' <<<"$report")" = "$head" ] || die "the commit changed during the build: start again"
  compared+="$(sed -n 's/^build a: *//p' <<<"$report")  $program"$'\n'
done <<'LIST'
node-cli continuon-node
mining-pool continuon-pool
wallet continuon-wallet
wallet-online continuon-wallet-online
LIST

python3 -I "$here/release_licences.py" "$out" node-cli mining-pool wallet wallet-online
# The licences come from the working tree.
changes="$(git -C "$here" status --porcelain --untracked-files=no)" || die "git cannot read $here"
[ -z "$changes" ] && [ "$(git -C "$here" rev-parse HEAD)" = "$head" ] \
  || die "the source changed during the build: start again"

cd "$out"
sha256sum --check --strict --quiet <<<"${compared%$'\n'}" >&2 || die "a program is not the one that was compared"
# In byte order, so that every machine writes the same file.
find . -type f ! -name SHA256SUMS -printf '%P\n' | LC_ALL=C sort | xargs -d '\n' sha256sum >SHA256SUMS
echo "All from commit $head:"
cat SHA256SUMS
