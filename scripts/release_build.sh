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
# Read the files that the commit names, not stand-ins set with `git replace`.
export GIT_NO_REPLACE_OBJECTS=1
head="$(git -C "$here" rev-parse --verify HEAD)" || die "no commit to build"
# Git can hide a local change to this script; repro_build.sh checks itself in the same way.
[ "$(git -C "$here" hash-object --no-filters release_build.sh)" = "$(git -C "$here" rev-parse "$head:./release_build.sh")" ] \
  || die "release_build.sh differs from the commit's"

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

# The licences come from a copy of the commit, because git can hide local changes in the working tree, and
# from a cargo home of its own, because cargo compares a library with Cargo.lock only when it downloads it.
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir "$work/src" "$work/cargo"
git -C "$here/.." -c core.autocrlf=false archive "$head" | tar -xf - -C "$work/src" || die "cannot copy the source"
# As in repro_build.sh: git's attributes and settings can change what git archive writes.
copied="$(
  export GIT_DIR="$work/git" GIT_WORK_TREE="$work/src" GIT_CONFIG_NOSYSTEM=1 HOME="$work"
  cd "$work/src" && git init -q --template= >&2 && mkdir -p "$GIT_DIR/info" \
    && echo '* -text -eol -ident -filter -working-tree-encoding' >"$GIT_DIR/info/attributes" && git add -A -f . >&2 && git write-tree
)" || die "cannot check the copied source"
[ "$copied" = "$(git -C "$here" rev-parse "$head^{tree}")" ] || die "git changed the source while copying it"
CARGO_HOME="$work/cargo" python3 -I "$work/src/scripts/release_licences.py" "$out" node-cli mining-pool wallet wallet-online

cd "$out"
sha256sum --check --strict --quiet <<<"${compared%$'\n'}" >&2 || die "a program is not the one that was compared"
# In byte order, so that every machine writes the same file.
find . -type f ! -name SHA256SUMS -printf '%P\n' | LC_ALL=C sort | xargs -d '\n' sha256sum >SHA256SUMS
echo "All from commit $head:"
cat SHA256SUMS
