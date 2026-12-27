#!/usr/bin/env bash
# One SHA-256 over every file and link in a folder: names, contents and link
# targets. With a second argument, fails unless that is the hash.
#
#   aegis/android/tree-hash.sh DIR [SHA256]
#
# Leaves out what the installer writes about the installation itself: rustup's
# component records, and sdkmanager's package.xml.
set -euo pipefail
export LC_ALL=C
dir=$1
list=$(
  cd "$dir"
  find . \( -path ./lib/rustlib/components -o -path './lib/rustlib/multirust-*' -o -path './lib/rustlib/manifest-*' \
    -o -path ./lib/rustlib/rust-installer-version -o -path ./package.xml \) -prune \
    -o \( -type f -exec sha256sum {} + \) -o \( -type l -printf 'link %p -> %l\n' \) -o ! -type d -printf 'other %p\n' | sort
)
[ -n "$list" ] || { echo "$dir is empty" >&2; exit 1; }
sum=$(sha256sum <<< "$list" | cut -d' ' -f1)
echo "$sum  $dir"
if [ $# -gt 1 ] && [ "$sum" != "$2" ]; then
  echo "$dir is not what release-toolchain.env pins, $2." >&2
  exit 1
fi
