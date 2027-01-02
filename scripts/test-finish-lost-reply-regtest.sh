#!/bin/bash
# Automated local reliability regression. No existing wallet, keys or network.
set -eu
umask 077
repo="$(cd "$(dirname "$0")/.." && pwd)"
target="${CARGO_TARGET_DIR:-$repo/target}"
w="$target/release/continuon-wallet"
o="$target/release/continuon-wallet-online"
n="$target/release/examples/test_finish_node"
d=$(mktemp -d "${TMPDIR:-/tmp}/ctn-finish-regression.XXXXXX")
port="${1:-28433}"
echo "Disposable test directory: $d"
"$w" new "$d/source" --network regtest --genesis "$("$n" --genesis)"
"$w" new "$d/dest" --network regtest --genesis "$("$n" --genesis)"
CTN_TEST_LOSE_FINISH_REPLY=1 "$n" "$d/node" "$("$w" address "$d/source")" "$port" >"$d/node.log" 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true' EXIT
for i in {1..120}; do
 grep -q '^READY$' "$d/node.log" 2>/dev/null && break
 kill -0 "$pid"
 sleep 1
done
grep -q '^READY$' "$d/node.log"
printf 'yes\n' | "$o" test-start "$d/source" "$("$w" address "$d/dest")" 1 0.1 0.0002 "$d/plan" --port "$port"
sleep 4
"$o" test-challenge "$d/source" "$d/plan" --port "$port"
printf 'PROVE\n' | "$o" test-prove "$d/dest" "$d/plan/challenge" "$d/plan/proof" --port "$port"
if printf 'FINISH 0.90000000 CTN\n' | "$o" test-finish "$d/source" "$d/plan" --port "$port" >"$d/finish.log" 2>&1; then
 echo "expected uncertain finish reply"; exit 1
fi
grep -q 'accepted but acknowledgment lost' "$d/finish.log"
test -s "$d/plan/finish.tx"
cp "$d/plan/finish.tx" "$d/saved-original"
sleep 4
if "$o" test-finish "$d/source" "$d/plan" --port "$port" </dev/null >"$d/retry.log" 2>&1; then
 echo "unexpected repeat approval"; exit 1
fi
grep -q 'signed finish already exists' "$d/retry.log"
"$o" submit "$d/plan/finish.tx" --port "$port" >"$d/resolve.log"
grep -q '^Paid in block' "$d/resolve.log"
cmp "$d/plan/finish.tx" "$d/saved-original"
"$o" balance "$d/dest" --port "$port" >"$d/balance.log"
grep -q 'Ready *1.00000000 CTN in 2 coin(s)' "$d/balance.log"
echo "PASS: accepted finish with ambiguous reply, exact saved bytes unchanged, retry refused, original resolved, exactly 1 CTN in two outputs."
