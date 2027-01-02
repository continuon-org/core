#!/bin/bash
# Local test coins only. Run sender and receiver in two Terminal windows.
set -eu
role=${1:?sender or receiver}
session=${2:?absolute path to fresh demo directory}
port=${3:-28432}
case "$session" in /*) ;; *) echo "Use an absolute directory path"; exit 1;; esac
case "$port" in ''|*[!0-9]*) exit 1;; esac
repo="$(cd "$(dirname "$0")/.." && pwd)"
target="${CARGO_TARGET_DIR:-$repo/target}"
case "$target" in /*) ;; *) echo "Use absolute CARGO_TARGET_DIR"; exit 1;; esac
wallet="$target/release/continuon-wallet"
online="$target/release/continuon-wallet-online"
node="$target/release/examples/test_finish_node"
umask 077
unset CTN_TEST_LOSE_FINISH_REPLY
for program in "$wallet" "$online" "$node"; do
  if [ ! -x "$program" ]; then echo "Build the regtest binaries first (see guide)."; exit 1; fi
done
if [ "$role" = sender ]; then
  mkdir "$session"
  mkdir "$session/sender" "$session/exchange"
  "$wallet" new "$session/sender/wallet" --network regtest --genesis "$("$node" --genesis)"
  address=$("$wallet" address "$session/sender/wallet")
  "$node" "$session/sender/node" "$address" "$port" >"$session/sender/node.log" 2>&1 &
  pid=$!
  trap 'kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true' EXIT
  while ! grep -q '^READY$' "$session/sender/node.log" 2>/dev/null; do
    kill -0 "$pid" || { cat "$session/sender/node.log"; exit 1; }
    sleep 1
  done
  echo "Disposable regtest ready. In Window 2 run receiver command from guide."
  while [ ! -f "$session/exchange/address" ]; do sleep 1; done
  to=$(cat "$session/exchange/address")
  "$online" test-start "$session/sender/wallet" "$to" 1 0.1 0.0002 "$session/sender/plan" --port "$port"
  sleep 4
  "$online" test-challenge "$session/sender/wallet" "$session/sender/plan" --port "$port"
  cp "$session/sender/plan/challenge" "$session/exchange/challenge.tmp"
  mv "$session/exchange/challenge.tmp" "$session/exchange/challenge"
  echo "Wait for receiver proof in Window 2; then return here."
  while [ ! -f "$session/exchange/proof" ]; do sleep 1; done
  cp "$session/exchange/proof" "$session/sender/plan/proof"
  "$online" test-finish "$session/sender/wallet" "$session/sender/plan" --port "$port"
  sleep 4
  "$online" balance "$session/sender/wallet" --port "$port"
  touch "$session/exchange/finished"
  echo "Wait for recipient balance in Window 2, then press Enter to stop local node."
  read -r ignore
elif [ "$role" = receiver ]; then
  mkdir "$session/receiver"
  "$wallet" new "$session/receiver/wallet" --network regtest --genesis "$("$node" --genesis)"
  "$wallet" address "$session/receiver/wallet" >"$session/exchange/address.tmp"
  mv "$session/exchange/address.tmp" "$session/exchange/address"
  while [ ! -f "$session/exchange/challenge" ]; do sleep 1; done
  "$online" test-prove "$session/receiver/wallet" "$session/exchange/challenge" "$session/receiver/proof" --port "$port"
  cp "$session/receiver/proof" "$session/exchange/proof.tmp"
  mv "$session/exchange/proof.tmp" "$session/exchange/proof"
  while [ ! -f "$session/exchange/finished" ]; do sleep 1; done
  "$online" balance "$session/receiver/wallet" --port "$port"
else
  echo "Choose sender or receiver"; exit 1
fi
