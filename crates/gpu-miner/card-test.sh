#!/usr/bin/env bash
# First test of a graphics card: compares it with the processor, measures its speed and power for
# five minutes, and mines a few blocks and pool shares on a local test network whose coins are
# worthless. docs/gpu-miner.md, section 1 explains it.
#
#   bash card-test.sh [commit]         on a computer that you own, or have rented where mining is allowed
#   bash card-test.sh --hours 8 [commit]   the same, and then it mines for 8 hours in a pool on a test
#                                      network with a real difficulty. It asks you once for your yes
#   bash card-test.sh --try [commit]   without a card: tests on the processor and skips the measurement
#
# It needs Linux and the root user, as in a rented container. It asks for no key and no password,
# and sends nothing anywhere. It installs packages, so do not use it on a computer that you care about.
set -uo pipefail

TRY=
[ "${1:-}" = --try ] && { TRY=1; shift; }
HOURS=
if [ "${1:-}" = --hours ]; then
  HOURS=${2:-}
  [[ "$HOURS" =~ ^([1-9]|1[0-9]|2[0-3])$ ]] && [ -z "$TRY" ] || { echo "--hours needs a number from 1 to 23, and a card"; exit 1; }
  shift 2
fi
COMMIT=${1:-main}
REPO=${CONTINUON_REPO:-https://github.com/continuon-org/core}
RUST=1.100.1
SECONDS_TO_MEASURE=300
# A directory of its own: old test data in it is deleted.
WORK=$(realpath -m "${CARD_TEST_DIR:-$HOME/card-test}")
LOG=$WORK/log.txt
RESULT=$WORK/result.txt
PIDS=()

mkdir -p "$WORK" && cd "$WORK" || exit 1
# Old data of the test network would make the second run a different test.
rm -rf net pool wallet.txt pool-seen-*.json watts.csv long
: > "$LOG"
: > "$RESULT"

say() { echo "$*" | tee -a "$RESULT"; }

finish() {
  local code=$?
  trap - EXIT
  [ ! -s long/mined.jsonl ] || say "$(python3 -I - long/mined.jsonl long/watts.csv <<< "$SUMMARY" 2>&1)"
  for pid in ${PIDS[@]+"${PIDS[@]}"}; do kill "$pid" 2>/dev/null; done
  echo
  echo "===== COPY FROM HERE ====="
  cat "$RESULT"
  [ "$code" = 0 ] || { echo "--- end of the log ---"; tail -n 30 "$LOG"; }
  echo "===== TO HERE ====="
  echo "If this computer is rented, end the rental now."
  exit "$code"
}
trap finish EXIT
trap 'exit 130' INT TERM

# Runs one step with its output in the log, and stops at the first failure.
step() {
  local name=$1
  shift
  echo "[$(date -u +%H:%M:%S)] $name"
  echo "=== $name" >> "$LOG"
  "$@" >> "$LOG" 2>&1 || { say "FAILED: $name"; exit 1; }
}

# Waits until something listens on a port of this computer.
listens() {
  for _ in $(seq 60); do
    (exec 3<> "/dev/tcp/127.0.0.1/$1") 2>/dev/null && return
    sleep 0.5
  done
  echo "nothing listens on port $1"
  return 1
}

install() {
  export DEBIAN_FRONTEND=noninteractive
  apt-get update && apt-get install -y build-essential ca-certificates curl git ocl-icd-libopencl1 ${TRY:+pocl-opencl-icd} ${HOURS:+python3}
}

# A container often gets the driver's library without the file that names it.
name_driver() {
  mkdir -p /etc/OpenCL/vendors
  ls /etc/OpenCL/vendors/*nvidia* 2>/dev/null || echo libnvidia-opencl.so.1 > /etc/OpenCL/vendors/nvidia.icd
}

rust() {
  command -v rustup || curl --proto '=https' --tlsv1.2 -fsSL https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain none
  # shellcheck disable=SC1091
  [ ! -f "$HOME/.cargo/env" ] || . "$HOME/.cargo/env"
  rustup toolchain install "$RUST" --profile minimal
}

code() {
  [ -d core ] || git init -q core
  git -C core fetch --depth 1 "$REPO" "$COMMIT" && git -C core checkout -q --force --detach FETCH_HEAD
}

build() {
  (cd core && cargo "+$RUST" build --release --locked -p pow-gpu -p devnet -p wallet -p mining-pool -p gpu-miner ${HOURS:+-p node-cli -p mine})
}

# What the long test has measured, also if it ends early.
SUMMARY=$(cat << 'PYTHON'
import json, statistics, sys

events = []
for line in open(sys.argv[1]):
    try:
        events.append(json.loads(line))
    except ValueError:
        pass  # A last line that was cut off.
status = [e for e in events if e.get("event") == "status"]
points = [(e["unix_time"], e["hashes"]) for e in status if isinstance(e.get("hashes"), int)]
hours, speeds = [], []
for time, hashes in points:
    if not hours or time - hours[-1][0] >= 3600:
        hours.append((time, hashes))
for (t0, h0), (t1, h1) in zip(hours, hours[1:]):
    speeds.append((h1 - h0) / (t1 - t0) / 1e9)
if len(points) > 1 and points[-1][0] > points[0][0]:
    time = points[-1][0] - points[0][0]
    hashes = points[-1][1] - points[0][1]
    print(f"long test: {hashes / time / 1e9:.3f} GH/s on average over {time / 3600:.2f} hours")
if speeds:
    print("each hour: " + ", ".join(f"{speed:.3f}" for speed in speeds) + " GH/s")
if status:
    print(f"blocks {status[-1]['blocks']}, accepted shares {status[-1]['shares']}")
refused = [e.get("reason") for e in events if e.get("event") == "share" and not e.get("accepted")]
print(f"refused shares {len(refused)}: {sorted(set(map(str, refused)))}")
for event in events:
    if event.get("event") in ("warning", "error"):
        print(json.dumps(event)[:500])
if status:
    print(f"last state: {status[-1]['state']} ({status[-1]['reason']})")
watts, heat = [], []
for line in open(sys.argv[2]):
    try:
        w, t = (float(x) for x in line.split(","))
    except ValueError:
        continue
    watts.append(w)
    heat.append(t)
if watts:
    print(f"median {statistics.median(watts):.0f} W, highest {max(heat):.0f} degrees C")
PYTHON
)

# The owner's yes comes early, so that nobody has to wait for it. The difficulty follows the card's speed.
ask_owner() {
  mkdir long
  # The permission is for one computer, and a container often has no name of its own.
  grep -qs '.\{32\}' /etc/machine-id || tr -d - < /proc/sys/kernel/random/uuid > /etc/machine-id || return 1
  python3 -I core/tools/genesis-beacon/testnet.py --name testnet-rehearsal-card --hashrate 3000000000 --safety 1 \
    --opens "$(date -u -d '+10 minutes' +%Y-%m-%dT%H:%M:%SZ)" > long/network.json || return 1
  local watts
  watts=$(nvidia-smi --query-gpu=power.limit --format=csv,noheader,nounits | head -n 1 | cut -d. -f1)
  echo "To mine for $HOURS hours, the miner needs your yes. The coins have no value."
  "$bin/continuon-mine" allow --dir "$WORK/long/mine" --network long/network.json --card-watts "$watts" --hours 24
}

# Mines like a miner on the testnet: a node, a pool and the one command.
mine_long() {
  "$bin/continuon-node" run "$WORK/long/node" --network long/network.json --rpc-port 19342 >> "$LOG" 2>&1 &
  PIDS+=($!)
  step "Start a node for the long test" listens 19342
  "$bin/continuon-pool" run "$WORK/long/pool" 19343 19342 >> "$LOG" 2>&1 &
  PIDS+=($!)
  step "Start a pool for the long test" listens 19343
  nvidia-smi --query-gpu=power.draw,temperature.gpu --format=csv,noheader,nounits -l 10 > long/watts.csv 2>> "$LOG" &
  PIDS+=($!)
  "$bin/continuon-mine" start --dir "$WORK/long/mine" --pool 19343 --node-port 19342 > long/mined.jsonl 2>> "$LOG" &
  local miner=$!
  PIDS+=("$miner")
  local end=$((SECONDS + HOURS * ${SECONDS_IN_AN_HOUR:-3600}))
  echo "It mines until $(date -u -d "+$HOURS hours" +%H:%M) UTC. Do not end the rental before that."
  while [ "$SECONDS" -lt "$end" ]; do
    sleep 5
    kill -0 "$miner" 2>/dev/null || { say "FAILED: the miner ended early"; exit 1; }
  done
  # It checks the pool's log at the end.
  step "Stop the miner" "$bin/continuon-mine" stop --dir "$WORK/long/mine"
  wait "$miner" || { say "FAILED: the miner ended with an error"; exit 1; }
}

echo "This takes about 15 to 25 minutes${HOURS:+, and then $HOURS hours}. Leave this window open: closing it ends the test."
say "card-test, $(date -u +%Y-%m-%dT%H:%MZ)${TRY:+, WITHOUT A CARD}"
if [ -z "$TRY" ]; then
  command -v nvidia-smi > /dev/null || { say "FAILED: this computer shows no NVIDIA card (no nvidia-smi)"; exit 1; }
  say "$(nvidia-smi --query-gpu=name,driver_version,power.limit,power.default_limit,clocks.max.graphics --format=csv)"
  step "Name the card's driver for OpenCL" name_driver
fi
say "processor: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | xargs), $(nproc) threads"

step "Install packages" install
step "Install Rust" rust
# shellcheck disable=SC1091
[ ! -f "$HOME/.cargo/env" ] || . "$HOME/.cargo/env"
step "Get the code" code
say "commit: $(git -C core rev-parse HEAD)"
step "Build (the longest step)" build
bin=$WORK/core/target/release

[ -z "$HOURS" ] || ask_owner || { say "FAILED: no permission to mine"; exit 1; }

say "$("$bin/pow-gpu" list 2>&1)"
step "Compare the card with the processor" "$bin/pow-gpu" check
say "PASSED: the card computes the same hashes as the processor"

if [ -z "$TRY" ]; then
  # Every card, because the first one of OpenCL need not be number 0 here.
  nvidia-smi --query-gpu=index,power.draw,temperature.gpu,clocks.gr --format=csv,noheader,nounits -l 1 > watts.csv 2>> "$LOG" &
  meter=$!
  PIDS+=("$meter")
  step "Measure the speed for $((SECONDS_TO_MEASURE / 60)) minutes" "$bin/pow-gpu" bench --seconds "$SECONDS_TO_MEASURE"
  kill "$meter" 2>/dev/null
  say "$(grep -E 'GH/s|hashes in' "$LOG")"
  # The median leaves out the seconds before and after the work.
  middle() { grep "^$1," watts.csv | cut -d, -f"$2" | tr -d ' ' | grep -E '^[0-9.]+$' | sort -n | awk '{ v[NR] = $1 } END { print NR ? v[int((NR + 1) / 2)] : "unknown" }'; }
  cut -d, -f1 watts.csv | sort -un | while read -r card; do
    say "card $card, median while measuring: $(middle "$card" 2) W, $(middle "$card" 3) degrees C, $(middle "$card" 4) MHz ($(grep -c "^$card," watts.csv) readings)"
  done
fi

"$bin/continuon-devnet" run "$WORK/net" >> "$LOG" 2>&1 &
PIDS+=($!)
step "Start a node" listens 19332
genesis=1ce1c3569331b2e18dc02c15bc65163edba6048f3d095e7894cf938d50560ad3
step "Make a wallet for worthless test coins" "$bin/continuon-wallet" new wallet.txt --network regtest --genesis "$genesis"
address=$("$bin/continuon-wallet" address wallet.txt | grep -oE 'rctn1[a-z0-9]+' | head -n 1)

device=()
[ -z "$TRY" ] || device=(--device 0)
mine() { "$bin/continuon-gpu-miner" mine --to "$address" --max-hashes 16777216 ${device[@]+"${device[@]}"} "$@"; }
step "Mine 100 blocks alone" mine --solo --count 100
# The miner also ends without an error when it reaches its limit of hashes.
enough() { [ "$(grep -cE "$1" "$LOG")" -ge 100 ] || { echo "only $(grep -cE "$1" "$LOG") found"; return 1; }; }
step "Count the blocks" enough '^Block [0-9]+: active'
say "PASSED: mined 100 blocks alone"

"$bin/continuon-pool" run "$WORK/pool" >> "$LOG" 2>&1 &
PIDS+=($!)
step "Start a pool" listens 19333
step "Mine 100 shares in the pool, and check its log" mine --pool 19333 --count 100
step "Count the shares" enough '^Share accepted'
say "PASSED: mined 100 shares in a pool, and its log is right"
if [ -n "$HOURS" ]; then
  mine_long
  say "PASSED: mined for $HOURS hours on end"
fi
say "ALL PASSED"
