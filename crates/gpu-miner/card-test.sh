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
# The longest time without a new hash in the long test, in seconds.
IDLE_LIMIT=300
# A directory of its own: old test data in it is deleted, except results.
WORK=$(realpath -m "${CARD_TEST_DIR:-$HOME/card-test}")
LOG=$WORK/log.txt
RESULT=$WORK/result.txt
PIDS=()

mkdir -p "$WORK" && cd "$WORK" || exit 1
# A closed window does not always end the test, so a second start must not harm the first. The programs
# that the first one started hold the lock too, and need some seconds to stop.
exec 9>> lock
flock -w 20 9 || { echo "Another run of this test still goes on here, or its programs do. So far:"; cat "$RESULT"; exit 1; }
if [ -s result.txt ]; then
  old=old-$(date -u +%Y%m%dT%H%M%SZ)
  mkdir "$old" && mv result.txt "$old" || exit 1
  for file in log.txt watts.csv long; do [ ! -e "$file" ] || mv "$file" "$old" || exit 1; done
  echo "The results of the run before are in $WORK/$old"
fi
# Old data of the test network would make the second run a different test.
rm -rf net pool wallet.txt pool-seen-*.json watts.csv long
: > "$LOG"
: > "$RESULT"

say() { echo "$*" | tee -a "$RESULT"; }

finish() {
  local code=$?
  trap - EXIT
  [ ! -s long/mined.jsonl ] || say "$(summary)"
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

# What the long test has measured, also if it ends early. With "now", only one line for the time so far.
SUMMARY=$(cat << 'PYTHON'
import collections, json, statistics, sys

HOUR = 3600
events = []
for line in open(sys.argv[1]):
    try:
        events.append(json.loads(line))
    except ValueError:
        pass  # A last line that was cut off.
status = [e for e in events if e.get("event") == "status"]
points = [(e["unix_time"], e["hashes"]) for e in status if isinstance(e.get("hashes"), int)]
cards = collections.defaultdict(list)
for line in open(sys.argv[2]):
    try:
        card, watts, heat = (float(x) for x in line.split(","))
    except ValueError:
        continue
    cards[int(card)].append((watts, heat))


def speed(start, end):
    return (end[1] - start[1]) / (end[0] - start[0]) / 1e9


# Full hours, counted from the first reading, and then the rest.
marks = points[:1]
for point in points:
    if point[0] >= points[0][0] + len(marks) * HOUR:
        marks.append(point)
speeds = [f"{speed(a, b):.3f}" for a, b in zip(marks, marks[1:])]
if points and points[-1][0] - marks[-1][0] >= HOUR / 60:
    rest = points[-1][0] - marks[-1][0]
    speeds.append(f"{speed(marks[-1], points[-1]):.3f} in the last {rest / HOUR * 60:.0f} minutes")
state = f"{status[-1]['state']} ({status[-1]['reason']})" if status else "unknown"
average = "no speed yet"
if len(points) > 1 and points[-1][0] > points[0][0]:
    hours = (points[-1][0] - points[0][0]) / HOUR
    average = f"{speed(points[0], points[-1]):.3f} GH/s on average over {hours:.2f} hours"
if sys.argv[3:] == ["now"]:
    heat = ", ".join(f"{readings[-1][1]:.0f}" for readings in cards.values())
    print(f"{average}, last hour {speeds[-1] if speeds else 'unknown'}, {state}, {heat} degrees C")
    sys.exit()
print(f"long test: {average}")
print(f"each hour: {', '.join(speeds)} (GH/s)")
if status:
    print(f"blocks {status[-1]['blocks']}, accepted shares {status[-1]['shares']}")
refused = [e.get("reason") for e in events if e.get("event") == "share" and not e.get("accepted")]
print(f"refused shares {len(refused)}: {sorted(set(map(str, refused)))}")
for event in events:
    if event.get("event") in ("warning", "error"):
        print(json.dumps(event)[:500])
print(f"last state: {state}")
for card, readings in cards.items():
    watts, heat = zip(*readings)
    print(f"card {card}, long test: median {statistics.median(watts):.0f} W, highest {max(heat):.0f} degrees C")
PYTHON
)
summary() { python3 -I - long/mined.jsonl long/watts.csv "$@" <<< "$SUMMARY" 2>&1; }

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
  "$bin/continuon-mine" allow --dir "$WORK/long/mine" --network long/network.json --pool 19343 --card-watts "$watts" --hours 24 || return 1
  echo "Thank you. It now goes on by itself until about $(date -u -d "+$((HOURS * 60 + 10)) minutes" +%H:%M) UTC, and it is $(date -u +%H:%M) UTC now."
  echo "A rental does not end by itself: come back then, and end it."
}

# Mines like a miner on the testnet: a node, a pool and the one command.
mine_long() {
  "$bin/continuon-node" run "$WORK/long/node" --network long/network.json --rpc-port 19342 >> "$LOG" 2>&1 &
  local node=$!
  PIDS+=("$node")
  step "Start a node for the long test" listens 19342
  "$bin/continuon-pool" run "$WORK/long/pool" 19343 19342 >> "$LOG" 2>&1 &
  local pool=$!
  PIDS+=("$pool")
  step "Start a pool for the long test" listens 19343
  nvidia-smi --query-gpu=index,power.draw,temperature.gpu --format=csv,noheader,nounits -l 10 > long/watts.csv 2>> "$LOG" &
  PIDS+=($!)
  "$bin/continuon-mine" start --dir "$WORK/long/mine" --node-port 19342 > long/mined.jsonl 2>> "$LOG" &
  local miner=$!
  PIDS+=("$miner")
  local start=$SECONDS told=0 before='' hashes grown=$SECONDS name
  while [ $((SECONDS - start)) -lt $((HOURS * 3600)) ]; do
    sleep 5
    for name in miner node pool; do
      kill -0 "${!name}" 2>/dev/null || { say "FAILED: the $name ended early"; exit 1; }
    done
    # Programs that run are not enough: a miner that waits for something keeps the card idle.
    hashes=$(grep -oE '"hashes": *[0-9]+' long/mined.jsonl | tail -n 1)
    [ "$hashes" = "$before" ] || { before=$hashes; grown=$SECONDS; }
    [ $((SECONDS - grown)) -lt "$IDLE_LIMIT" ] || { say "FAILED: no new hashes for $IDLE_LIMIT seconds"; exit 1; }
    if [ $(((SECONDS - start) / 3600)) -gt "$told" ]; then
      told=$(((SECONDS - start) / 3600))
      say "$(date -u +%H:%M) UTC, hour $told of $HOURS: $(summary now)"
    fi
  done
  # It checks the pool's log at the end.
  step "Stop the miner" "$bin/continuon-mine" stop --dir "$WORK/long/mine"
  wait "$miner" || { say "FAILED: the miner ended with an error"; exit 1; }
}

echo "This takes about 15 to 25 minutes${HOURS:+, and then $HOURS hours}. Leave this window open: closing it can end the test."
echo "If you lose the window, the result is in $RESULT"
[ -z "$HOURS" ] || echo "WAIT FOR A QUESTION: in about 5 to 10 minutes it asks for your yes, and without it nothing goes on."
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
