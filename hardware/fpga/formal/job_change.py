#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""Check job replacement in Yosys, then replay two jobs on the UART pins in Icarus."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
RTL = ("pow_core.v", "pow_miner.v", "pow_uart.v", "control_inputs.v")
JOBS = (1 << 60, 2 << 60)
WINDOW = 3 * 75_000


def ports(i):
    """Connect the probes Yosys adds to each flattened lane. No changes to rtl/."""
    signals = {
        "header": f"header[{1152*i}+:1152]",
        "running": f"running[{i}]",
        "warmup": f"warmup[{9*i}+:9]",
        "valid": f"valid[{i}]",
        "counter": f"counter[{64*i}+:64]",
        "hit_counter": f"result[{64*i}+:64]",
        "hit_counter.i": "{64{header[%d]}}" % (1152*i),
    }
    return "".join(f",.\\miner.g_core[{i}].core.{name} ({net})\n" for name, net in signals.items())


def prove(tmp, lanes, fault=False):
    (tmp / "lanes.vh").write_text("".join(ports(i) for i in range(lanes)))
    sat = "sat -seq 1 -set-at 1 rst 1 -tempinduct -maxsteps 1 -prove ok 1 -verify"
    if fault:
        # Break one induction step from a state satisfying the invariant.
        # The pin simulation below separately demonstrates reachability.
        sat = ("sat -seq 2 -set-at 1 ok 1 -set-at 1 holding 1 -set-at 1 sending 1 "
               "-set-at 1 load 1 -set rst 0 -prove-skip 1 -prove ok 1 -falsify "
               "-show ok,holding,loaded,load")
    script = f"""read_verilog -formal {" ".join(RTL)}
chparam -set CORES {lanes} pow_uart
hierarchy -check -top pow_uart
proc
flatten
cd pow_uart
expose -input rst_q load job check
expose -cut w:miner.g_core*.core.hit_counter
expose miner.waiting miner.turn miner.waiting_counter miner.found hit_valid hit_counter
expose loaded loaded_check holding held message sending tx_bits tx_clocks
expose w:miner.g_core*.core.header w:miner.g_core*.core.warmup w:miner.g_core*.core.valid
expose w:miner.g_core*.core.running w:miner.g_core*.core.counter
cd ..
read_verilog -formal -DLANES={lanes} job_change.v
hierarchy -check -top job_change
proc
flatten
opt -full
simplemap
opt_merge
opt_clean
check -assert
{sat}
"""
    print(f"Yosys, lanes={lanes}, fault={fault}\n{sat}", flush=True)
    (tmp / "check.ys").write_text(script)
    run = subprocess.run([os.getenv("YOSYS", "yosys"), "-s", "check.ys"], cwd=tmp, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    marker = "SAT proof finished - model found: FAIL!" if fault else "Induction step proven: SUCCESS!"
    if run.returncode or marker not in run.stdout:
        raise SystemExit(f"Missing expected Yosys result {marker}\n{run.stdout}")
    for line in run.stdout.splitlines():
        if line.startswith(("Warning:", "Yosys ", "[base", "[induction", "Base case",
                            "Induction step", "SAT proof", "Found and reported", "End of script")):
            print(line)
        elif fault and line.lstrip().startswith(("1 \\", "2 \\")):
            print(line)


def serial(tmp, fault=False):
    # Two consecutive jobs differ in just one word, also their expected XOR receipts.
    data = b"".join(b"J" + bytes(24) + base.to_bytes(8, "little") + bytes(176) for base in JOBS)
    # Leave the line idle for another 435 bit times to receive several hits from job B.
    (tmp / "jobs").write_text("".join(f"0 {b:x}\n" for b in data) + f"1 {435:x}\n")
    subprocess.run(["iverilog", "-g2005", "-Wall", "-s", "tb_uart", "-Ptb_uart.CORES=3",
                    "-DWITNESS", "-o", "test", "tb_uart.v", *RTL], cwd=tmp, check=True)
    subprocess.run(["vvp", "-N", "test", "+in=jobs", "+out=responses"], cwd=tmp, check=True)
    data = bytes.fromhex((tmp / "responses").read_text())
    hits, stale, receipts = [0, 0], [], 0
    # The bench stops at a fixed time. Decode only complete nine-byte messages.
    # At three counters per clock over <75,000 clocks, the two ranges are disjoint.
    for i in range(0, len(data) - 8, 9):
        kind = data[i]
        value = int.from_bytes(data[i+1:i+9], "little")
        if kind == 0x4a and receipts < 2 and value == JOBS[receipts]:
            receipts += 1
        elif kind in (0x48, 0x4c) and receipts:
            if 0 <= value - JOBS[receipts - 1] < WINDOW:
                hits[receipts - 1] += 1
            elif receipts == 2 and 0 <= value - JOBS[0] < WINDOW:
                stale.append(hex(value))
            else:
                raise SystemExit(f"Unexpected counter {value:#x}")
        else:
            raise SystemExit(f"Unexpected message {kind:#x} {value:#x}")
    print(f"Icarus, fault={fault}, receipts={receipts}, hits={hits}, stale={stale}")
    if receipts != 2 or not all(hits) or bool(stale) != fault:
        raise SystemExit("Expected hits for each job and a stale hit only with the fault")


def main():
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        for name in RTL[:3]:
            shutil.copyfile(HERE.parent / "rtl" / name, tmp / name)
        for name in ("control_inputs.v", "job_change.v"):
            shutil.copyfile(HERE / name, tmp / name)
        shutil.copyfile(HERE.parent / "sim/tb_uart.v", tmp / "tb_uart.v")
        for n in (1, 3):
            prove(tmp, n)
        serial(tmp)

        # Negative control in the scratch copy only. Preserve the held hit across load.
        path = tmp / "pow_uart.v"
        source = path.read_text()
        clear = "loaded_check <= check;\n                holding <= 1'b0;"
        if source.count(clear) != 1:
            raise SystemExit("Update the load-time fault injection for the current UART")
        path.write_text(source.replace(clear, "loaded_check <= check;"))
        prove(tmp, 3, fault=True)
        serial(tmp, fault=True)
        print("PASS. Both proofs and serial runs gave the expected results.")


if __name__ == "__main__":
    main()
