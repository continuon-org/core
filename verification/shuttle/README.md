# Worker handoff schedules

Run `python3 -I verification/shuttle/check.py` from the repository root. This optional test needs
Python 3, Cargo and cargo-deny. With all locked dependencies cached, set `CARGO_NET_OFFLINE=true`.
The runner builds a temporary project with its own [lockfile](Cargo.lock), checks its licences
against [deny.toml](../../deny.toml) before compilation and discards the project on exit.

[The extractor](extract.rs) reads [engine.rs](../../crates/gpu-miner/src/engine.rs) on each run.
It selects whole Rust declarations and methods by name and rejects missing or ambiguous matches.
[The test](handoff.rs) gives those routines Shuttle locks, synthetic solo work, a poll that supplies
no new tip and a submission stub. No GPU, mining or network connection is needed.

* The worker starts A. The source offers B while the worker finishes A. For both orderings, the
  queue must retain A's original result. B must survive exactly when it has a different parent.
  Two-task depth-first search runs to exhaustion for each parent case.
* A third task runs `serve_node` in 1,024 sampled executions per case, with seed 42. It must
  deliver A once, even during shutdown. Before the race, the driver wakes the waiting task at
  logical 249 ms and 250 ms. The first wake must request another millisecond, the second must
  poll once. Shuttle-std 0.1.7 ignores the duration in `wait_timeout`. Keep real timeout tests too.
* The driver separately removes the parent guard, moves shutdown ahead of dequeue and polls
  a millisecond early in temporary copies. Each [saved schedule](schedules.txt) must reproduce
  the intended failure, and a fresh search must find the same schedule. Review the control sites
  and schedules after changing the engine, timing or Shuttle version. The runner never updates them.

These checks cover the selected routines with stubbed I/O. They do not establish full-engine
correctness, operating-system timing, real submission success or progress on infinite schedules.
