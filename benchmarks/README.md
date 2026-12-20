# Benchmarks

Performance measurements for metrics P1 (revocation latency) and P2 (IPC and end-to-end overhead against Firecracker and gVisor). Methods are defined in [metrics.md](../docs/project/metrics.md#performance).

Nothing here yet. When benchmarks exist:

* put harness code in this directory and raw results in `results/`, one file per run, named `YYYY-MM-DD-<what>.json`;
* record each headline figure as a `[[measurement]]` entry in [`project/plan.toml`](../project/plan.toml), pointing at the results file;
* note the hardware, seL4 configuration and commit for every run.

Timings from QEMU are not representative and should not be recorded as P1 or P2 results.
