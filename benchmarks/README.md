# Benchmarks

Performance measurements for metrics P1 (revocation latency) and P2 (IPC and end-to-end overhead against Firecracker and gVisor). Methods are defined in [metrics.md](../docs/project/metrics.md#performance).

There are no measurements yet, and the programs that take them are not written (issue #70). They will run on a [Raspberry Pi 4](../docs/proposals/performance-hardware.md), which has not been bought yet. What is here:

| Path | Contents |
| --- | --- |
| [`sandbox/configurations.toml`](sandbox/configurations.toml) | What to measure, with which parameters and how many runs |
| [`sandbox/results.py`](sandbox/results.py) | Checks raw results against that list, and prints the median and 99th percentile |
| `results/` | Raw results |

For each run:

* put the raw results in `results/`, named `YYYY-MM-DD-<what>.json`, in the format that `results.py` describes, then run `python3 benchmarks/sandbox/results.py`;
* record each headline figure as a `[[measurement]]` entry in [`project/plan.toml`](../project/plan.toml), pointing at the results file;
* note the hardware, seL4 configuration and commit for every run.

Timings from QEMU are not representative, so `results.py` rejects them.

## Proving benchmarks

* [`proving/dev_suite.toml`](proving/dev_suite.toml): frozen stratified obligations from `Agentic_Model` and `Agentic_Invariants` for evaluating the AI proof orchestrator ([`proofs/prover/`](../proofs/prover/)). Run with `python3 -m proofs.prover eval --suite benchmarks/proving/dev_suite.toml --mock`.
* [`proving/holdout_suite.toml`](proving/holdout_suite.toml): 24 held-out lemmas from l4v and the Archive of Formal Proofs for metric AI2, named but not quoted. [`proving/holdout.toml`](proving/holdout.toml) keeps them out of premise search. The [protocol](../docs/proposals/holdout-protocol.md) sets the rules for reporting.
