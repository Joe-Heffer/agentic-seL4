# First live prover run, 25 December 2026

Issue [#60](https://github.com/Joe-Heffer/agentic-seL4/issues/60). The dev suite is not held out, so nothing here is evidence for `AI2`.

**Do not quote the attempt-level figures in `summary.json`.** An Isabelle server broke during the run, and 26 of the 81 attempts were recorded as failures without being checked. See [Server fault](#server-fault).

## Set-up

| Item | Value |
| --- | --- |
| Commit | `1ac64697365e12a303c7511fa1a37b1980984945`, no uncommitted changes |
| Model | `anthropic/claude-opus-5.6` through OpenRouter, restricted to Anthropic as host |
| Prices | $4 input and $20 output per 1M tokens |
| Request settings | At most 8000 tokens per reply, no `temperature` or `seed`, default reasoning effort |
| Isabelle | Isabelle2025-2, two Docker workers, session `Agentic_seL4` |
| Hardware | Cloud container, 4 CPUs (Intel Xeon, 2.10 GHz), no GPU |
| Limit agreed | $5 for the first run, tests included; `--max-run-cost 4.9` |

The command is in [`proofs/prover/README.md`](../../../../proofs/prover/README.md#running-with-a-live-model), with a limit of 4.9.

## Result

All 27 obligation and configuration pairs finished, for $1.08.

| Configuration | Solved | Cost |
| --- | --- | --- |
| `single_no_rag` | 4 of 9 | $0.09 |
| `parallel_4_no_rag` | 5 of 9 | $0.39 |
| `sketcher_parallel_4_rag` | 7 of 9 | $0.60 |

A separate test with a $0.06 limit stopped after 3 obligations and $0.02, because the next call could have cost $0.043.

## Server fault

From `DEV-06` of the second configuration, one of the two workers answered every check with `java.lang.IllegalStateException: Timer already cancelled.` Stopping a session had killed a timer that all sessions on that server share. The errors were counted as failed attempts in the category `other`: 8 in `parallel_4_no_rag` and 18 in `sketcher_parallel_4_rag`. `single_no_rag` was not affected.

The 26 saved proofs were checked again afterwards, without Nitpick or Sledgehammer and at no model cost. [`recheck.json`](recheck.json) has the results: 18 are correct. The solved counts above do not change, because each obligation concerned was also solved by another attempt. The pass rates, failure taxonomy and sketch validity are wrong, and the cost of the last configuration is probably too high, because correct proofs were rejected and tried again. No `AI4` or `AI6` measurement is recorded from this run for that reason. The [repeat run](../2026-12-25-dev-opus-5.6-repeat/notes.md) replaces them.

## Failures the mock did not show

* Attempts imported only `Main`, so no obligation that uses the project’s definitions could have been proved.
* The server fault above.
* `DEV-01` is false as stated. Nitpick finds a counterexample: a `Buffer` with no clearance has an effective clearance equal to its label.
* `DEV-07` appears to be false as stated. Its premises restrict only the capabilities that `pd` holds in `s_new`, and the conclusion covers every holder. Nitpick found no counterexample within its time limit, so this rests on reading the statement. With both excluded, the last configuration solved all seven others.
* The model often says when a statement looks false, in a comment or with `oops`. The harness records that as a failed proof or an audit failure.
* Without retrieved premises the model guesses definitions, such as `descends_def`, which does not exist.
