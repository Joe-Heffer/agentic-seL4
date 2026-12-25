# Repeat of the live prover run, 25 December 2026

This repeats the [first live run](../2026-12-25-dev-opus-5.6/notes.md) after broken Isabelle servers were handled. The dev suite is not held out, so nothing here is evidence for `AI2`.

## Set-up

| Item | Value |
| --- | --- |
| Commit | `b165b4d37beacd70cb4ce0d1dac765aff3a69db4`, no uncommitted changes |
| Limit | `--max-run-cost 2` |

The model, prices, request settings, hardware and Isabelle set-up are those of the first run.

## Result

All 27 obligation and configuration pairs finished, for $0.76. No attempt was affected by a server fault.

| Configuration | Solved | Attempts | Rejected | Cost | Cost per solved obligation |
| --- | --- | --- | --- | --- | --- |
| `single_no_rag` | 4 of 9 | 9 | 5 | $0.10 | $0.024 |
| `parallel_4_no_rag` | 5 of 9 | 36 | 19 | $0.39 | $0.077 |
| `sketcher_parallel_4_rag` | 7 of 9 | 19 | 12 | $0.28 | $0.040 |

Overall, 36 of 64 attempts were rejected. Costs are for model tokens only and leave out the machine that ran Isabelle.

* The solved counts are the same as in the first run. The last configuration cost less than half as much, because correct sketches were no longer rejected.
* All 12 rejected attempts of `sketcher_parallel_4_rag` were on `DEV-01`, which is false as stated, and `DEV-07`, which appears to be. It solved each of the other seven at the first attempt.
* That configuration adds both retrieval and a sketcher, so this run does not show which of them helped.
* One run of nine obligations is too small to rank the configurations with confidence.
