---
name: prove-theorem
description: State and prove Isabelle/HOL theorems registered in project/plan.toml with Nitpick checks, non-vacuity witnesses, and provenance records. Use when formalising or proving a registered theorem in proofs/theories/.
---

# Prove a registered theorem

Workflow for stating and proving a `[[theorem]]` entry in `project/plan.toml`. `proofs/audit.py` matches theorems by name and checks axiom/sorry hygiene and that statements do not change unnoticed, **not** whether a statement matches the specification — semantic fidelity is your responsibility.

Theorems not yet proved are stated in `proofs/theories/skeleton/`, with `sorry` in the lemmas they rest on. Start there: its [README](../../../proofs/theories/skeleton/README.md) says which lemmas are open and when a file can move to `proofs/theories/`.

## Workflow

### 1. Ground the statement before writing Isabelle

* Read the `[[theorem]]` entry in `project/plan.toml` (`theory`, `name`, `invariant`, `dynamic_policy`, `witness`).
* Read the corresponding invariant in `docs/spec/sandbox.md` and the matching transition in `sandbox/model/agentic_model/monitor.py`.
* Check `docs/spec/proofs.md` for session structure and l4v/AFP conventions.

### 2. Check for counterexamples first

* State the theorem in `proofs/theories/<theory>.thy` without weakening the specification.
* Run Nitpick on the goal before investing in a proof. Write the statement with `sorry` as its proof and run `python3 -m proofs.prover check <file> --nitpick`. The check still fails because of the `sorry`; look at whether it reports a counterexample. Investigate any counterexample against the Python reference model rather than patching around it.

* For a statement about confidentiality, first run `python3 sandbox/model/leak_search.py`. If it finds a leak, stop and report it. Finding none is not evidence enough to skip the proof.

### 3. Prove cleanly

* For a theory that imports other project theories, use `python3 -m proofs.prover watch <theory> --once` in place of `check`. It keeps the imports in saved heaps, and names the line of a command that does not finish within `--command-timeout` seconds (10 by default).
* Check each attempt with `python3 -m proofs.prover check <file>` (`--json` for structured output). It lists the errors by line with the goals that remain, and reuses a running server, so it is quicker than `make check-proofs`. Exit code 3 means the time limit passed, not that the proof is wrong.
* Add `--sledgehammer` to search for a proof of each open goal. Check a suggestion again after pasting it in.
* Put helper lemmas in a scratch file outside `proofs/theories/` that imports the theory under development; a fragment without a `theory` header imports `Agentic_Invariants`.
* Run `python3 -m proofs.prover stop-server` when finished.

* Add **no axioms** (`axiomatization`, `oracle`, `quick_and_dirty`, `Skip_Proof`, or ML equivalents) and leave **no `sorry` or `oops`**.
* **Never weaken a statement or add an assumption** to make a proof succeed. If the statement as specified is unprovable or needs an extra precondition, stop and report the gap for human review.

### 4. Supply a non-vacuity witness for dynamic-policy theorems (V4)

* If `dynamic_policy = true` in `project/plan.toml`, prove the declared `witness` lemma in the same theory showing a reachable, non-trivial state satisfying the theorem's premises, with no `sorry` or `oops`.

### 5. Show that the statement says enough

* Write every hypothesis under `assumes`, and use only `fixes`, `assumes` and `shows`. For each hypothesis, find a counterexample that drops it and keeps the others, and use it to prove a `needed_<hypothesis>` lemma in `Agentic_Checks.thy`: `"\<not> (\<forall>variables. other hypotheses \<longrightarrow> conclusion)"`. The audit prints the text it expects. List the lemmas under `[theorem.hypotheses]` in `project/plan.toml`, keyed by the hypothesis exactly as written. If you cannot find a counterexample, try to prove the theorem without that hypothesis.
* Restate the theorem and its witness in `proofs/theories/Agentic_Checks.thy` as `check_<name>`, proved with `by (fact <name>...)`. Add them and the `needed_` lemmas to the `@{thms ...}` list there, and add a `check_statement` call.
* Add errors to `proofs/planted_errors.toml` for each transition and definition the theorem relies on, and run `make check-planted`. If one is not caught, the theorem does not constrain that definition: report it.
* Run `make statements` once the theorem is marked `proved`. If an existing file in `proofs/statements/` changes, say so and why in the pull request, because a person must review it.

### 6. Verify in Isabelle and with the auditor

```sh
make check-proofs   # Isabelle2025-2 session check (quick_and_dirty=false)
make check-planted  # every deliberate error is caught
make audit-proofs   # axiom, sorry, non-vacuity, statement and provenance audit
```

### 7. Record provenance and update the register

* If `proved_by` is `"ai-assisted"` or `"ai-auto"`, add `proofs/provenance/<theorem-id>.toml` following `proofs/provenance/README.md` (`theorem`, `model`, `prompt`, `tool_version`, unquoted `date`, plus optional `cost_usd` and `human_minutes`).
* Update the `[[theorem]]` entry's `status` (`stated` or `proved`) and `proved_by` in `project/plan.toml`.
* Regenerate the progress report and run the fast test suite:

```sh
make progress
make test
```

## Stop and ask a human when

* A theorem statement appears false, vacuous, or requires extra hypotheses not in `docs/spec/sandbox.md`.
* The Python reference model (`monitor.py`) disagrees with `docs/spec/sandbox.md` or the formalised Isabelle transition.
