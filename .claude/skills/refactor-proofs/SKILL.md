---
name: refactor-proofs
description: Restructure, shorten or generalise Isabelle/HOL proofs in proofs/theories/ without changing what the registered theorems say. Use when removing duplication, introducing a locale or lifting rule, renaming lemmas, splitting theories, or cleaning up proof style. To prove something new, use prove-theorem instead.
---

# Refactor Isabelle proofs

A refactoring changes how something is proved, never what is proved. Isabelle confirms that the new proof is valid. `python3 -m proofs.statements` confirms that the theorem, its witness and the definitions behind them still have their approved text.

## Rules

* **Never run `python3 -m proofs.statements --update` during a refactoring** to make a failure go away. If a statement or definition has to change, stop and ask a human.
* **One kind of change per commit.** Keep a move or rename apart from a rewrite, so that each diff can be read.
* **Do not merge the models** in `Agentic_Semantics.thy`, `Agentic_Dynamic_Flow.thy` and `Agentic_Flow_System.thy`. Their differences are open design questions in `docs/spec/proofs.md`.
* **Leave the frozen benchmarks alone.** `benchmarks/proving/` names constants from the theories.

## Workflow

### 1. Record a baseline

```sh
make audit-proofs     # statements, style and axioms
make check-proofs     # note the session's elapsed time
make check-skeleton   # note the number of sorry placeholders
```

### 2. Choose what to change

Generalise at the third copy, not the second. Prefer the first of these that works:

| Repetition | Tool |
| --- | --- |
| The same fact, specialised | Attributes: `fact[OF ...]`, `fact[where x = ...]` |
| The same list of `simp` rules | `lemmas name = ...`, or `named_theorems` if several theories add to it |
| The same case split and `auto` call | One introduction or elimination rule that does the split |
| The same preservation proof for many operations | A lifting lemma about any function that leaves the relevant fields alone |
| The same argument for different models | A `locale`, interpreted once for each model |

Lines saved are a guide, not the goal. Stop if the shorter proof is slower, or harder to repair when a definition changes.

### 3. Change one thing at a time

* Try the new form in a scratch file first: `python3 -m proofs.prover check <file>`.
* Add `--sledgehammer` to look for a shorter proof of a goal whose proof you replaced with `sorry`. Prefer a suggestion that uses `simp`, `auto` or `blast` with few facts. Avoid `smt`, and `metis` with a long list of facts.
* Use `auto` only to finish a goal. Name every variable that the proof mentions.
* Prove the general result, then derive each old lemma from it under its old name. Remove the old name in a later commit, once nothing uses it.
* Run `python3 -m proofs.lint` for lemmas that nothing uses. A warning is a question: some results are meant for readers, and some skeleton lemmas are waiting for the proofs that will use them.

### 4. Verify

```sh
make audit-proofs
make check-proofs
make check-skeleton
make progress && make test
```

* `python3 -m proofs.statements` must report 0 differences.
* The number of `sorry` placeholders must not rise.
* If the session is clearly slower than the baseline, find the cause before going on.

### 5. Record the change

* If you rewrote an AI-assisted proof, update its record in `proofs/provenance/`.
* If you introduced a known technique, add the earlier work to `docs/related-work.md`, and look up the citation.
* In the commit message, say what was duplicated, what replaced it, and the build time before and after.

## Stop and ask a human when

* A registered statement, witness or definition would have to change.
* A lemma turns out to be false in its general form, and the fix is a new assumption.
* `proofs.statements` rejects a command such as `notation` or `context assumes`, and you cannot avoid using it.
