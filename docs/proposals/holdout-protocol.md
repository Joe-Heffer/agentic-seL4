# Contamination checks for the held-out proving benchmark (#32)

**Status: Joe settled the [decisions](#decisions) on 2026-12-25, as recommended.** This document answers [#32](https://github.com/Joe-Heffer/agentic-seL4/issues/32): how to tell whether a model that proves a held-out lemma had seen it before. No model has been run on the suite yet.

## Summary

* 24 lemmas, 12 from l4v and 12 from the Archive of Formal Proofs (AFP), all first published after 29 August 2026.
* Each lemma is given in its original form and with its names replaced, which makes 48 obligations.
* A lemma counts towards the headline figure only if it was published after the model’s training data ends.
* The repository names the lemmas and does not quote them.

## What is in the benchmark

[`holdout_suite.toml`](../../benchmarks/proving/holdout_suite.toml) is the register. `proofs/prover/holdout.py` rebuilds each lemma from the pinned sources.

| Source | Theories | First published | Easy | Medium | Hard |
| --- | --- | --- | --- | --- | --- |
| l4v `3f1683ca0e02` | `Lib` and `Monads` sessions | 30 August to 16 December 2026 | 5 | 6 | 1 |
| AFP `Teichmuller_Tukey_Lemma` | 1 | 21 September 2026 | 1 | 1 | 2 |
| AFP `TSP_Dyn_Prog` | 1 | 24 September 2026 | 0 | 2 | 2 |
| AFP `Integer_Frieze_Rows` | 1 | 15 December 2026 | 0 | 2 | 2 |

Difficulty comes from the length of the authors’ proof: one line is easy, up to nine lines is medium, and ten or more is hard. This is a rough measure, because one line can call a powerful method.

A lemma was eligible when:

* it is stated outside any locale or context;
* for l4v, neither its statement nor its name and theory appear anywhere in l4v at `9b7b14847dbf`, the commit of 29 August 2026 that moved the proofs to Isabelle2025-2;
* for the AFP, its entry was submitted after that date, and its theory imports only `Main`, so that every definition it uses can be renamed;
* its authors’ proof checks in Isabelle2025-2, in both forms.

Lemmas were then picked by hand to cover different subjects and proof lengths. They are not a random sample.

### What the l4v part leaves out

The issue asks for l4v lemmas from after the split by architecture. The 12 lemmas are later than the split of `refine`, which was finished on 31 July 2026, but they come from the libraries and not from the split proofs. Nearly 1,700 newer lemmas lie outside the libraries, most of them in the kernel proofs and many repeated for each architecture. Checking those needs the heaps of the kernel specification and invariants, which this project does not build. Results on this benchmark are therefore evidence about seL4’s proof libraries and not about its kernel proofs.

## The checks

| Risk | Check | When |
| --- | --- | --- |
| The model was trained on the lemma | Each lemma has the earliest date it can have been published in l4v or the AFP. `eval` needs `--model-cutoff` and reports later lemmas apart from the rest | Every run |
| The lemma is a copy of older work | Every lemma statement in l4v at `9b7b14847dbf` and in the whole AFP of 6 February 2026 is compared with the held-out ones, ignoring white space and the names of short variables | When the suite changes |
| The model remembers the names | Results are reported for both forms. A lower rate for the renamed form is a sign of recall | Every run |
| The proof can use the lemma | The theory is cut just before the lemma, so nothing stated later exists. What is left, and what it imports, is searched for copies | Every run |
| Premise search returns the lemma | Search covers only what the cut theory can see. [`holdout.toml`](../../benchmarks/proving/holdout.toml) also keeps the lemmas out of the general index | Every run |
| The project’s own files mention the lemma | The project’s theories and other benchmarks are searched for the names | `make test` |
| The lemma changes under the benchmark | Sources are pinned, and each statement has a SHA-256 digest | Every run |
| Publishing the benchmark leaks it | The register holds names, dates and digests, and no statements | `make test` |

To repeat the checks, download the older sources as well:

```sh
scripts/fetch-proof-sources.sh holdout
mkdir -p workspace/baseline/l4v workspace/baseline/afp
curl -fsSL https://github.com/seL4/l4v/archive/9b7b14847dbf2e9c4a0a99615951f2810e330d6d.tar.gz |
    tar -xz -C workspace/baseline/l4v --strip-components=1
curl -fsSL https://www.isa-afp.org/release/afp-2026-02-06.tar.gz |
    tar -xz -C workspace/baseline/afp --strip-components=1
python3 -m proofs.prover holdout --baseline workspace/baseline/l4v --baseline workspace/baseline/afp
```

### Results on 25 December 2026

* No held-out lemma was found in either baseline: l4v at `9b7b14847dbf`, or the whole AFP of 6 February 2026.
* All 48 theories, 24 in each form, check in Isabelle2025-2 with the authors’ proofs, in 1 minute 39 seconds on four cores with the l4v `Lib` heap already built. The renamed proofs passing shows that the renaming kept the statements provable.
* No model has been run on the suite.

### What the checks cannot show

* **Earlier publication elsewhere.** A lemma may have been in a preprint, a pull request or an author’s own repository before the recorded date. The l4v dates are author dates, which are up to 19 days before the commit reached the main branch.
* **A restated lemma.** The comparison finds the same words with other variable names. It does not find the same fact stated another way. The AFP was compared as it stood in February 2026, so an entry from between then and August would be missed.
* **Well-known mathematics.** The Teichmüller–Tukey lemma and the Bellman–Held–Karp algorithm are in textbooks. The formal statements are new and the ideas are not.
* **What renaming leaves.** A few names stay because Isabelle uses them too, such as `split`; the register lists them under `keep`, and a name used before its declaration is also kept. Names from imported theories stay, such as `corres_underlying` in l4v, and so do notation and the structure of the proof text. For the l4v lemmas renaming mostly changes variables, so the comparison between forms says more about the AFP lemmas.
* **A provider’s cut-off date.** It is taken on trust, and later data may have been used in fine-tuning.
* **Small numbers.** With 24 lemmas, one lemma moves a rate by about four percentage points. Small differences between forms or models mean little.

## Rules for a run

1. Record the model’s exact identifier, and its training cut-off with a link to where the provider states it, in `notes.md` before starting.
2. Run the checks above on the commit that will be used, and keep the output with the results.
3. Use a model without web access or other tools, and do not give it earlier results on the suite.
4. Use `--no-feedback`, because `pass@k` assumes independent attempts. Sledgehammer may stay on: the cut theory leaves it no held-out fact to find.
5. Report `pass@1` and `pass@4` for lemmas after the cut-off, in both forms, with the number of lemmas, which must be [at least 12](#decisions). Say that the kernel proofs are not covered. Give the lemmas on or before the cut-off separately, labelled as possibly seen.
6. Treat the suite as used up for any model trained after proofs of its lemmas have been published. Replace it with a new version, and do not edit this one.

A live run needs an Isabelle server with the l4v `Lib` heap ([set-up](../../proofs/docker/README.md#the-held-out-benchmark)), and `--check-timeout 120`. On 26 December 2026 the authors’ proofs of all 48 obligations were accepted through the same servers that `eval` uses, in 12 to 44 seconds each with four checks running at once on four cores. The default limit of 30 seconds would therefore reject some correct proofs.

## Decisions

Joe settled these on 2026-12-25, as recommended:

1. **The rules above are the protocol for AI2.**
2. **A figure needs at least 12 lemmas published after the model’s cut-off.** A model with a cut-off of 31 October 2026 would have only 9, so it needs a later version of the suite.
3. **A benchmark from l4v’s libraries is enough for this version.** Every report must say that it does not cover the kernel proofs. They are to be added in a second version, once their heaps are built.
4. **Attempts from held-out runs stay out of the public repository, because they contain the statements.** Commit `notes.md`, `summary.json` and the output of the checks. Keep `*.attempts.jsonl`, `runs.sqlite` and logs elsewhere, and say in `notes.md` where they are. The summary of a held-out run lists unsolved lemmas by id only.
