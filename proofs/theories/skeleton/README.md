# Proof skeleton

The planned theorems, stated in Isabelle, with `sorry` where a proof is still missing. The theorems at the top are already derived from smaller lemmas, so filling in the lemmas finishes them.

```sh
make check-skeleton    # Isabelle checks the statements and the proofs that connect them
```

Nothing here counts as proved. `sorry` tells Isabelle to accept a statement without a proof, so a false one would make everything above it worthless. The session is therefore separate from `Agentic_seL4`, which never contains `sorry`, and `make audit-proofs` rejects a theorem marked `proved` while it is still in this directory.

## What is here

| File | Theorems | `sorry` left |
| --- | --- | --- |
| `Agentic_Preservation.thy` | `THM-01` to `THM-07`: the capability invariants hold in every reachable state | 20 |
| `Agentic_Flow_System.thy` | The model used by the next two files | 2 |
| `Agentic_Declassification.thy` | `THM-08`: labelled data leaves only through a sanitiser | 2 |
| `Agentic_Confidentiality.thy` | `THM-09` and `THM-10`: confidentiality end to end, and revocation is not a covert channel | 9 |
| `Agentic_Refinement.thy` | `THM-11`: what an implementation must show, and what it gets in return | 0, but see below |

```mermaid
flowchart BT
    A["One lemma per monitor action<br/>(20 sorry)"] --> P["THM-01 to THM-07"]
    B["What a domain above L can change<br/>(2 sorry)"] --> D["THM-08"]
    F["The model keeps I5<br/>(2 sorry)"] --> C
    D --> C["THM-09, THM-10"]
    E["One lemma per request<br/>(9 sorry)"] --> C
    P --> R["THM-11"]
    C --> R
    I["C monitor refines both models<br/>(locale assumptions)"] -.-> R
```

`Agentic_Refinement.thy` has no `sorry` because its missing part is not a lemma. There is no C monitor to reason about, so the refinement proof is a list of locale assumptions that a future C proof must discharge. `THM-11` stays `planned` until then.

## Filling in a blank

1. Pick a lemma marked `sorry`. The lemmas do not depend on each other, except that the action lemmas in `Agentic_Preservation.thy` are easier once the helper lemmas above them are done.
2. Prove it as stated. If it turns out to be false, stop and report it, because the statement or the model needs a decision.
3. Run `make check-skeleton`, then `make progress`.
4. When a file has no `sorry`, and neither does any file it imports, move it to `proofs/theories/`, add it to that `ROOT`, and mark its theorems `proved` with their provenance records.

## Known gaps

These need a decision, not a proof.

* **`THM-05` is false as the specification words it.** `grant` lets a tainted domain have `call` on a buffer or store, where it has no use, and I5 counts it. `call_on_memory_breaks_I5` proves this. `outbound_admissibility` is the version that ignores `call` on memory. `THM-05` stays `planned` until the monitor or I5 changes.
* **The two models are not connected.** `THM-01` to `THM-07` are about `Agentic_Semantics`, which mirrors the reference model. `THM-08` to `THM-10` are about `Agentic_Flow_System`, which differs from it where the reference model leaks. [The specification](../../../docs/spec/proofs.md#where-the-models-differ) lists the differences. An implementation cannot meet both sets of assumptions in `Agentic_Refinement.thy` until they are settled.
