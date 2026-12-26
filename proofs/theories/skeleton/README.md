# Proof skeleton

Planned theorems, stated in Isabelle, with `sorry` where a proof is still missing. No `sorry` is left at present.

```sh
make check-skeleton    # Isabelle checks the statements and the proofs that connect them
```

Nothing here counts as proved. `sorry` tells Isabelle to accept a statement without a proof, so a false one would make everything above it worthless. The session is therefore separate from `Agentic_seL4`, which never contains `sorry`, and `make audit-proofs` rejects a theorem marked `proved` while it is still in this directory.

## What is here

| File | Theorems | `sorry` left |
| --- | --- | --- |
| `Agentic_Refinement.thy` | `THM-11`: what an implementation must show, and what it gets in return | 0, but see below |

`THM-01` to `THM-07` started here and are now proved in [`Agentic_Preservation.thy`](../Agentic_Preservation.thy), `THM-08` in [`Agentic_Declassification.thy`](../Agentic_Declassification.thy), and `THM-09`, `THM-10`, `THM-13` and `THM-14` in [`Agentic_Confidentiality.thy`](../Agentic_Confidentiality.thy). `THM-10` was one theorem with three parts here, and is now three theorems. The model that these and `THM-08` use is in [`Agentic_Flow_System.thy`](../Agentic_Flow_System.thy), and [`Agentic_Flow_Bridge.thy`](../Agentic_Flow_Bridge.thy) proves that every run of the reference semantics is a run of it.

```mermaid
flowchart BT
    P["THM-01 to THM-07<br/>(proved in Agentic_seL4)"]
    D["THM-08<br/>(proved in Agentic_seL4)"]
    F["The flow model keeps I5<br/>(proved in Agentic_seL4)"] --> C
    F --> S["Semantics follow the flow model<br/>(proved in Agentic_seL4)"]
    S --> R
    D --> C["THM-09, THM-10, THM-13, THM-14<br/>(proved in Agentic_seL4)"]
    P --> R["THM-11"]
    C --> R
    I["C monitor refines the semantics<br/>(locale assumptions)"] -.-> R
```

`Agentic_Refinement.thy` has no `sorry` because its missing part is not a lemma. No proof about the C code exists yet, so the refinement proof is a list of locale assumptions. Some are to be proved about the C code, and others concern the kernel and the tool servers ([specification](../../../docs/spec/proofs.md#refinement-microkit-and-upstream-l4v-c6-c7)). `THM-11` stays `planned` until then.

## Filling in a blank

1. Pick a lemma marked `sorry`. The lemmas do not depend on each other.
2. Prove it as stated. If it turns out to be false, stop and report it, because the statement or the model needs a decision.
3. Run `make check-skeleton`, then `make progress`.
4. When a file has no `sorry`, and neither does any file it imports, move it to `proofs/theories/`, add it to that `ROOT`, and mark its theorems `proved` with their provenance records.

## The condition on shared calls

`THM-08` to `THM-10`, `THM-13` and `THM-14` assume `sole_caller`: no call in flight is backed by a capability that another domain holds as well. Without it confidentiality fails, because clean-up goes by badge. `THM-11` does not assume it, because it allows no request that issues `grant`. [The specification](../../../docs/spec/proofs.md#shared-call-capabilities) describes the leak and when the condition holds.
