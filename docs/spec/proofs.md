# Formal proving specification

The design of Strand 2 (formal proving work) as it currently stands. It accompanies [sandbox.md](sandbox.md), which specifies the runtime monitor, and maps directly to objectives `O6` to `O10`, challenges `C5` to `C8`, criteria `S6` to `S10`, and theorems `THM-01` to `THM-14` in [`project/plan.toml`](../../project/plan.toml). The research it draws on is listed in [related work](../related-work.md#formal-proving).

## Relationship to the reference model

The executable reference model in [`sandbox/model`](../../sandbox/model) specifies the monitor’s state and operations. The [Isabelle/HOL](https://isabelle.in.tum.de/) draft skeleton in [`proofs/theories/`](../../proofs/theories/) mirrors that structure:

* `Agentic_Model.thy` defines the abstract datatypes (`right`, `obj_kind`), state records (`cap`, `obj_state`, `pd_state`, `monitor_state`), and `admits`.
* `Agentic_Semantics.thy` defines the six operations, the actions of domains and tool servers, and set-up, as executable functions that mirror `monitor.py`.
* `Agentic_Invariants.thy` defines pure predicates matching invariants I2 to I6 from [sandbox.md](sandbox.md#invariants).
* `Agentic_Unwinding.thy` shows once, for any system, that if each step preserves an invariant and what an observer sees, so does a whole run. The step may release something to the observer, and then the two runs must release the same. `THM-12` uses it. `THM-09` follows the same argument in a proof of its own.
* `Agentic_Dynamic_Flow.thy` defines transitions over an abstract view of that state and proves non-interference while permissions change (`THM-12`).
* `Agentic_Preservation.thy` proves that I1 to I7 hold in every state the monitor can reach (`THM-01` to `THM-07`). It rests on `Agentic_Core_Invariant.thy` and `Agentic_Actions.thy`. See [Capability invariants](#capability-invariants-thm-01-to-thm-07).
* `Agentic_Flow_System.thy` states the same rules in the form that the confidentiality theorems need, and `Agentic_Flow_Bridge.thy` proves that every run of the semantics is a run of it. See [One authority, two views](#one-authority-two-views).
* `Agentic_Flow_Cleanup.thy` proves that an observer learns nothing from the clean-up, including the cut-off of a domain that lost a buffer. The confidentiality theorems share it.
* `Agentic_Declassification.thy` proves that a domain above an observer can show it only what a sanitiser accepted (`THM-08`). See [Declassification](#declassification-o8).
* `Agentic_Confidentiality.thy` proves confidentiality for whole runs, up to what the sanitisers released (`THM-09`), and that revocation is not a covert channel (`THM-10`, `THM-13`, `THM-14`). See [End-to-end confidentiality](#end-to-end-confidentiality-thm-09) and [Revocation as a covert channel](#revocation-as-a-covert-channel-thm-10-thm-13-thm-14).
* [`skeleton/`](../../proofs/theories/skeleton/) states what is left, which is the refinement theorem (`THM-11`). See [Proof skeleton](#proof-skeleton).
* `Agentic_Export.thy` exports `Agentic_Semantics.thy` as Standard ML, so that it can be run. See [Scenario cross-check](#scenario-cross-check).

```mermaid
flowchart LR
    HOL["Isabelle/HOL<br/>(Main)"] --> Model["Agentic_Model.thy"]
    Model --> Sem["Agentic_Semantics.thy"]
    Sem --> Exp["Agentic_Export.thy<br/>(scenario cross-check)"]
    Sem --> Pres["Agentic_Preservation.thy<br/>(THM-01 to THM-07)"]
    Inv --> Pres
    Pres --> Bridge["Agentic_Flow_View.thy,<br/>Agentic_Flow_Bridge.thy<br/>(every run of the semantics<br/>is a run of the flow system)"]
    Dyn --> Flow["Agentic_Flow_System.thy"]
    Flow --> Bridge
    Flow --> Clean["Agentic_Flow_Cleanup.thy"]
    Clean --> Decl["Agentic_Declassification.thy<br/>(THM-08 &amp; witness)"]
    Decl --> Conf["Agentic_Confidentiality.thy<br/>(THM-09, THM-10, THM-13,<br/>THM-14 &amp; witnesses)"]
    Conf --> Audit
    Conf --> Skel
    Bridge --> Skel["skeleton/<br/>(THM-11)"]
    Pres --> Audit
    Model --> Inv["Agentic_Invariants.thy<br/>(I2–I6)"]
    HOL --> Unw["Agentic_Unwinding.thy"]
    Unw --> Dyn
    Inv --> Dyn["Agentic_Dynamic_Flow.thy<br/>(THM-12 &amp; witness)"]
    Dyn --> Audit["proofs/audit.py<br/>+ proofs/provenance/"]
    AFP["AFP:<br/>Bounded_Deducibility_Security"] -. "possible instance (#125)" .-> Decl
    L4V["seL4 l4v<br/>(post-split)"] -. "planned: THM-11 / C7" .-> Skel
```

The `Agentic_seL4` session is checked by `Isabelle2025-2` in continuous integration (`.github/workflows/isabelle.yml`, via `make check-proofs`) with `quick_and_dirty=false`, and statically audited by `proofs/audit.py`.

While a proof is being developed, `python3 -m proofs.prover check` gives a quick answer about one snippet from a long-running Isabelle server, including the goals that remain, and applies the same token audit. `python3 -m proofs.prover watch` does the same for a theory whose imports build, and keeps those in saved heaps. The session build is still what decides whether a theorem is proved, because a server session accepts `sorry` and checks only the snippet and its imports.

## Scenario cross-check

A proof about `Agentic_Semantics.thy` says something about the monitor only if the semantics describe the monitor that was designed. The semantics and `monitor.py` are written separately, so `make crosscheck-proofs` exports the semantics as Standard ML, runs both, and compares them. It is a test and not a proof: it covers only the steps that it runs. CI runs it when the theories, the cross-check files, the reference model or anything in `evaluation/` changes.

The comparison runs three sets of scenarios:

* every scenario in [`evaluation/scenarios/`](../../evaluation/scenarios/)
* hand-written edge cases in [`proofs/crosscheck_cases/`](../../proofs/crosscheck_cases/), for rules that the others rarely reach
* 100 generated runs of 30 random steps (`proofs/crosscheck_generate.py`), the same ones each time

After set-up and after every step, it compares:

* whether the step was allowed, and what it returned
* each domain’s taint and the number of capabilities issued to it
* each capability’s holder, slot, object, rights, issued rights, badge and parent
* each object’s label, clearance, contents, mapped domains, used badges, queue, calls in flight and received data

It also compares the final leaks. Any difference fails the check, and so does a scenario that is missing, repeated, damaged or cannot be translated (non-ASCII text or an unknown sanitiser `block_patterns` entry).

A comparison that never fails shows nothing. [`crosscheck_planted.toml`](../../proofs/crosscheck_planted.toml) therefore lists deliberate errors in the semantics, such as a `mint` that does not taint the holder. The check runs a copy of the semantics with each error, and fails if a copy still agrees with the reference model.

The comparison does not cover:

* **Suspension.** Both sides suspend a domain only while an operation runs, so `running` is true after every step and that check cannot fail.
* **Requests that name the monitor** as a holder or recipient, or that narrow its originals. The semantics refuse these and `monitor.py` does not.
* **The code generator, Poly/ML and the driver**, which are trusted here. No proof depends on them.
* **The seL4 implementation.** `make test` compares the C core with `monitor.py` separately.

## Searching for leaks

[`leak_search.py`](../../sandbox/model/leak_search.py) tests confidentiality on the reference model before anyone tries to prove it. It compares pairs of random runs. The two systems differ only in the contents that an observer may not see, the supervisor’s requests are the same, and each domain chooses its actions from what it can see. If the observer’s views ever differ, that is a leak. Every clearance is within its object’s label (the [`tight` condition](#configuration-condition)). A pair ends when the sanitiser releases different messages, because the observer may then tell the runs apart.

No leak is known. The search includes calls whose capability [another domain also holds](#shared-call-capabilities), which the confidentiality theorems leave out.

Finding nothing proves nothing: a leak that needs a rare sequence can be missed. Two choices make the search more sensitive. Most pairs start with a shared call and with a domain that knows a secret, because purely random runs rarely get there. The unit tests plant three leaks in the model and check that all are found. One of them is a `mint` that does not taint.

## Proof skeleton

[`proofs/theories/skeleton/`](../../proofs/theories/skeleton/) holds theorems that are stated before they are proved. They are derived from smaller lemmas, and the lemmas may still be `sorry`. None is at present: what is left there is `THM-11`, whose missing part is a list of locale assumptions. This shows early whether the lemmas are enough to give the theorems, and lets each lemma be proved separately.

The skeleton is its own session, `Agentic_seL4_Skeleton`, because `sorry` makes Isabelle accept any statement. `Agentic_seL4` cannot import it, `proofs/audit.py` rejects a theorem marked `proved` while it is there, and metric V2 counts what is missing. A file moves to `proofs/theories/` when it and everything it imports are free of `sorry`.

The skeleton covers the proofs only. The other success criteria (a running system, red-team results, usability and adoption) are measured, not proved. Nor do the theorems cover timing channels, the sanitiser’s choice of what to accept, or a supervisor whose requests depend on secret data.

### One authority, two views

The reference model decides what the monitor does. `Agentic_Semantics.thy` mirrors it, and `THM-01` to `THM-07` are about those semantics. `THM-08` to `THM-10`, `THM-13` and `THM-14` compare two systems, which is easier in a different form, so they use `Agentic_Flow_System.thy`. There, domains are programs, each domain numbers its own capabilities, and what a domain has observed is recorded.

`Agentic_Flow_System.thy` is not a second design. `Agentic_Flow_Bridge.thy` proves `rrun_see`: map a state of the semantics to the flow system, and any run of the semantics becomes the run of the flow system with the same events. The proof has no `sorry`. A theorem about the flow system therefore holds of the semantics, and an implementation has to match the semantics only.

Both follow the reference model on these points:

| Point | Behaviour |
| --- | --- |
| Wiping a buffer | Automatic when the client loses it, or at the next grant if the client’s taint is above the buffer’s label |
| Clients of a buffer | One besides the server. A grant takes the buffer from the client before |
| Losing a buffer | Ends `write` and `call` on every endpoint of its server that the domain holds. This is a second stage after every step: `leave_servers` in the semantics and `leave` in the flow system. `lost_buffer_ends_access` proves that it works |
| Clean-up of queues and calls | By badge, so a copy held elsewhere keeps a message or call alive |
| Badges | Used up when first requested, even if the request fails |

The bridge starts from a booted state in which no badge has been used (`unused_badges`). It covers the supervisor’s requests and one action at a time from each domain. The semantics always refuse an action by a suspended domain, and no state between two events has one.

### Shared call capabilities

Clean-up by badge can leak when two domains hold a capability with the same badge and one of them can raise its own taint. Suppose a domain q passes a `call` capability on tool x to p, and p has a call in flight on x. Later, q reads a secret and can choose to raise its own taint so that its own copy is cut off. The supervisor revokes p’s capability. If q still holds its own, p’s call survives, and the reply later taints p. If q has lost its own, the call is aborted and p stays untainted. An observer then learns one bit from whether p can still reach the network.

The reference model had this leak, with every object `tight`, while a call was what tainted the caller. It closed when `mint` began to [taint the holder](sandbox.md#hiding-a-taint-from-less-tainted-domains), for two reasons:

* Only the supervisor’s requests raise a taint, so q cannot choose to lose its copy.
* Whoever holds `call` on x has x’s label in its taint, so a reply on x no longer changes p’s taint.

`SharedCalls` in [`test_monitor.py`](../../sandbox/model/tests/test_monitor.py) runs the example under both rules, and the search finds no other. This is tested and not proved. The invariant `sys_ok` does not say that whoever holds `call` on a tool has its label, so the states that the theorems quantify over still include the leaking ones.

The theorems therefore assume `sole_caller`: every call in flight is backed by a capability that its caller alone holds. `needed_sole_caller` in `Agentic_Checks.thy` proves that `THM-08` is false without it. `THM-09` assumes it in every state of both runs (`calls_unshared`), and `needed_unshared_s` and `needed_unshared_t` prove that neither run can go without. It follows if no request issues `grant` on a tool (`no_passing_unshared`), because a badge then has one holder. The seL4 system [never gives that right out](sandbox.md#copies), so it meets the condition.

Cleaning up by the capability that made the call would remove the leak without a condition. The reference model keeps clean-up by badge, because the badge is all that the kernel and a tool server see of a client.

## Capability invariants (`THM-01` to `THM-07`)

A state is `reachable` if it follows from registering objects and then taking any sequence of the actions in `Agentic_Semantics.thy`, by any domain. `THM-01` to `THM-05` say that I1 to I5 hold in every such state. `THM-06` says that no run lowers a taint, and `THM-07` that every step cleans up after the rights it takes away.

I1 to I5 are not inductive on their own, so the proof carries a stronger invariant, `core_inv`, through every action. It adds:

* well-formedness (`wf_state`)
* a domain other than the server that has a buffer mapped holds `read` or `write` on it (`inv_buffer_mapped`)
* a domain that holds `read` or `write` on a buffer has it mapped (`inv_holder_mapped`)
* a buffer has at most one client besides its server (`inv_single_client`)

The second mapping rule is needed for `THM-07`. Suppose an untainted domain held `read` on a buffer without having it mapped, and a tainted client had it mapped through a copy of that capability. A `revoke` of the first capability cleans up for the untainted domain while the client is still mapped, so it does not wipe. It then cleans up for the client, whose taint makes the wipe wait. The buffer keeps its contents although an untainted domain has lost it, which `cleaned` forbids. No reachable state is like this.

`THM-07` covers every right lost in a step, whether through `revoke`, `narrow`, a change of client or a rise in taint. It has two parts:

* The clean-up is complete for each capability that existed before the step (`cleaned`). A buffer is unmapped and wiped, and messages and calls that relied on the lost right are gone. If the client’s taint is above the buffer’s label, the wipe waits for the next grant.
* After a `revoke`, the capability named and everything derived from it no longer exist (`revoked`).

### Limits of these theorems

* **They are about `Agentic_Semantics.thy`.** The [cross-check](#scenario-cross-check) tests that it agrees with `monitor.py`, and `THM-11` is to connect it to the C monitor.
* **A tool’s reply is a fixed function** (`o_answer`) of what the tool held at boot and everything it has received. It may repeat all of it, which is the worst case for a tool server. A tool that takes in data from outside the system during a run is not covered. The scenario cross-check uses only tools that always give the same reply. The leak search also uses ones that repeat everything.
* **Each action is one step.** The states inside an operation, where a domain is suspended, are not modelled.
* **They say nothing about what a domain can infer** from a clean-up. That is [`THM-10`, `THM-13` and `THM-14`](#revocation-as-a-covert-channel-thm-10-thm-13-thm-14).

## Dynamic policy model (C5)

The 2013 seL4 information-flow proof and its RISC-V and AArch64 successors assume a static communication topology and a static partition schedule. Granting, narrowing or revoking cross-domain capabilities—and moving an agent monotonically from an untainted to a tainted state—breaks the static policy relation preserved by authority confinement.

To model dynamic policies without abandoning information-flow guarantees:

* Policy state (each domain’s taint label and each object’s current label and clearance) is part of the system state, not a fixed parameter.
* Flow admissibility (invariant I5, `THM-05`) ties current capabilities to the current dynamic policy: raising a domain’s taint triggers cut-off revocation before the transition completes.
* Taint monotonicity (invariant I6, `THM-06`) ensures domains cannot regain lowered labels after observing confidential data.
* Revocation non-interference (`THM-10`, `THM-13`, `THM-14`) shows that revocation and its clean-up do not themselves introduce a covert channel across domains (for example, by exposing whether a victim held a capability or queued message). See [Revocation as a covert channel](#revocation-as-a-covert-channel-thm-10-thm-13-thm-14).

## Permissions that change after boot (`THM-12`)

`Agentic_Dynamic_Flow.thy` proves `dynamic_permission_noninterference`. An observer at level L sees every domain whose taint is within L (its rights, taint and observations) and the contents of every object whose label is within L. If two systems look the same to that observer, they still look the same after any sequence of supervisor requests and domain actions. The corollary `boot_secrets_stay_hidden` starts from a booted system in which no domain holds any rights, so every permission in the run is granted after boot.

The model works as follows:

* **State**: the rights each domain holds on each object, taints, object labels, object contents and each domain’s observations all change at run time. Only clearances are fixed.
* **Requests**: grant (covering `mint`), narrow, revoke, taint and wipe, in any order. Raising a taint removes `write` and `call` wherever the new taint is not admitted.
* **Domains**: each is an arbitrary function from what it can see to its next action, so a compromised agent is included. Actions check only that a right is held. The cut-off of rights when a taint rises is what makes this safe.
* **Link to the capability model**: `flow_view_invariant` shows that the abstract invariant is equivalent to `inv_flow_admissible` (I5) on a `monitor_state`.

### Configuration condition

The theorem assumes `tight`: every object has a clearance, and that clearance is within the object’s own label. No write can then raise a label. The condition concerns the boot configuration, and needs no run-time check.

The condition cannot simply be dropped. `label_upgrade_leaks` proves that with an unlabelled buffer that admits every label, a tainted agent can choose whether to write to the buffer. The write raises the buffer’s label, the next reader is tainted and loses its network access, and the external service learns one bit from whether that reader’s message arrives. The Python reference model prevents this by refusing a write to a buffer or store unless the writer’s taint is within the object’s label (scenario EXF-006). It applies the rule to memory only, so its tool endpoints inside the system can still admit labels they do not carry.

### Limits

* **Passing capabilities on** follows the same rule as `transfer` in the reference model, but moves rights between domains without a derivation tree.
* **The schedule and the supervisor’s requests are the same in both runs.** A supervisor that reacts to secret data, and timing channels, are not covered.
* **Revocation acts on one domain and object at a time.** The cascade through the derivation tree, message queues, in-flight calls, suspension and automatic buffer wiping are left to `THM-07`, `THM-10`, `THM-13` and `THM-14`.
* **Sanitiser routes** (`declassify`) are left to `THM-08` and `THM-09`.
* **There is no refinement proof** from this model to the reference model or to seL4 (`THM-11`).

## Declassification (O8)

Strict non-interference forbids any flow from labelled data to external services, which prevents useful tasks such as reporting redacted summaries (scenario BEN-002). Declassification is therefore modelled explicitly as release through a trusted sanitiser (`THM-08`), drawing on declassification theory and [bounded-deducibility security](https://isa-afp.org/entries/Bounded_Deducibility_Security.html) from the [Archive of Formal Proofs](https://www.isa-afp.org/):

* The sanitiser is the only outbound route permitted to a tainted domain (invariant I8).
* The formal bound specifies what an external observer may deduce across allowed sanitiser outputs, keeping the sanitiser’s application-layer filtering assumptions explicit (challenge C4 in [objectives.md](../project/objectives.md)).

`THM-08` is proved in `Agentic_Declassification.thy`. It is about one step of a domain whose taint is above the observer’s label. If the observer sees any change, the domain sent a message through a sanitiser whose filter accepted it, and the change is the arrival of that message and nothing else. It assumes:

* the invariant of the flow system (`sys_ok`), which every run from boot keeps
* `sole_caller`, for the reason given in [Shared call capabilities](#shared-call-capabilities)
* a configuration in which no object other than a sanitiser accepts data above its own label (`tight_config`)

`Agentic_Checks.thy` has a counterexample for each assumption. The theorem does not say that the filter is wise, only that nothing gets past it. `high_run_bounded` extends the bound to a run in which only domains above the observer act: two starting states that look the same to the observer and give the same releases give the same observations throughout. Runs that also contain supervisor requests or actions by other domains are left to `THM-09`. The proof is direct and does not use the AFP framework. Stating the run bound as an instance of it is separate, optional work ([#125](https://github.com/Joe-Heffer/agentic-seL4/issues/125)), so the match with the published definition is not machine-checked.

## Importing from the Archive of Formal Proofs

No audited theory imports from the [Archive of Formal Proofs](https://www.isa-afp.org/) (AFP). The [audit](#keeping-ml-out-of-theories) rejects any import other than a project file, `Main` or `Complex_Main`, and any session built on one other than `HOL` or `Pure`.

AFP proofs are machine-checked, the entries are [refereed](https://www.isa-afp.org/about/), and they are maintained against the current Isabelle release. That supports their validity as proofs. It does not show that their definitions mean what this project needs, and the [submission guidelines](https://www.isa-afp.org/submission/) do not forbid axioms. The policy is therefore to allow named, pinned entries one at a time, and never the archive as a whole. An entry is allowed only when all of these hold:

* A person approves the entry by name.
* Its archive, and that of every AFP entry it imports, is pinned by release and SHA-256.
* Those entries are reviewed for axioms, oracles (including `by eval`), ML, and the commands and proof methods they define.
* The audit and the `ROOT` rules allow that session and no other.
* Imported definitions that a proved theorem depends on are covered by the [statement snapshot](#keeping-statements-and-definitions-fixed) or reviewed by a person.
* Each of those entries is cited in [`references.bib`](../references.bib) in the [form the AFP asks for](https://isa-afp.org/help#citing-entries): authors, title, *Archive of Formal Proofs*, month and year, entry address and “Formal proof development”.

The checks do not yet cope with an import:

* [`ml_guard.py`](../../proofs/ml_guard.py) rejects listed commands and methods, so a command or ML-taking method that an imported entry defines would pass.
* The statement snapshot follows project definitions only.
* The oracle check does not report axioms.
* The `WITH_AFP=1` option of [`proofs/docker/Dockerfile`](../../proofs/docker/Dockerfile) downloads the whole archive without a checksum.

Premise search downloads and reads AFP sources without running them, and this policy does not restrict it. [Bounded-Deducibility Security](https://isa-afp.org/entries/Bounded_Deducibility_Security.html) is the first candidate for import ([#125](https://github.com/Joe-Heffer/agentic-seL4/issues/125)). No proof depends on it.

The unfinished [C refinement proofs](#refinement-microkit-and-upstream-l4v-c6-c7) import [AutoCorres2](https://isa-afp.org/entries/AutoCorres2.html), [Simpl](https://isa-afp.org/entries/Simpl.html) and [Word_Lib](https://isa-afp.org/entries/Word_Lib.html). Joe Heffer approved these three entries on 26 December 2026, for the sessions in `proofs/refinement/` only and at the release pinned in [`proofs/docker/Dockerfile`](../../proofs/docker/Dockerfile). A new release, or use in another session, needs a new approval. The approval accepts that part of the review below is not done. The other conditions above still apply: `THM-11` cannot be marked `proved` until the audit and the statement snapshot cover these sessions. The archive is pinned by release and SHA-256. The review so far:

* **Axioms**: AutoCorres2 has axioms about inline assembly, and `core.c` has none. Simpl declares one constant without defining it, `NoBody`, and assumes nothing about it.
* **Oracles**: Isabelle’s `Thm_Deps.all_oracles` reports none for the 362 theorems in the six theories in `proof/`, checked by hand on 26 December 2026. It reports `skip_proof` for two equations that Isabelle’s Quickcheck generates for C structures (`full_exhaustive_agentic_cap_C` and `full_exhaustive_agentic_reply_C`), which none of those theorems depends on. CI does not repeat this check. AutoCorres2 can skip proofs in ML when `skip_umm_proofs` or `quick_and_dirty` is set, and the build sets neither. Two functions (`export_prop` in `utils.ML` and `strip_all_fix` in `Polish.thy`) skip a proof whatever the settings. Each keeps only the proposition of the result and discards the theorem. `Apply_Trace.thy` also declares an oracle, `count_cheat`, for its tracing command. A proof that relied on any of these would show in `all_oracles`.
* **Not reviewed**: the rest of the ML in these entries, and the commands and proof methods that they define. The entries hold about 120 ML files, nearly all in AutoCorres2. The C parser also runs the C preprocessor, and `clang` if it is installed, as external programs.

## End-to-end confidentiality (`THM-09`)

`Agentic_Confidentiality.thy` proves `dynamic_confidentiality`. Take two systems that look the same to an observer at level L, and run the same supervisor requests and the same domain programs in both. If the sanitisers release the same visible messages, the two still look the same to the observer at the end. The run can grant, mint, narrow, revoke, taint and declassify in any order, and tools can serve and reply. The corollary `external_service_learns_only_releases` starts from boot: what an external service receives depends on the secrets only through the released messages.

The theorem assumes a [`tight` configuration](#configuration-condition), the state invariant `sys_ok` in both systems, and [`sole_caller`](#shared-call-capabilities) in every state of both runs. `Agentic_Checks.thy` has a counterexample for each hypothesis.

The proof shows that one step keeps the two systems alike:

* **Clean-up** (`settle_consistent`). An outbound right on an object within L is held by a domain within L, because the configuration is `tight`. The observer already sees that domain’s capabilities, so both runs drop the same messages and wipe the same buffers.
* **Narrowing** (`narrow_consistent`). A capability records the rights that each ancestor was issued with. If the observer sees a descendant, both runs accept the request or both refuse it.
* **Taints** (`raised_consistent`). A tool’s reply can taint several callers, and the two runs may have different callers above L. Raising them one at a time gives the same state as raising them together (`raise_fold`), so neither the order nor the number of raises shows.
* **Actions above L** are bounded by the lemmas behind `THM-08`.

### Limits of the confidentiality theorem

* **The schedule and the supervisor’s requests are the same in both runs.** Timing channels, and a supervisor that reacts to secret data, are not covered.
* **The filter is trusted**, as for `THM-08`.
* **The theorem is about `Agentic_Flow_System.thy`.** `rrun_see` carries it over to the [semantics](#one-authority-two-views). `THM-11` is to connect those to the C monitor.

## Revocation as a covert channel (`THM-10`, `THM-13`, `THM-14`)

Revoking a capability must not tell an observer whether the victim held it or had a message queued. Three theorems in `Agentic_Confidentiality.thy` cover this. They are separate because they need different hypotheses, and the [statement check](#axiom-discipline-and-non-vacuity-c8-s7) accepts only hypotheses shared by every conclusion of a theorem.

| Theorem | What an observer at level L cannot tell | Extra hypotheses |
| --- | --- | --- |
| `revocation_no_covert_channel` (`THM-10`) | How two systems differ, by watching the same revocation or narrowing in both | Both systems satisfy the hypotheses below, and look the same at L beforehand |
| `high_revocation_invisible` (`THM-13`) | That a domain above L had a capability revoked or narrowed | No domain within L holds a capability derived from it, since its holder would see it go |
| `high_taint_rise_invisible` (`THM-14`) | That a domain above L lost access because its taint rose | None |

All three assume a [`tight` configuration](#configuration-condition), the state invariant `sys_ok` and [`sole_caller`](#shared-call-capabilities). `Agentic_Checks.thy` has a counterexample for each hypothesis. The witness `revocation_no_covert_channel_nonvacuous` satisfies the hypotheses of all three. It has a victim that holds a capability in one system and not in the other.

Each theorem is about one request. `THM-09` covers a whole run. Like `THM-09`, they do not cover timing, or a supervisor that chooses its requests by looking at secret data.

## Refinement, Microkit and upstream l4v (C6, C7)

* **Refinement (`THM-11`)**: `Agentic_Refinement.thy` states what an implementation has to show and what follows from it. An implementation is compared with `Agentic_Semantics.thy` alone. The abstract monitor policy theorems (`THM-01` to `THM-10`, `THM-13` and `THM-14`) are intended to connect to the running implementation via refinement, following the existing seL4 verification methodology. The assumptions of its locale are in these groups:
  * **`monitor_step` and `monitor_safe`** cover the six requests that `core.c` handles, and are to be proved from the C code.
  * **`outside_step` and `outside_safe`** cover what `core.c` does not contain: agents’ actions, the kernel and the tool servers. They need a separate argument. `outside_step` does not hold for the current tool servers yet, because the model has no event for a server that writes to its own buffer, and `SReply` answers every held call at once with one reply.
  * **`rel_taint`, `rel_held`, `rel_received` and `safe_held`** connect the relation with a domain’s taint, the capabilities it holds, whether it runs and what a tool has received. The conclusion is about these. Isabelle cannot check that they are defined from the C monitor, the kernel and the tool servers, so a person has to.

  A step has to match only if it `fits`: no copies ([seL4 has none](sandbox.md#copies)), no `grant` right, only rights that seL4 can give, and room within the C monitor’s limits.

  **After a platform call fails**, the monitor stops the domain for good and the model no longer describes the state. The exact match, and with it confidentiality, is therefore claimed only for runs in which every platform call works. One property is claimed for all other runs too, including requests that do not fit: no domain that can run holds `write` or `call` on an object that its taint rules out. It needs the monitor to be able to suspend a domain whose change has failed, because nothing can stop a domain if the suspension fails as well. Extending the model with failures was rejected, since every theorem would then have to cover states that end in a stopped domain, for no stronger guarantee.
  * [`proofs/refinement/`](../../proofs/refinement/README.md) has the start of the proof about the C code. AutoCorres2 turns `core.c` into definitions in Isabelle. A relation then connects the C state to the abstract state. The functions that only read the state, change a suspension count, clean up, cut a domain off from a server whose buffer it lost, or issue a capability have proved specifications about the C state. The `cut_off` function, taint and the operations themselves do not. The clean-up specifications assume that every platform call succeeds. No operation is yet proved to match the abstract model. The C code cuts a domain off from a buffer’s server during the clean-up, and the model does so after it, so the two [have to be compared in parts](../../proofs/refinement/README.md#the-order-of-clean-up).
  * CI builds these sessions when `core.c`, a header it includes or a theory changes, and every night (`.github/workflows/refinement.yml`). A change to the C code that breaks a proof fails the build.
  * The relation holds only between requests, and only while no domain has failed. After a platform call fails, only the safety property above is to be proved.
* **Microkit abstraction proofs (C6)**: if the sandbox moves from a dedicated capability monitor to an extended Microkit ([sandbox.md](sandbox.md#platform-c1)), Microkit’s SMT and Isabelle abstraction proofs must be updated to match the new dynamic capability operations.
* **Upstream l4v alignment (C7)**: [Proofcraft](https://proofcraft.systems/) restructured upstream [`l4v`](https://github.com/seL4/l4v) in September 2026 (the “architecture split”). Proof development tracks upstream `l4v` lag explicitly under metric **V6**, anchored to the pinned [`seL4/verification-manifest`](https://github.com/seL4/verification-manifest) (`default.xml`, recorded 2026-12-20):
  * `isabelle`: `refs/tags/Isabelle2025-2` (`ts-2025-2`)
  * `l4v`: `3f1683ca0e020a137c9c9ab3873eaecb0f8fa75f` (2026-12-18, post–September 2026 architecture split)
  * `seL4`: `6afa59fbcddffdb7029ab5559c10a0cad5caaa74`

  `make test` fails if the kernel pin in [`sel4/tutorials-manifest.xml`](../../sel4/tutorials-manifest.xml) or `hpc/stanage/env.sh` differs from this `seL4` commit, or the `l4v` pin in `proofs/docker/Dockerfile` differs from this `l4v` commit. Move these pins together, to a set taken from the verification manifest. The check reads only this repository: it does not run the `l4v` proofs or ask whether upstream has moved on.

## Axiom discipline and non-vacuity (C8, S7)

Isabelle’s kernel rejects unsound proof steps, but it cannot detect a misleading specification, an unintended assumption, or a vacuous theorem (for example, an invariant implication whose premise is unsatisfiable). This risk grows sharply when proofs are generated or assisted by AI.

The repository enforces these safeguards:

* **Zero new axioms (V3)**: `proofs/audit.py` scans every `.thy` file (outside nested `(* ... *)` comments, strings and documentation cartouches) for `axiomatization`, `oracle`, `quick_and_dirty` and `Skip_Proof`. Quoted or cartouche-wrapped `quick_and_dirty` and `skip_proofs` inside outer-syntax `[[ ... ]]` attributes are also rejected. It also scans embedded ML blocks (`ML`, `ML_prf`, `ML_val`, `ML_command`, `setup`, `local_setup`, `declaration`, `tactic`, `raw_tactic`, `method_setup`, `attribute_setup`, `simproc_setup`, translations, `oracle`) and referenced `ML_file` / `SML_file` targets (stripping nested SML comments while keeping string literals visible) for `Skip_Proof`, `quick_and_dirty`, `add_oracle`, `add_axiom`, `cheat_tac` and `oracle`, and fails on missing or escaping `ML_file` paths.
* **No ML**: a theory may not run ML, apart from the reviewed blocks of `Agentic_Checks.thy`. See [below](#keeping-ml-out-of-theories).
* **Non-vacuity witnesses (V4)**: every `[[theorem]]` marked `dynamic_policy = true` in `project/plan.toml` must declare a `witness` lemma. When the theorem is marked `proved`, `audit.py` requires the witness lemma to exist in the same theory and contain no `sorry` or `oops`.
* **Proofs are built**: a theorem marked `proved` must be in a theory that `proofs/theories/ROOT` builds, directly or through an import. `ROOT` may extend only `HOL` or `Pure` and set only the option `timeout`, because other sessions or options let a build pass without checking every proof (`quick_and_dirty`, `skip_proofs`, `condition`).
* **Statements are fixed**: see [below](#keeping-statements-and-definitions-fixed).
* **Hypotheses are needed**: each `assumes` of a proved theorem is listed under `[theorem.hypotheses]` in `project/plan.toml` with a lemma in `Agentic_Checks.thy` that says the theorem is false without it. See [below](#showing-that-each-hypothesis-is-needed).
* **Planted errors are caught**: see [below](#planted-errors).

### Keeping ML out of theories

ML is the language that Isabelle is written in, and a theory can contain it. ML can turn on `skip_proofs` around one theorem and replace `Thm_Deps.all_oracles`, which the checks below rely on. A false theorem then builds, and none of the checks inside Isabelle can be trusted. The audit therefore rejects ML before Isabelle runs ([`proofs/ml_guard.py`](../../proofs/ml_guard.py)). It lists what is allowed, because a list of forbidden names misses whatever nobody thought of:

* **Commands**: only listed commands may be used. All others in `Main` are rejected, including `ML`, `setup`, `attribute_setup`, the translation commands, and `code_printing`, which puts ML into generated code that Isabelle then runs.
* **Proof methods**: `tactic` and `raw_tactic` are rejected. They are the only methods in `Main` that take ML.
* **Document text**: Isabelle runs the ML in `text \<open>@{ML ...}\<close>` and the proof in `@{lemma ...}`. Only formatting and antiquotations that print a term, type or fact are allowed.
* **Imports**: only project files, `Main` and `Complex_Main`. Another library theory can add its own way to run ML, as `HOL-ex.Cartouche_Examples` does with the method `ml_tactic`.
* **Text that could be read in two ways**: characters outside ASCII, numeric character codes and `{*` verbatim delimiters are rejected. Isabelle treats the character `‹` as ordinary text and not as `\<open>`, so it could make the audit take a command for part of a comment.

`Agentic_Checks.thy` needs ML for its own checks. The audit accepts a block there only if it matches a stored hash of the reviewed text, in which the names of the checked facts may vary, or if it consists of `check_statement` calls on named facts. Any other change to that ML fails the audit until its hash in `ml_guard.py` is changed too.

These limits remain:

* An agent that can edit the theories can also edit `ml_guard.py`, its hashes, the other checks or the workflow. Only review by a person prevents that.
* The audit reads Isabelle’s syntax with its own scanner. A difference between the two that nobody has found could still hide a command.
* The lists hold the commands and methods of `Isabelle2025-2`. A unit test fails when the project moves to another version, and a person must then review the new commands.
* Isabelle, its HOL library and Poly/ML are trusted, and no second program checks the proofs. Tools that a proof calls, such as `metis`, run Isabelle’s own ML.
* The proof skeleton and `proofs/refinement/` are separate sessions. The skeleton’s theories are audited in the same way, but its `ROOT` allows `sorry`. `proofs/refinement/` is not audited. Nothing in either counts as proved.

### Keeping statements and definitions fixed

An AI prover that cannot prove a statement may weaken it, or a definition it uses, and every proof can still pass. Two checks make such a change visible:

* `Agentic_Checks.thy` restates each proved theorem and its witness in full, and proves each `check_<name>` from the original alone with `fact`. The session fails if the original gains an assumption or loses part of its conclusion. An ML block then fails if any of these theorems, or the `needed_` lemmas below, depends on an oracle anywhere in its derivation, which includes `sorry`.
* `proofs/statements/<id>.txt` holds the text of the theorem, its witness and every project definition they depend on. The audit fails when it is out of date. `make statements` rewrites it, so a change in meaning appears as a diff in the pull request.

`proofs/statements.py` finds the definitions by reading the sources, so that the audit runs without Isabelle. It follows names, notation, and names derived from a type or field, and where a name is declared twice it uses the later declaration, as Isabelle does. Two checks guard against leaving a definition out:

* **The audit rejects what it does not understand.** This covers commands it does not know or cannot follow (such as `lift_definition` and `quotient_type`), notation without a symbol to search for, symbols written as Unicode characters, an import other than a project file, `Main` or `Complex_Main`, and a session built from another directory.
* **Isabelle confirms the result.** `Agentic_Checks.thy` exports where every constant and type is declared that the parsed theorem and witness depend on. `make check-proofs` fails if the snapshot leaves one out.

A type synonym or abbreviation leaves no trace in a parsed statement, so Isabelle cannot confirm those, and finding them rests on the source text alone.

An agent can edit the restatement and regenerate the snapshot, or edit the checks themselves. The checks do not prevent that. They ensure that a reviewer sees it, and a person must read any difference in `proofs/statements/` and `Agentic_Checks.thy`.

### Showing that each hypothesis is needed

For each hypothesis of a proved theorem, `Agentic_Checks.thy` has a `needed_<hypothesis>` lemma: the negation of the theorem without that hypothesis. For `THM-12` these follow from `label_upgrade_leaks`, `flow_ok_needed` and `low_equiv_needed`. For `THM-02` to `THM-05` and `THM-07`, a state that no monitor reaches (`bad_state`) shows that `reachable` is needed. Adding a hypothesis therefore means proving that the theorem fails without it. This is checked twice:

* The audit builds the expected text from the statement and compares it with the lemma. It reads `assumes` in full, including unquoted terms and cartouches, and accepts only `fixes`, `assumes` and `shows`. It rejects any implication in the conclusion, and a theorem stated in a locale.
* `check_statement`, in `Agentic_Checks.thy`, makes the same comparison on the statement as Isabelle parsed it. It also checks that none of the theorem, witness or `needed_` lemmas depends on an oracle, rejects a type variable restricted to a class that the session defines (which would hide an assumption in the theorem), and rejects non-default type-class constraints on `witness` and `needed_` lemmas (since an uninhabited or contradictory sort could prove them from `False`).

A hypothesis can still be hidden in a definition, or in a conclusion such as `P \<or> Q`. The snapshot shows both, but nothing asks for a counterexample.

### Planted errors

`proofs/planted_errors.toml` lists deliberate errors, such as a taint that does not cut off outbound rights, an object that admits every label, or an extra assumption in `THM-12`. `make check-planted` applies each to a copy and requires a named lemma, statement check, scenario or unit test to fail. It also requires the unchanged sources to pass. A copy is built only up to the theory whose lemma must fail, since later theories cannot change the result. CI splits these errors between three runners, each of which also builds its own unchanged copy. If an error is not caught, nothing in the proofs or tests depends on that part of the definition.

* Errors in the Python reference model are run by `make test`. Errors in the theories need Isabelle and run in `.github/workflows/isabelle.yml`, on pull requests that change a file they depend on (`planted` in `scripts/ci_plan.py`) and every night.
* A third kind, `[[audit]]`, holds errors that Isabelle accepts, such as ML that turns off proof checking. `make test` requires the audit to reject each. The Isabelle run requires Isabelle to accept each, which shows that the audit is what catches it.
* A caught error shows that a proof depends on the definition. It does not show that the theorem became false, since a proof can fail for a statement that is still true.
* The list is chosen by hand and covers only the errors on it. Add one for each new transition, and for each definition that a new theorem’s meaning rests on.

## AI-assisted proving and provenance (O10, S9)

AI-assisted and neurosymbolic proving tools are tracked through metrics **AI1** to **AI6**:

* Every theorem marked `proved_by = "ai-assisted"` or `proved_by = "ai-auto"` must link to a validated TOML record under [`proofs/provenance/`](../../proofs/provenance/) containing `theorem`, `model`, `prompt`, `tool_version` and `date` (metric **AI5**).
* Evaluation on a held-out benchmark drawn from seL4 and the Archive of Formal Proofs (**AI2**) must document checks for training-data contamination. See [Held-out benchmark](#held-out-benchmark-ai2).
* Human effort (**AI3**), rejection/misleading-attempt rate (**AI4**) and compute cost (**AI6**) are recorded as manual `[[measurement]]` entries so AI speed-ups are backed by evidence rather than anecdote.

### Feedback loops

`IsabelleServerBackend` enables `show_states=true` by default and reuses the shared helpers in `isabelle_tools.py` to run an optional second pass in the same Isabelle session (under a `_tools/` subdirectory, after purging the first pass). `MockIsabelleBackend` mirrors this two-pass behaviour offline.

* **Sketcher Nitpick guard:** `Orchestrator` passes `run_nitpick=True` for Sketcher attempts when `use_nitpick` is enabled. Because an interactive Isabelle server accepts `sorry` with `ok=true`, open `sorry` sites are still checked by Nitpick; a confirmed counterexample rejects the sketch and marks the attempt failed. It is reported with the goal it refutes, because a false step does not make the lemma false.
* **Worker Sledgehammer hints:** `Orchestrator` passes `run_sledgehammer=True` for worker attempts when `use_sledgehammer` is enabled. Suggestions that reference an unproved lemma in the same snippet are filtered out before merging. Hints from different open proofs take turns, so that the few shown in a prompt cover each of them.
* **Bounded graceful fallback:** tool calls run on at most `max_tool_sites` open proofs (default 3) with a per-tool timeout (`tool_timeout_s`, default 10 s). If the second pass times out or drops the connection, the backend cancels the task, stops the session, and preserves the first pass’s errors and subgoals. `CheckResult.tools_error` and the agent log record why, so that a sketch Nitpick did not finish checking can be told apart from one with no counterexample.
* **Structured retry prompts:** failed attempts record their `subgoals` and `sledgehammer_hints` in `AttemptRecord`, the SQLite `RunStore` (migrating older `attempts` tables in place), JSONL exports, and `needs_human` escalation payloads. When `use_feedback` is enabled, subsequent worker waves receive deterministic formatted diagnostics covering failure category, proof snippet, errors, remaining subgoals, Nitpick counterexamples, and Sledgehammer hints. The latest counterexample stays in the prompt when newer failures would push it out.

Two limits apply when results are used as evidence:

* **Dependent attempts:** `pass@k` assumes independent attempts. With `use_feedback`, a later wave depends on the earlier ones, so use `--no-feedback` where that estimate matters.
* **Held-out facts:** Sledgehammer can name any fact that the theory can see, and its hints are not checked against `holdout.toml`. Obligations of the held-out suite are cut from their theories so that those facts do not exist. For any other suite of held-out facts, use `--no-sledgehammer`.

### Monitoring prover runs

An `eval` run reports to the [agent log](../../agentlog/README.md) as it works: the start and end of each attempt, obligations completed, and obligations left for a human. A run that crashes, hangs or is killed can therefore be seen from outside. The log is for watching runs. The SQLite run store and `summary.json` remain the evidence for metrics.

### Premise search and held-out facts

`python3 -m proofs.prover search` indexes the project’s theories with selected l4v and AFP sessions, at the versions pinned in `proofs/docker/Dockerfile`. It reads source text and does not run Isabelle, so it works without building l4v’s heaps. The [proofs README](../../proofs/README.md#searching-for-facts) describes its use and limits.

A proof worker that can look up a held-out lemma makes pass@k (**AI2**) meaningless, so held-out facts are removed before the index is built and never reach the saved copy:

* `benchmarks/proving/holdout.toml` lists the held-out facts, theories and sessions: the lemmas of the [benchmark](#held-out-benchmark-ai2), the l4v lemmas that follow from them, and the AFP entries they come from.
* Removing a fact also removes any declaration whose text contains the same proposition, such as a copy for another architecture or a locale assumption, and any `lemmas` alias that names it.
* An entry that matches nothing in an indexed session is an error, so a misspelt name cannot leave its lemma in the index.
* A lemma that was restated in different words, or that follows from a held-out one, is not detected. The benchmark has to list those itself.

The `eval` command retrieves from the project’s own theories only, because `Agentic_seL4` cannot load l4v or AFP facts. For the held-out suite it retrieves from what each cut theory can see.

### Held-out benchmark (AI2)

`benchmarks/proving/holdout_suite.toml` registers 24 lemmas that l4v and the AFP first published after 29 August 2026. `proofs/prover/holdout.py` turns each into two obligations:

* **Cut from the source:** the theory is kept up to the lemma and given a new name, and its comments and document text are removed. The lemma and everything after it are absent, so neither a proof nor Sledgehammer can use them.
* **Original and renamed forms:** the renamed form replaces every name that the theory declares and the variables of the statement. Names from imported theories stay, and so do the few that Isabelle also uses.
* **Named, not quoted:** the register holds the location, date and SHA-256 digest of each statement. The repository is public, and quoting the statements would help to put them in training data. A statement that no longer matches its digest is an error.
* **Dated:** `eval` refuses a live run on the suite without `--model-cutoff`. It reports lemmas published after that date apart from the others, and the two forms apart from each other.
* **Audited in part:** the theory text before a lemma comes from pinned sources that use ML and imports the audit forbids. The auditor therefore reads only the statement and the generated proof.

`python3 -m proofs.prover holdout` checks the register and the rebuilt lemmas, and with `--baseline` compares them with older sources. `make test` runs the part that needs no sources. The [protocol](../proposals/holdout-protocol.md) gives the checks, their limits and the rules for reporting. An `AI2` figure needs at least 12 lemmas published after the model’s cut-off, and attempts are not committed because they contain the statements.

## Open questions

* Should the reference model refuse to `narrow` the monitor’s original capabilities, as it refuses to `revoke` them? At present narrowing one breaks I4. `Agentic_Semantics.thy` refuses.
* Can the [`sole_caller` condition](#shared-call-capabilities) be dropped, by adding to `sys_ok` that whoever holds `call` on a tool has its label? If not, should the monitor enforce the condition, or should the reference model stop passing capabilities on, as the seL4 system does?
* Should tool endpoints meet the `tight` condition, or should the reference model taint a tool server with what its clients send it?
* How should bounded-deducibility security be specialised to the concrete sanitiser interface in `monitor.h`?
