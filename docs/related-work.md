# Related work

This review records the work that precedes the information flow proofs in this project, chiefly `THM-12` (`dynamic_permission_noninterference`, proposed in [pull request 45](https://github.com/Joe-Heffer/agentic-seL4/pull/45)). It was compiled on 24 December 2026.

## Summary

* Non-interference, unwinding proofs, dynamic labels and taint-based enforcement are all established. `THM-12` applies them.
* A machine-checked Isabelle/HOL proof of non-interference for a capability system whose policy changes at run time was [published in 2018](#capabilities-and-dynamic-policies). The project should not claim to be the first to do this.
* The leak shown by `label_upgrade_leaks` is an instance of a covert channel that has been described for decades.
* Machine-checked security results for LLM agents already exist, including work by [Brijesh Dongol](#ai-agents), who [leads this project](project/objectives.md).
* What this project may add is the particular combination of its monitor design, taint-driven withdrawal of rights and arbitrary agent behaviour. The search behind this review was too limited to establish that.

The provenance record for `THM-12` cites no sources. The ideas below predate it and should be credited whether or not they were consulted.

## How to read the citations

Each entry says how much of the source was read when this review was written.

| Mark | Meaning |
| --- | --- |
| Read | Most of the paper’s argument was read |
| Part | The abstract and the passages relevant to the comparison were read |
| Record | Only the bibliographic record was checked. Statements about the content rest on general knowledge or on another source, and need checking before publication |

No proofs or mechanisations belonging to other authors were checked or re-run.

## Foundations

* J. A. Goguen and J. Meseguer, “Security Policies and Security Models”, IEEE Symposium on Security and Privacy, 1982. [doi:10.1109/sp.1982.10014](https://doi.org/10.1109/sp.1982.10014). *Record.* The origin of non-interference.
* J. A. Goguen and J. Meseguer, “Unwinding and Inference Control”, IEEE Symposium on Security and Privacy, 1984. [doi:10.1109/sp.1984.10019](https://doi.org/10.1109/sp.1984.10019). *Record.* The origin of unwinding, the method of proving a whole-run property from conditions on single steps. `step_consistent` in `Agentic_Dynamic_Flow.thy` is a condition of this kind.
* J. Rushby, “Noninterference, Transitivity, and Channel-Control Security Policies”, SRI International, CSL-92-02, 1992. [Report page](https://www.csl.sri.com/papers/csl-92-2/). *Part.* Treats intransitive policies, gives an unwinding theorem for them with a mechanically checked proof, and relates non-interference to access control through “reference monitor assumptions”.
* D. E. Denning, “A lattice model of secure information flow”, *Communications of the ACM*, 1976. [doi:10.1145/360051.360056](https://doi.org/10.1145/360051.360056). *Record.* The lattice of security labels. Labels as sets ordered by inclusion, as used here, are one instance.

## Label changes as a covert channel

`label_upgrade_leaks` shows that a label raised in response to secret data tells an observer something about that data. This is prior knowledge.

* M. Krohn and E. Tromer, “Noninterference for a Practical DIFC-Based Operating System”, 2009 ([authors’ copy](https://cs-people.bu.edu/tromer/papers/flumecsp.pdf)). *Part.* Section 3 works through a leak caused by implicit (“floating”) label changes in Asbestos and IX, and credits Denning with predicting it. Flume avoids it by having processes change labels only on explicit request. The paper then gives a pen-and-paper non-interference proof in CSP, including declassifiers.
* T. H. Austin and C. Flanagan, “Efficient purely-dynamic information flow analysis”, PLAS 2009. [doi:10.1145/1554339.1554353](https://doi.org/10.1145/1554339.1554353). *Record.* The LLMbda paper below credits this with the “no-high-upgrade” discipline, which stops execution that depends on a secret from raising the label of less secret data.
* Z. Garby, A. D. Gordon and D. Sands (see [AI agents](#ai-agents)) describe a leak of the same family in CaMeL’s flow tracking, where a label is raised only on the branch that runs. They trace the example to Fenton and to Denning.

`tight` removes the channel by ensuring that no write can change a label. This is a configuration condition that achieves by restriction what these disciplines achieve by checks at run time.

## Capabilities and dynamic policies

### Sun, Long and Zhao (2018)

J. Sun, X. Long and Y. Zhao, “A Verified Capability-Based Model for Information Flow Security With Dynamic Policies”, *IEEE Access* 6, 2018. [doi:10.1109/ACCESS.2018.2815766](https://doi.org/10.1109/ACCESS.2018.2815766), [copy](https://lvpgroup.github.io/papers/Access2018.pdf). *Read.*

This is the closest precedent found. The information flow policy is represented by the capabilities that domains hold, and events include sending and receiving messages, granting capabilities and removing rights. The authors prove non-influence (non-interference combined with non-leakage) through dynamic unwinding conditions in Isabelle/HOL. They describe it as, to their knowledge, “the first machine-checked proof of capability-based information security with dynamic policies”.

| Aspect | Sun, Long and Zhao | `THM-12` |
| --- | --- | --- |
| Policy | Which domain may affect which, derived from capabilities, and intransitive | Labels and clearances over sets |
| Who changes rights | Domains, through grant and removal events | A supervisor, and domains passing rights on |
| Data labels and taint | None seen in the model | Taint rises on reading and withdraws outbound rights |
| Message queues | Modelled | Not modelled |
| Agent behaviour | Theorems over event sequences | Arbitrary functions of what each domain sees |
| Link to an implementation | Left as future work | Not done (`THM-11`) |

Their model covers things that ours does not, notably intransitive policies and message queues. A further comparison of their unwinding conditions with ours is needed.

### Other work on dynamic policies

* R. Leslie, “Dynamic Intransitive Noninterference”, 2006. *Record,* as described by Sun, Long and Zhao: a pen-and-paper proof extending Rushby’s method.
* S. Eggert and R. van der Meyden, “Dynamic intransitive noninterference revisited”, *Formal Aspects of Computing*, 2017. [doi:10.1007/s00165-017-0430-6](https://doi.org/10.1007/s00165-017-0430-6). *Record.* Alternative semantics for policies that change.
* N. Broberg and D. Sands, “Flow Locks: Towards a Core Calculus for Dynamic Flow Policies”, ESOP 2006. [doi:10.1007/11693024_13](https://doi.org/10.1007/11693024_13). *Record.*
* A. Askarov and S. Chong, “Learning is Change in Knowledge: Knowledge-Based Security for Dynamic Policies”, CSF 2012. [doi:10.1109/csf.2012.31](https://doi.org/10.1109/csf.2012.31). *Record.*

## Operating systems

### seL4

* T. Murray et al., “Noninterference for Operating System Kernels”, CPP 2012. [doi:10.1007/978-3-642-35308-6_12](https://doi.org/10.1007/978-3-642-35308-6_12). *Record.*
* T. Murray et al., “seL4: From General Purpose to a Proof of Information Flow Enforcement”, IEEE Symposium on Security and Privacy, 2013. [doi:10.1109/sp.2013.35](https://doi.org/10.1109/sp.2013.35), [copy](https://sel4.systems/Research/pdfs/sel4-from-general-purpose-to-proof-information-flow-enforcement.pdf). *Part.* A machine-checked intransitive non-interference proof that applies to the C implementation. Communication interfaces between partitions are required to be static. This is the result that `THM-11` would need to connect with.
* T. Sewell et al., “seL4 Enforces Integrity”, ITP 2011. [doi:10.1007/978-3-642-22863-6_24](https://doi.org/10.1007/978-3-642-22863-6_24). *Record.*

### Information flow control systems

* P. Efstathopoulos et al., “Labels and event processes in the Asbestos operating system”, SOSP 2005. [doi:10.1145/1095810.1095813](https://doi.org/10.1145/1095810.1095813). *Record.*
* N. Zeldovich, S. Boyd-Wickizer, E. Kohler and D. Mazières, “Making information flow explicit in HiStar”, OSDI 2006. *Record.* The DOI [10.1145/2018396.2018419](https://doi.org/10.1145/2018396.2018419) belongs to the 2011 *Communications of the ACM* version.
* A. Azevedo de Amorim et al., “A Verified Information-Flow Architecture”, POPL 2014 ([doi:10.1145/2535838.2535839](https://doi.org/10.1145/2535838.2535839)) and *Journal of Computer Security*, 2016 ([arXiv:1509.06503](https://arxiv.org/abs/1509.06503)). *Part.* A Coq proof of non-interference for dynamic information flow control, carried by refinement down to a machine model. A guide for how `THM-11` might be structured.
* D. Stefan, A. Russo, J. C. Mitchell and D. Mazières, “Flexible dynamic information flow control in Haskell”, Haskell Symposium, 2011. [doi:10.1145/2034675.2034688](https://doi.org/10.1145/2034675.2034688). *Record.*

## AI agents

* B. Dongol, “On the Relative Security of Prompt Injection: Mechanised Definitions, Defences and Verdicts for LLM Agents (Extended Version)”, [arXiv:2611.11506](https://arxiv.org/abs/2611.11506), 2026. *Part.* A runtime monitor holds capabilities, and a “fence” revokes tools at the first untrusted read and never grants them back. The fence theorem and verdicts on 25 example agents are proved in Isabelle/HOL using relative security, which compares an agent with a reference that never obeys untrusted content. The fence resembles the way `raise_taint` withdraws outbound rights. The two differ in what they assume about the model and in what counts as a leak, so they are likely to be complementary.
* Z. Garby, A. D. Gordon and D. Sands, “The LLMbda Calculus: AI Agents, Conversations, and Information Flow”, [arXiv:2602.20064](https://arxiv.org/abs/2602.20064), 2026. *Part.* A termination-insensitive probabilistic non-interference theorem for a calculus of agents with dynamic labels, mechanised in Lean.
* M. Costa et al., “Securing AI Agents with Information-Flow Control”, [arXiv:2505.23643](https://arxiv.org/abs/2505.23643), 2025. *Part.* The Fides planner tracks confidentiality and integrity labels. It states guarantees for non-interference on integrity and for a weaker form of confidentiality that does not prevent implicit flows.
* E. Debenedetti et al., “Defeating Prompt Injections by Design”, [arXiv:2503.18813](https://arxiv.org/abs/2503.18813), 2025. *Part.* CaMeL separates control flow from untrusted data and checks capabilities when tools are called.
* Y. Louck, “Securing LLM-Agent Long-Term Memory Against Poisoning”, [arXiv:2606.24322](https://arxiv.org/abs/2606.24322), 2026. *Part.* Origin-bound authority for agent memory, checked with TLA+ on a bounded model. The paper leaves an unbounded proof as future work.
* A. Kravchenko et al., “APPA: Recoverable Information-Flow Control for Real-World LLM Agents”, [arXiv:2607.24625](https://arxiv.org/abs/2607.24625), 2026. *Part.* Addresses the way taint that only rises can strand a task. No mention of mechanised proof was found.

## Declassification

These matter for `THM-08` and `THM-09`, and the Isabelle entries may be reusable.

* A. Popescu, P. Lammich and T. Bauereiss, “Bounded-Deducibility Security”, [Archive of Formal Proofs](https://www.isa-afp.org/entries/Bounded_Deducibility_Security.html), 2014. *Part.*
* S. Kanav, P. Lammich and A. Popescu, “A Conference Management System with Verified Document Confidentiality”, CAV 2014. [doi:10.1007/978-3-319-08867-9_11](https://doi.org/10.1007/978-3-319-08867-9_11). *Record.* The journal version is at [doi:10.1007/s10817-020-09566-9](https://doi.org/10.1007/s10817-020-09566-9).
* B. Dongol, M. Griffin, A. Popescu and J. Wright, “Relative Security: Formally Modeling and (Dis)Proving Resilience Against Semantic Optimization Vulnerabilities”, CSF 2024. [doi:10.1109/csf61375.2024.00027](https://doi.org/10.1109/csf61375.2024.00027), with an [Archive of Formal Proofs entry](https://www.isa-afp.org/entries/Relative_Security.html). *Record* for the paper.

## Wording to use

A description of `THM-12` that stays within the evidence is:

> We prove in Isabelle/HOL a non-interference result for an abstract model of an agent sandbox monitor, in which rights and taints change at run time and agents behave arbitrarily. The proof applies standard unwinding techniques. It assumes a boot configuration in which no write can raise a label.

Claims to avoid without further work are “first”, “novel” and any suggestion that the result applies to seL4 or to the reference model.

## Gaps in this review

* The search used a few web and arXiv queries. It was not systematic, and did not follow the works that cite Sun, Long and Zhao.
* Entries marked *Record* need reading before they are cited in a publication.
* Declassification theory (for example Sabelfeld and Sands’ survey of its dimensions) and language-based information flow are barely covered.
* Capability systems such as EROS and the take-grant model are not covered.
