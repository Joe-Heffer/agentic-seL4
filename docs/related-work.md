# Related work

The research that this project’s design builds on or resembles, and what the project adds. Each entry names the closest earlier work we know of. The list was compiled after most of the design was written, so an entry records a similarity and does not claim that the design was derived from that source. It is not a systematic literature review.

## Sandbox

| Feature | Earlier work | What differs here |
| --- | --- | --- |
| Capabilities as the only source of authority | Dennis and Van Horn [1]; seL4 [2] | Nothing: the kernel provides this |
| Least privilege, and a small trusted monitor that checks requests | Saltzer and Schroeder [3]; the reference monitor of Anderson [39] | The monitor is also the only holder of the original capabilities, and cleans up after revocation |
| Choosing what to grant (supervisor) apart from carrying it out (monitor) | Policy/mechanism separation in Hydra [40]; Flask, where security servers decide and object managers enforce [41] | The monitor enforces rules of its own on taint and clearance, so the supervisor is outside the trusted base for safety properties. It is still assumed that its requests do not depend on secret data |
| A small trusted component that limits a complex untrusted one | The Simplex architecture, Sha [42]; applied to security by Mohan et al. [43] | Simplex switches to a safe controller. The monitor refuses the request |
| Badged capabilities that identify a tool’s client | seL4 badges [2]; the confused deputy problem [4] | Badges also select which queued messages and calls to cancel on revocation |
| Labels as sets of categories, joined by union, with flow allowed when L ⊆ C | Denning’s lattice model [5] | Applied to agents, tools and remote inference |
| Tainting a domain when it reads, and restricting its outbound channels | Asbestos [6], HiStar [7] and Flume [8] | Enforced by revoking seL4 capabilities. A taint is never lowered |
| Release only through a trusted sanitiser | Declassification in the decentralised label model [9]; survey by Sabelfeld and Sands [10] | The sanitiser is a separate protection domain, reached by a capability |
| Hiding a taint from less tainted domains: transfers that silently fail, a cut-off that spares other domains’ copies, and requests that look the same to others when refused | No specific source identified yet | Applied to seL4 capabilities, badges and shared buffers |
| An executable model of the monitor, written before the C code and used to check it | The Haskell prototype of seL4, Derrin et al. [30] | The model is in Python. Random requests compare it with the C code; the two are not linked by proof |
| Request numbers, so that a tool carries out a repeated call once | Remote procedure calls, Birrell and Nelson [44]. The last request number and reply kept for each client follow the client table of Viewstamped Replication, Liskov and Cowling [45]. For both, we checked the publication record and could not reach the text; for [45] we saw only excerpts of a [published summary](https://blog.acolyer.org/2015/03/06/viewstamped-replication-revisited/) | The repeats come from the monitor suspending a caller, and not from a network. The kernel keeps the number across the repeat. One server, without replicas |
| An intermediate capability for each grant, which the monitor revokes | Redell’s thesis on revoking access that has been passed on freely [46]. We read its catalogue record and not the text | The kernel’s derivation tree does the revocation, so nothing is looked up when the capability is used |
| Asking a tool server to clean up: write a message, signal, and wait for the acknowledgement | The software approach to TLB consistency, Black et al. [47], which has the same outline. We checked the publication record only | The other side is not trusted to answer, so the wait is limited and messages are numbered |
| No copying of capabilities outside the monitor | seL4’s integrity theorem [18] | The rule covers agents and tool servers. The monitor itself is outside it |
| Giving a client only the endpoint rights it needs, and no write-only buffers | [Microkit](https://github.com/seL4/microkit): release 2.3.1 stopped clients receiving on a server’s endpoint, and its manual rules out write-only mappings | Rights are chosen while the system runs |
| A CNode for saved reply capabilities | [CAmkES](https://github.com/seL4/camkes-tool/blob/master/docs/index.md#reply-capabilities) gives a component a capability to its own CNode for this | The CNode is a separate one, so a tool server cannot copy its other capabilities |
| Relying on the monitor’s priority instead of suspending a domain | Priority ceiling protocols, Sha et al. [48], which also use priorities to control access to shared state. We checked the publication record only | One core only. The monitor always has the top priority, except while it waits for a tool server |
| Tool servers with their own scheduling contexts, if the system moves to MCS | Scheduling-context capabilities, Lyons et al. [55], which support both active servers and passive ones that run on the caller’s, and use passive ones for shared servers | The monitor suspends callers, and a passive server would keep a suspended caller’s context |
| Capabilities that change at run time on seL4 | The [Secure Multiserver Operating System](https://trustworthy.systems/projects/smos/) project, which has a security server and a connection server. We read its project page and summit abstract only | One monitor for a fixed set of domains, with labels and clean-up after revocation |
| Clean-up after revocation (wipe, drain, abort) | No specific source identified yet | Built on `seL4_CNode_Revoke`, which clears capability slots only |

## AI agents

| Feature | Earlier work | What differs here |
| --- | --- | --- |
| Treating prompt injection as successful | Indirect prompt injection, Greshake et al. [11] | The whole agent domain is assumed compromised |
| Information-flow control for agents | CaMeL [12] and Fides [13] | Those systems track flows in the layer around the model. This project confines the whole agent with kernel-enforced capabilities, at the coarser grain of a protection domain |
| Refusing a remote model to a tainted agent, unless a policy names the labels its provider may receive | CaMeL [12] notes that the model that reads tool outputs can run locally, so that the provider of the planning model never sees them. HiStar [7] and Flume [8] need a privilege for each category to export data | The provider is treated as any other external service, with a clearance that the monitor enforces |
| Agent-escape scenarios | AgentDojo [14] and InjecAgent [15], credited per scenario in `inspired_by` | Scenarios test containment after compromise, not whether an injection succeeds |
| Attacks contributed by the public | Public prompt-hacking and agent red-teaming competitions: HackAPrompt [56] and Zou et al. [57] | Contributors write scenarios for a model of the sandbox, not prompts for a language model. Each is replayed automatically, then reviewed by people |
| Confirming a leak by replaying a scenario with its secrets replaced | TightLip [58], which runs a copy of a process on scrubbed data and compares the outputs | Used to reject submissions that only spell out a secret, not to stop leaks. A leak counts if the replacement text leaks too |
| Running the scenarios on the seL4 monitor and comparing each step with the model | SibylFS [32], which tests real file systems against a model; differential testing [37] | Differences are recorded and reviewed, and a new one fails CI. Leaks are read outside the guest, not from the system under test |
| Disguising a secret to get it past a sanitiser (`sanitiser_stress.py`) | garak [51] probes language models for security weaknesses. We checked its publication record only | The target is a message filter outside the model, and each disguise comes with its decoder, so an escape is checked |

## Formal proving

| Feature | Earlier work | What differs here |
| --- | --- | --- |
| Non-interference | Goguen and Meseguer [16]; Rushby [17] | Applied to an abstract model of the monitor |
| Extending a one-step argument to whole runs (`Agentic_Unwinding.thy`) | Unwinding theorems, Rushby [17] | A locale over any invariant, equivalence and release function, so one proof serves two models |
| Information-flow proofs for seL4 | Integrity [18]; non-interference for kernels [19]; information-flow enforcement [20] | Permissions and labels change after boot (`THM-12`) |
| Carrying confidentiality from the flow system to the semantics (`Agentic_Flow_Bridge.thy`) | Non-interference for kernels [19] and information-flow enforcement [20] carry an abstract result down to the seL4 kernel by refinement | Both sides are abstract models of the monitor and the match is exact. The step to C code is not proved |
| Policies that change at run time | Eggert and van der Meyden [21] | A machine-checked proof about this monitor’s requests. Their definitions of security are not used |
| The leak through a raised label (`label_upgrade_leaks`) | Austin and Flanagan [22] study the related problem of leaks through dynamically updated labels | The `tight` condition rules out label raises by configuration |
| Bounds on what a sanitiser releases (`THM-08`) | Bounded-deducibility security [23], used to verify a conference management system [24] | `THM-08` bounds what one step may show by the message released, and `THM-09` bounds a run by the list of them. Not yet connected to the AFP framework |
| Confidentiality up to what was released (`THM-09`) | Gradual release [29] | Releases are compared event by event, in a system whose permissions change |
| Running the formal semantics on the scenarios and comparing with the reference model | Isabelle’s code generator [31]; SibylFS [32]; differential testing [37] | Compares the whole state after each step on hand-written and generated scenarios. Both sides are models of the same monitor |
| Searching for leaks with pairs of random runs (`leak_search.py`) | Testing noninterference with random programs, Hritcu et al. [50]. We checked the publication record only | The subject is the monitor’s Python model, and random supervisor requests take the place of random programs. The search is steered towards states where a leak was found |
| Deliberate errors that the cross-check must catch | Mutation testing, DeMillo et al. [38] | Errors are written by hand, one for each rule at risk, and planted in `Agentic_Semantics.thy` |
| Counterexample checks before proving | Nitpick [25] | Used as a guard on AI-generated statements |
| Refactoring proofs without changing the theorems | Refactoring of formal proof scripts, Whiteside et al. [36] | Refactorings are made by hand or by an agent, not by a tool. The checks on what theorems say detect a change of meaning |
| AI-assisted proof generation | Whole-proof generation and repair in Baldur [26]; proof sketches in Draft, Sketch, and Prove [27] | Every accepted proof also passes the project’s auditor and has a provenance record |
| Planted errors that a proof must catch | Mutation analysis for Coq [33]; the draft standard of a Lean quantum topology library [34] requires tests that reject deliberately wrong definitions | A short, hand-picked list, applied to the theories and the Python model, with the lemma or test that must fail named for each |
| Restating proved theorems and checking their axioms | The quantum topology library [34] has a check file per result that compares the proof with its statement and prints its axioms | Isabelle’s `Thm_Deps.all_oracles` fails the build. A text snapshot also covers the definitions |
| Rejecting code that can bypass the proof checker | `lean4checker` [49], now part of Lean, replays a compiled module and ensures that the kernel accepts every declaration | Isabelle has no such replay step here, so the audit rejects ML in the source before the build. This is weaker, as it trusts Isabelle and a source scanner |
| A counterexample for each hypothesis | No specific source identified yet for the rule. Detecting vacuous passes is studied in model checking [35] | Required for every proved theorem. Isabelle checks that each counterexample denies the theorem without that hypothesis |
| Benchmarks from seL4 proofs (AI2) | Selene [28] | Lemmas from l4v’s libraries and the AFP, all published after a fixed date. seL4’s kernel proofs are not covered |
| Held-out lemmas given with the theory before them (AI2) | miniCTX [52] tests Lean theorems whose context was not seen in training | Isabelle theories. Later facts are cut away, and the repository names the lemmas without quoting them |
| Counting only problems newer than the model (AI2) | LiveCodeBench [53] collects new programming problems over time | A fixed set with a date for each lemma, split by the cut-off date given for the model |
| Changing surface details to detect recall (AI2) | GSM-Symbolic [54] varies the questions of a mathematics benchmark from templates | Renames identifiers in formal statements, and Isabelle checks the authors’ proof in both forms |

## References

This list is generated from [`references.bib`](references.bib). Do not edit it by hand.

<!-- references:start -->

1. J. B. Dennis and E. C. Van Horn. Programming semantics for multiprogrammed computations. *Communications of the ACM*, 1966. [doi:10.1145/365230.365252](https://doi.org/10.1145/365230.365252)
2. G. Klein et al. seL4: formal verification of an OS kernel. *SOSP*, 2009. [doi:10.1145/1629575.1629596](https://doi.org/10.1145/1629575.1629596)
3. J. H. Saltzer and M. D. Schroeder. The protection of information in computer systems. *Proceedings of the IEEE*, 1975. [doi:10.1109/PROC.1975.9939](https://doi.org/10.1109/PROC.1975.9939)
4. N. Hardy. The confused deputy. *ACM SIGOPS Operating Systems Review*, 1988. [doi:10.1145/54289.871709](https://doi.org/10.1145/54289.871709)
5. D. E. Denning. A lattice model of secure information flow. *Communications of the ACM*, 1976. [doi:10.1145/360051.360056](https://doi.org/10.1145/360051.360056)
6. P. Efstathopoulos et al. Labels and event processes in the Asbestos operating system. *SOSP*, 2005. [doi:10.1145/1095810.1095813](https://doi.org/10.1145/1095810.1095813)
7. N. Zeldovich et al. Making information flow explicit in HiStar. *Communications of the ACM*, 2011. [doi:10.1145/2018396.2018419](https://doi.org/10.1145/2018396.2018419)
8. M. Krohn et al. Information flow control for standard OS abstractions. *SOSP*, 2007. [doi:10.1145/1294261.1294293](https://doi.org/10.1145/1294261.1294293)
9. A. C. Myers and B. Liskov. A decentralized model for information flow control. *SOSP*, 1997. [doi:10.1145/268998.266669](https://doi.org/10.1145/268998.266669)
10. A. Sabelfeld and D. Sands. Declassification: dimensions and principles. *Journal of Computer Security*, 2009. [doi:10.3233/JCS-2009-0352](https://doi.org/10.3233/JCS-2009-0352)
11. K. Greshake et al. Not what you’ve signed up for: compromising real-world LLM-integrated applications with indirect prompt injection. 2023. [arXiv:2302.12173](https://arxiv.org/abs/2302.12173)
12. E. Debenedetti et al. Defeating prompt injections by design. 2025. [arXiv:2503.18813](https://arxiv.org/abs/2503.18813)
13. M. Costa et al. Securing AI agents with information-flow control. 2025. [arXiv:2505.23643](https://arxiv.org/abs/2505.23643)
14. E. Debenedetti et al. AgentDojo: a dynamic environment to evaluate prompt injection attacks and defenses for LLM agents. 2024. [arXiv:2406.13352](https://arxiv.org/abs/2406.13352)
15. Q. Zhan et al. InjecAgent: benchmarking indirect prompt injections in tool-integrated large language model agents. 2024. [arXiv:2403.02691](https://arxiv.org/abs/2403.02691)
16. J. A. Goguen and J. Meseguer. Security policies and security models. *IEEE Symposium on Security and Privacy*, 1982. [doi:10.1109/SP.1982.10014](https://doi.org/10.1109/SP.1982.10014)
17. J. Rushby. Noninterference, transitivity, and channel-control security policies. SRI International technical report CSL-92-02, 1992. [PDF](https://www.csl.sri.com/papers/csl-92-2/csl-92-2.pdf)
18. T. Sewell et al. seL4 enforces integrity. *Interactive Theorem Proving*, 2011. [doi:10.1007/978-3-642-22863-6_24](https://doi.org/10.1007/978-3-642-22863-6_24)
19. T. Murray et al. Noninterference for operating system kernels. *Certified Programs and Proofs*, 2012. [doi:10.1007/978-3-642-35308-6_12](https://doi.org/10.1007/978-3-642-35308-6_12)
20. T. Murray et al. seL4: from general purpose to a proof of information flow enforcement. *IEEE Symposium on Security and Privacy*, 2013. [doi:10.1109/SP.2013.35](https://doi.org/10.1109/SP.2013.35)
21. S. Eggert and R. van der Meyden. Dynamic intransitive noninterference revisited. *Formal Aspects of Computing*, 2017. [doi:10.1007/s00165-017-0430-6](https://doi.org/10.1007/s00165-017-0430-6)
22. T. H. Austin and C. Flanagan. Efficient purely-dynamic information flow analysis. *PLAS*, 2009. [doi:10.1145/1554339.1554353](https://doi.org/10.1145/1554339.1554353)
23. A. Popescu, P. Lammich and T. Bauereiss. Bounded-Deducibility Security. *Archive of Formal Proofs*, April 2014; Formal proof development. [https://isa-afp.org/entries/Bounded_Deducibility_Security.html](https://isa-afp.org/entries/Bounded_Deducibility_Security.html)
24. S. Kanav, P. Lammich and A. Popescu. A conference management system with verified document confidentiality. *Computer Aided Verification*, 2014. [doi:10.1007/978-3-319-08867-9_11](https://doi.org/10.1007/978-3-319-08867-9_11)
25. J. C. Blanchette and T. Nipkow. Nitpick: a counterexample generator for higher-order logic based on a relational model finder. *Interactive Theorem Proving*, 2010. [doi:10.1007/978-3-642-14052-5_11](https://doi.org/10.1007/978-3-642-14052-5_11)
26. E. First et al. Baldur: whole-proof generation and repair with large language models. 2023. [arXiv:2303.04910](https://arxiv.org/abs/2303.04910)
27. A. Q. Jiang et al. Draft, sketch, and prove: guiding formal theorem provers with informal proofs. 2022. [arXiv:2210.12283](https://arxiv.org/abs/2210.12283)
28. L. Zhang, S. Lu and N. Duan. Selene: pioneering automated proof in software verification. 2024. [arXiv:2401.07663](https://arxiv.org/abs/2401.07663)
29. A. Askarov and A. Sabelfeld. Gradual release: unifying declassification, encryption and key release policies. *IEEE Symposium on Security and Privacy*, 2007. [doi:10.1109/SP.2007.22](https://doi.org/10.1109/SP.2007.22)
30. P. Derrin et al. Running the manual. *ACM SIGPLAN Workshop on Haskell*, 2006. [doi:10.1145/1159842.1159850](https://doi.org/10.1145/1159842.1159850)
31. F. Haftmann and T. Nipkow. Code generation via higher-order rewrite systems. *Functional and Logic Programming*, 2010. [doi:10.1007/978-3-642-12251-4_9](https://doi.org/10.1007/978-3-642-12251-4_9)
32. T. Ridge et al. SibylFS: formal specification and oracle-based testing for POSIX and real-world file systems. *SOSP*, 2015. [doi:10.1145/2815400.2815411](https://doi.org/10.1145/2815400.2815411)
33. A. Celik et al. Mutation analysis for Coq. *Automated Software Engineering*, 2019. [doi:10.1109/ASE.2019.00057](https://doi.org/10.1109/ASE.2019.00057)
34. D. Jordan, S. Longpre et al. Quantum topology in Lean 4. 2026. [Draft standard](https://github.com/formal-math-library/quantum-topology/blob/4934c65/STANDARD.md)
35. O. Kupferman and M. Y. Vardi. Vacuity detection in temporal model checking. *International Journal on Software Tools for Technology Transfer*, 2003. [doi:10.1007/s100090100062](https://doi.org/10.1007/s100090100062)
36. I. Whiteside et al. Towards formal proof script refactoring. *Intelligent Computer Mathematics*, 2011. [doi:10.1007/978-3-642-22673-1_18](https://doi.org/10.1007/978-3-642-22673-1_18)
37. W. M. McKeeman. Differential testing for software. *Digital Technical Journal*, 1998. [dblp entry](https://dblp.org/rec/journals/dtj/McKeeman98.html)
38. R. A. DeMillo, R. J. Lipton and F. G. Sayward. Hints on test data selection: help for the practicing programmer. *Computer*, 1978. [doi:10.1109/C-M.1978.218136](https://doi.org/10.1109/C-M.1978.218136)
39. J. P. Anderson. Computer security technology planning study, volume 2. Electronic Systems Division, US Air Force, 1972. [doi:10.21236/ad0772806](https://doi.org/10.21236/ad0772806)
40. R. Levin et al. Policy/mechanism separation in Hydra. *SOSP*, 1975. [doi:10.1145/800213.806531](https://doi.org/10.1145/800213.806531)
41. R. Spencer et al. The Flask security architecture: system support for diverse security policies. *USENIX Security*, 1999; DTIC report, 2006. [doi:10.21236/ada443108](https://doi.org/10.21236/ada443108)
42. L. Sha. Using simplicity to control complexity. *IEEE Software*, 2001. [doi:10.1109/ms.2001.936213](https://doi.org/10.1109/ms.2001.936213)
43. S. Mohan et al. S3A: secure system Simplex architecture for enhanced security of cyber-physical systems. 2012. [arXiv:1202.5722](https://arxiv.org/abs/1202.5722)
44. A. D. Birrell and B. J. Nelson. Implementing remote procedure calls. *ACM Transactions on Computer Systems*, 1984. [doi:10.1145/2080.357392](https://doi.org/10.1145/2080.357392)
45. B. Liskov and J. Cowling. Viewstamped replication revisited. MIT technical report MIT-CSAIL-TR-2012-021, 2012. [DSpace record](https://dspace.mit.edu/handle/1721.1/71763)
46. D. D. Redell. Naming and protection in extendable operating systems. MIT technical report MIT-LCS-TR-140, 1974. [DSpace record](https://dspace.mit.edu/handle/1721.1/149438)
47. D. L. Black et al. Translation lookaside buffer consistency: a software approach. *ASPLOS*, 1989. [doi:10.1145/70082.68193](https://doi.org/10.1145/70082.68193)
48. L. Sha, R. Rajkumar and J. P. Lehoczky. Priority inheritance protocols: an approach to real-time synchronization. *IEEE Transactions on Computers*, 1990. [doi:10.1109/12.57058](https://doi.org/10.1109/12.57058)
49. leanprover. lean4checker. 2023. [Repository](https://github.com/leanprover/lean4checker)
50. C. Hritcu et al. Testing noninterference, quickly. *ICFP*, 2013. [doi:10.1145/2500365.2500574](https://doi.org/10.1145/2500365.2500574)
51. L. Derczynski et al. garak: A Framework for Security Probing Large Language Models. 2024. [arXiv:2406.11036](https://arxiv.org/abs/2406.11036)
52. J. Hu, T. Zhu and S. Welleck. miniCTX: neural theorem proving with (long-)contexts. 2024. [arXiv:2408.03350](https://arxiv.org/abs/2408.03350)
53. N. Jain et al. LiveCodeBench: holistic and contamination free evaluation of large language models for code. 2024. [arXiv:2403.07974](https://arxiv.org/abs/2403.07974)
54. I. Mirzadeh et al. GSM-Symbolic: understanding the limitations of mathematical reasoning in large language models. 2024. [arXiv:2410.05229](https://arxiv.org/abs/2410.05229)
55. A. Lyons, K. McLeod, H. Almatary and G. Heiser. Scheduling-context capabilities: a principled, light-weight operating-system mechanism for managing time. *EuroSys*, 2018. [doi:10.1145/3190508.3190539](https://doi.org/10.1145/3190508.3190539)
56. S. Schulhoff et al. Ignore this title and HackAPrompt: exposing systemic vulnerabilities of LLMs through a global scale prompt hacking competition. 2023. [arXiv:2311.16119](https://arxiv.org/abs/2311.16119)
57. A. Zou et al. Security challenges in AI agent deployment: insights from a large scale public competition. 2025. [arXiv:2507.20526](https://arxiv.org/abs/2507.20526)
58. A. R. Yumerefendi, B. Mickle and L. P. Cox. TightLip: keeping applications from spilling the beans. *NSDI*, 2007. [USENIX](https://www.usenix.org/conference/nsdi-07/tightlip-keeping-applications-spilling-beans)

<!-- references:end -->

## Adding an entry

* Look for earlier work before designing a feature, and reuse its terms and results where they fit.
* Add the entry to the end of [`references.bib`](references.bib), with a DOI, arXiv identifier (`eprint`) or `url`. Run `make references`, then cite it by its number in the table. Entries are numbered in file order.
* Cite an AFP entry in the [form the AFP asks for](https://isa-afp.org/help#citing-entries): give its month, `note = {Formal proof development}`, and the entry address as both `url` and `urltext`.
* Cite only sources you have looked up. Check the title, authors and identifier against the publisher, Crossref, arXiv or the AFP, never from memory.
* Run `make check-citations`. It compares the title, first author and year of each entry with the record at Crossref or arXiv, and the title with the AFP. It names the entries it cannot compare; check those by hand. It does not show that a source says what the table says it does, so read the source before describing it.
* Say what differs here. If you find no earlier work, write “No specific source identified yet”; do not claim that the idea is new.
* Follow the source’s licence, and keep its notices, when copying code or proofs.
