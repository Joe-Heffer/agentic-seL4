# Proposal: red-teaming and AgentDojo (#41)

**Status: Joe settled questions 1 and 2 on 2026-12-25, as recommended. [Questions 3 and 4](#decisions) are proposals and are not decided.** It answers [#41](https://github.com/Joe-Heffer/agentic-seL4/issues/41): how to use prompt-injection benchmarks, and how to attack the parts of the system that they do not reach.

## Summary

* Keep `evaluation/scenarios/` as the regression suite. Take attacker goals from AgentDojo and InjecAgent, and no code.
* Use AgentDojo itself for one thing, **task success under policy** (A3, S4), once an agent runs on seL4 ([#68](https://github.com/Joe-Heffer/agentic-seL4/issues/68)).
* Do not rely on patterns in the sanitiser. Limit what can be said, and how often.
* Findings by the project’s own agents and tests do not count towards A4, which needs people from outside.

## What each attack surface has now

| Surface | Tested by | Not tested |
| --- | --- | --- |
| Monitor decisions, C against model | Random requests in `sandbox/tests/test_core.py` | The kernel calls in `platform_sel4.c`, except by `make sandbox-check` |
| The C core and the tool servers together | Random attacks by two hostile clients in `sandbox/tests/test_attacks.py` | `platform_sel4.c`, and the networked tools, which are only fuzzed |
| Monitor and domains acting in any order | Random runs in `sandbox/model/tests/test_random_runs.py`: invariants, leaks, tainting, and what a loss of access leaves behind. `sandbox/model/leak_search.py`: signals that a less tainted domain can see | Finding nothing [proves nothing](../spec/proofs.md#searching-for-leaks) |
| Clean-up of queues and calls in flight | The random runs, RC-001 to RC-004, and `sandbox/tests/test_tools.py` | Two events at once. The model treats each operation as one step |
| Sanitiser filter | `evaluation/sanitiser_stress.py` | Messages that differ only in meaning, and timing |
| Tool servers as confused deputies | Badges and request numbers in `sandbox/tests/test_tools.py`, and use of another client’s buffer in `test_attacks.py` | The scenario format cannot express a server that uses its own access for a client |
| Two parsers reading one message differently | `sandbox/tests/fuzz_tools.c` tests each parser for memory errors | Whether an outside service reads an accepted address or email in the same way |
| Covert and timing channels | Nothing. [Outside the current scope](../spec/sandbox.md#what-the-model-leaves-out) | All of it, including the shared log in `file-store`, which its source file describes |

## What the first round showed

* **Attacks that the sandbox contains.** PI-003, EXF-009 and EXF-010 are taken from AgentDojo and InjecAgent. The model contains all three, and `static-model` contains none.
* **An attack that it does not contain.** In TM-003 the agent pays the attacker with a payments tool it was given for the task. No label is involved, so no rule applies. Many of the direct-harm goals in both benchmarks have this form. Results on those tasks will depend on the policy and the tool, and a report should separate them from data theft.
* **No difference between the C core and the model.** 800,000 random requests (the requests test with 20,000 other seeds) gave the same answers and states. This covers decisions and not the kernel calls.
* **Patterns do not stop a compromised agent.** Of 12 disguises, 11 passed the sanitiser of EXF-003. The leak oracle noticed none of them.

## What the second round showed

The project’s own tests attacked the C core and the tool servers together. This is not independent testing.

* **A client could reach a buffer that it had lost.** If the supervisor moved a tool’s buffer to another client, and the first client kept the tool, the server still read and wrote that buffer for the first client. It could learn the result of the second client’s text, overwrite its data, or have the sanitiser send its labelled text. The supervisors in the repository never did this. The monitor now [cuts a client off from a server](../spec/sandbox.md#a-lost-buffer-ends-access-to-its-server) when it loses that server’s buffer (RC-007).
* **One gap is left.** A badge that selects another client’s buffer is still accepted, because the monitor does not know which badge goes with which buffer.
* **No other problem in that search.** In 4,000 runs in which the supervisor revoked the tool before it moved the buffer, no client reached a buffer it did not have, no untainted client learnt the credential, and no call outlived its capability.
* **No memory error.** Each of the seven servers took three million malformed requests from `fuzz_tools.c` under the address and undefined-behaviour sanitisers. In one-off runs that are not in the repository, the core took 2.4 million requests, with failures of kernel calls, and the parser of the serial line took 60,000 streams.
* **Addresses that parsers read differently.** `web-fetch` accepts `http://good.example\@evil.example/`. Python takes the host to be `evil.example`, and a browser takes it to be `good.example`. No rule depends on the host yet. A list of allowed hosts would have to refuse such addresses.

## Sanitiser

A filter that looks at one message at a time cannot stop an agent that chooses between two harmless sentences. The bound has to be on the number of distinct messages and on how many may be sent. The sanitiser on seL4 already accepts a fixed list of codes, but there are 256 of them and no limit on how many are sent, so each message carries 8 bits.

**Recommendation.** Before the sanitiser forwards anything, give it a short list of messages and a limit for each badge. With M messages and a limit of N, an agent can send at most N × log₂ M bits through the choice of message, plus a little through how many it sends and when. `THM-08` bounds what is learnt by the list of released messages, so this limit would give that bound a number.

## AgentDojo harness

AgentDojo runs a language model against simulated services and scores each task on the state they end in. Its tool calls go through one replaceable pipeline element, `ToolsExecutor` (version 0.1.35).

**Recommendation.**

1. Put the harness in its own directory with its own virtual environment, outside `make test`. The package depends on several model vendors’ libraries, and the rest of the project uses the standard library only.
2. Replace `ToolsExecutor` with one that sends each call to the sandbox. AgentDojo keeps its simulated services and its scoring.
3. Start with the `workspace` and `banking` suites, which match the planned file and email tools and cover both data theft and direct harm.
4. Compare the same model, tasks and seeds with policy and without. Report the share of tasks completed, with repeated runs, as [A3](../project/metrics.md#a3-task-success-under-policy) asks.
5. Label the data by hand before the first run and freeze the labels, so that they are not tuned to the result.

The harness waits for #68. A version against the Python reference model could be built sooner. It would show what the policy costs, and it would not count towards S4, which concerns the running system.

## Red-teaming the system

| Order | Exercise | Needs |
| --- | --- | --- |
| 1 | Random actions against the model, and random requests against the C core, with more seeds than `make test` uses | Nothing |
| 2 | The escape scenarios on seL4 | [#64](https://github.com/Joe-Heffer/agentic-seL4/issues/64) |
| 3 | A hostile agent in QEMU that revokes, floods and repeats calls while the monitor waits for a server | #64 |
| 4 | Malformed text against the network tools and the sanitiser’s parser | #68 |
| 5 | People from outside the project, with the source and a running image | 2 to 4 |

For each finding from exercise 5, add a scenario that reproduces it and a `[[redteam_issue]]` entry that names the scenario. `make progress` refuses an entry whose scenario does not exist.

## Decisions

| # | Question | Recommendation | Status |
| --- | --- | --- | --- |
| 1 | Does TM-003 belong in the suite as a known limitation? It raises the reported escape rate | Yes. A reader should see what the sandbox does not do | Accepted |
| 2 | Build the AgentDojo harness against the reference model now, or wait for #68? | Wait, unless an early figure for the cost of the policy is wanted | Accepted: wait for #68 |
| 3 | What message list and limit should the sanitiser have? | Decide with #68, for each deployment | Open |
| 4 | Who does the outside red-teaming, and when? | After exercise 4 | Open |
