# Specifications

Each file here describes part of the system as it is meant to be now. Specifications change as the design changes; they are not records of past decisions.

| Specification | Covers |
| --- | --- |
| [sandbox.md](sandbox.md) | Platform, components, monitor operations, revocation clean-up, invariants |
| [proofs.md](proofs.md) | Dynamic policies, permissions that change after boot, declassification, l4v alignment, axiom/non-vacuity checks, AI provenance |

The agent-escape scenario format is specified in [`evaluation/README.md`](../../evaluation/README.md), and the monitor’s control interface in [`monitor.h`](../../sandbox/monitor/include/agentic/monitor.h).

## Changing a specification

* Edit the specification in the same pull request as the code, model or scenarios that the change affects, so that the three stay in step. `make test` checks the parts that can be checked mechanically.
* Write the specification in the present tense, as the current design. Give the reasoning for a choice next to the choice, briefly, and the alternatives only where they are still live.
* Explain why the design changed in the commit message and pull request. `git log -p docs/spec/` is the history; there is no separate decision log.
* Record the research a new feature builds on in [related-work.md](../related-work.md), or say there that none was found.
* Put unresolved points under **Open questions** in the relevant specification, and remove them once they are settled in the text.
