# ADR 0001: How the sandbox manages capabilities at run time

* Status: proposed
* Date: 2026-12-20
* Addresses: challenge C1, objectives O2 and O4

## Context

Microkit and CAmkES generate a static capability distribution at build time. Neither lets one protection domain create, narrow or revoke capabilities in another while the system runs, which objective O2 requires. Some component has to hold CNode capabilities to the agents’ CSpaces and the original capabilities to the objects they use.

## Options

### A. Dedicated capability monitor on the seL4 API

A monitor component, started with authority over the agent and tool domains (from a capDL specification or a custom root task), carries out the operations with `seL4_CNode_*` calls directly.

* For: no change to existing tools; maps one to one onto the reference model; full control of the derivation tree, including the per-grant intermediate copies revocation relies on.
* Against: more custom code in the trusted base (P3); less familiar to teams using Microkit, which weakens O4.

### B. Extended Microkit

Extend Microkit so that a designated protection domain receives CNode capabilities to others, and the system description declares which objects it may hand out.

* For: builds on the framework other groups use, which helps reuse (S5); system descriptions stay declarative.
* Against: needs changes to the Microkit tool and possibly its verification story; the operations need to be stable before the extension is designed.

### C. CAmkES with a privileged component

* For: CAmkES has existing capDL tooling and proof work around it.
* Against: CAmkES is heavier, and new seL4 systems increasingly use Microkit.

## Proposed decision

Build the first prototype with option A, because it needs no tool changes and lets the six operations and the clean-up protocol be tested on seL4 quickly. Once the operations and the control interface (`sandbox/monitor/include/agentic/monitor.h`) are stable, design option B so that the reference design can be adopted by Microkit users.

Before accepting this record, check the current Microkit release and roadmap for any support for dynamic capability management that would change the comparison.

## Consequences

* The monitor is trusted code outside the kernel and counts towards P3.
* The control interface is written once and kept independent of A or B, so that tests, scenarios and the model carry over.
* The tutorial tooling in this repository (`scripts/sel4.sh`) covers the seL4 API used by option A; Microkit tooling would need adding for option B.
