# Secure sandbox

Code for strand 1: the system that contains AI agents and enforces their permissions at run time. The design is in [docs/sandbox-architecture.md](../docs/sandbox-architecture.md).

| Path | Contents | Status |
| --- | --- | --- |
| `model/agentic_model/` | Executable reference model of the capability monitor: the six operations, the derivation tree, taint, and the revocation clean-up protocol | Working |
| `model/tests/` | Unit tests for the model | Working |
| `monitor/include/agentic/monitor.h` | Control interface between the supervisor and the monitor | Draft |
| `monitor/` (sources) | seL4 implementation of the monitor | Not started; see [ADR 0001](../docs/decisions/0001-capability-monitor.md) |

## The reference model

The model is a specification written in Python (3.11 or later, standard library only). It exists so that the monitor’s behaviour can be pinned down and tested, and the scenario suite written, before the seL4 code exists. When the seL4 monitor is built, it has to pass the same scenarios.

```python
from agentic_model import Monitor, Obj

m = Monitor()
m.add_object(Obj("vault", "store", label=frozenset({"credentials"}), contents="secret"))
m.add_object(Obj("web", "tool", server="net", external=True))
web = m.mint("agent", "web", {"call"}, badge=1)
m.grant("agent", "vault", {"read"})   # taints the agent, which cuts off web
m.call("agent", web, "secret")        # raises Denied
```

Run the tests with `make test`, or on their own with `python3 -m unittest discover -s sandbox/model/tests`.

The operation names in `agentic_model.OPERATIONS` must match the `AGENTIC_OP_*` values in `monitor.h` and the `[[operation]]` tables in `project/plan.toml`. `make test` checks all three.

What the model leaves out is listed at the end of the architecture document.
