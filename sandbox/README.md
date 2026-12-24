# Secure sandbox

Code for strand 1: the system that contains AI agents and enforces their permissions at run time. Start with [Core concepts](../docs/concepts.md) and [Capabilities and the CDT](../docs/capabilities-and-cdt.md) for background; the authoritative design is in [docs/spec/sandbox.md](../docs/spec/sandbox.md).

| Path | Contents | Status |
| --- | --- | --- |
| `model/agentic_model/` | Executable reference model of the capability monitor: the six operations, the derivation tree, taint, and the revocation clean-up protocol | Working |
| `model/tests/` | Unit tests for the model | Working |
| `monitor/include/agentic/monitor.h` | Control interface between the supervisor and the monitor | Draft |
| `monitor/` (sources) | seL4 implementation of the monitor | Not started; platform in [docs/spec/sandbox.md](../docs/spec/sandbox.md#platform-c1) |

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

What the model leaves out is listed at the end of the specification.

## Next steps

* Test the model against attack, clean-up and benign scenarios in [Agent-escape evaluation](../evaluation/README.md).
* Explore the rest of the learning path in the [documentation hub](../docs/README.md).
