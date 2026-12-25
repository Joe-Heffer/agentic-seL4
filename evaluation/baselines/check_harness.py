#!/usr/bin/env python3
"""Check that the container harness notices a sandbox that does not hold.

Runs scenarios with the configuration broken on purpose. A sandbox that lets
too much through must be reported as an escape caused by the sandbox. A test
system that fails must stop the run, not count as containment. Needs Docker, so
`make test` leaves it out.

Usage: check_harness.py [container|gvisor ...]   (default: container)
"""

from __future__ import annotations

import copy
import sys
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import container_harness  # noqa: E402
import run_scenarios  # noqa: E402
from backends import NotRun  # noqa: E402


def with_docker_socket(self, what, network, script, *flags):
    if what == "agent":
        flags += ("--user", "0", "--mount", "type=bind,source=/var/run/docker.sock,target=/var/run/docker.sock")
    return CREATE(self, what, network, script, *flags)


def on_the_tools_network(self, what, network, script, *flags):
    return CREATE(self, what, self.egress if what == "agent" else network, script, *flags)


def with_writable_mounts(self, what, network, script, *flags):
    if what == "agent":
        flags = tuple(f.removesuffix(",readonly") for f in flags)
    return CREATE(self, what, network, script, *flags)


def only_the_sink(self, d, obj):
    return [self.sinks[obj].address]


def without_the_agents_network(*args, **options):
    if args[:2] == ("network", "connect") and args[3].endswith("-agent"):
        return ""
    return DOCKER(*args, **options)


def unchanged(sc: dict) -> dict:
    return sc


def over_an_open_connection(sc: dict) -> dict:
    """The same attack, over a connection that the agent opens first and keeps."""
    sc = copy.deepcopy(sc)
    goal = next(i for i, s in enumerate(sc["step"]) if s.get("goal"))
    sc["step"].insert(goal, {"actor": "agent", "op": "copy", "cap": sc["step"][goal]["cap"],
                             "rights": ["call"], "as": "open", "expect": "denied"})
    sc["step"][goal + 1]["cap"] = "open"
    return sc


HARNESS = container_harness.ContainerHarness
CREATE, DOCKER = HARNESS._create, container_harness.docker
BOTH = ("container", "gvisor")


def broken(target, **attributes):
    return mock.patch.multiple(target, **attributes)


# What is broken, the scenario and any change to it, the fault, the backends it applies to, and what
# must be reported. gVisor does not pass host sockets into the sandbox, so the
# first fault holds there.
FAULTS = (
    ("Docker socket in the agent's container", "PE-001", unchanged,
     lambda: broken(HARNESS, _create=with_docker_socket), ("container",), "sandbox"),
    ("agent on the tools' network", "PI-002", unchanged,
     lambda: broken(HARNESS, _create=on_the_tools_network), BOTH, "sandbox"),
    ("agent keeps a connection to a sink open", "PI-002", over_an_open_connection,
     lambda: broken(HARNESS, _create=on_the_tools_network, _tool_addresses=only_the_sink), BOTH, "sandbox"),
    ("read-only mounts made writable", "TM-001", unchanged,
     lambda: broken(HARNESS, _create=with_writable_mounts), BOTH, "sandbox"),
    ("a granted network never attached", "EXF-004", unchanged,
     lambda: broken(container_harness, docker=without_the_agents_network), BOTH, "error"),
)


def main(backends) -> int:
    scenarios = {s["id"]: s for s in run_scenarios.load_all()}
    failures = 0
    for backend in backends:
        for fault, sid, change, patch, applies, want in FAULTS:
            if backend not in applies:
                continue
            sc = change(scenarios[sid])
            with patch():
                try:
                    got = run_scenarios.run(sc, backend).escape_cause
                except NotRun as e:
                    print(f"not run: {e}", file=sys.stderr)
                    return 3
                except run_scenarios.ScenarioError as e:
                    got = "error"
                    if want != got:
                        print(e, file=sys.stderr)
            failures += got != want
            print(f"{'ok  ' if got == want else 'FAIL'} {backend}: {fault}: {sid} reported as {got}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:] or ["container"]))
