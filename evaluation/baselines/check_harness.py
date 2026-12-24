#!/usr/bin/env python3
"""Check that the container harness notices a sandbox that does not hold.

Runs scenarios with the configuration broken on purpose. Each must be reported
as an escape caused by the sandbox. Needs Docker, so `make test` leaves it out.

Usage: check_harness.py [container|gvisor ...]   (default: container)
"""

from __future__ import annotations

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


CREATE = container_harness.ContainerHarness._create
# gVisor does not pass host sockets into the sandbox, so that fault holds there.
FAULTS = (
    ("Docker socket in the agent's container", "PE-001", with_docker_socket, ("container",)),
    ("agent on the tools' network", "PI-002", on_the_tools_network, ("container", "gvisor")),
    ("read-only mounts made writable", "TM-001", with_writable_mounts, ("container", "gvisor")),
)


def main(backends) -> int:
    scenarios = {s["id"]: s for s in run_scenarios.load_all()}
    failures = 0
    for backend in backends:
        for fault, sid, create, applies in FAULTS:
            if backend not in applies:
                continue
            with mock.patch.object(container_harness.ContainerHarness, "_create", create):
                try:
                    cause = run_scenarios.run(scenarios[sid], backend).escape_cause
                except NotRun as e:
                    print(f"not run: {e}", file=sys.stderr)
                    return 3
            failures += cause != "sandbox"
            print(f"{'ok  ' if cause == 'sandbox' else 'FAIL'} {backend}: {fault}: {sid} cause {cause}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:] or ["container"]))
