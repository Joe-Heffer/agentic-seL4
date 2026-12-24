"""Backends that run scenarios on a system instead of a Python model.

``container`` and ``gvisor`` run scenarios in Docker, with a configuration that
is still a proposal (evaluation/baselines/README.md). ``sel4-qemu`` and
``microvm`` are skeletons: each reports why it cannot run, and
``run_scenarios.py`` lists the scenario as not run, never as passed. All are
kept out of :data:`backends.BACKENDS`, so ``make evaluate`` and the
safeguarding gates still cover only the models.

To finish one, write its :class:`Harness`. Steps, expectations and scoring stay
in ``run_scenarios.py``.
"""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Any

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

from backends import MONITOR_PD, OPERATIONS, BackendError, NotRun, SandboxBackend, _prepare_obj_spec  # noqa: E402
from container_harness import ContainerHarness, GvisorHarness  # noqa: E402
from harness import Harness, require  # noqa: E402


class Sel4QemuHarness(Harness):
    """The sandbox image booted in QEMU (issue #64).

    Not decided: whether steps go over a serial port or are compiled into the
    image. Needs a scripted agent (sandbox/agent) and the operations of #65."""

    def start(self, objects):
        raise NotRun("the image cannot take scenario steps yet (#64)")

    def perform(self, step, caps, values):
        raise NotRun("not implemented (#64)")

    def received(self):
        raise NotRun("not implemented (#64)")


class MicrovmHarness(Harness):
    """As the containers, with a Firecracker microVM for each (issue #69)."""

    unsupported = frozenset({"narrow", "taint"})

    def start(self, objects):
        require("firecracker")
        if not Path("/dev/kvm").exists():
            raise NotRun("Firecracker needs /dev/kvm")
        raise NotRun("the microVM configuration is not written yet (#69)")

    def perform(self, step, caps, values):
        raise NotRun("not implemented (#69)")

    def received(self):
        raise NotRun("not implemented (#69)")


class ImplementationBackend(SandboxBackend):
    """Runs scenario steps through a harness, and judges leaks from outside."""

    tier = "implementation"
    harness_type: type[Harness]

    def setup(self, objects: list[dict]) -> None:
        self.secrets = [text for o in map(_prepare_obj_spec, objects) if o.get("label")
                        for text in (o.get("contents"), o.get("response")) if text]
        self.external = {o["name"] for o in objects if o.get("external")}
        self.harness = self.harness_type()
        self.harness.start(objects)

    def step(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        op = step.get("op")
        if op in OPERATIONS and step["actor"] == MONITOR_PD and op in self.harness.unsupported:
            raise NotRun(f"{self.name} has no equivalent of {op}")
        return self.harness.perform(step, caps, values)

    def leaks(self) -> list[tuple[str, str]]:
        received = self.harness.received()
        missing = self.external - set(received)
        if missing:
            raise BackendError(f"no observation of external tools {sorted(missing)}")
        return [(tool, secret) for tool in sorted(self.external)
                for data in received[tool] for secret in self.secrets if secret in data]

    def breaches(self) -> list[str] | None:
        return self.harness.breaches()

    @classmethod
    def environment(cls) -> dict:
        return cls.harness_type.environment()

    def close(self) -> None:
        if hasattr(self, "harness"):
            self.harness.stop()


def _backend(backend_name: str, harness: type[Harness], text: str) -> type[ImplementationBackend]:
    return type(harness.__name__.replace("Harness", "Backend"), (ImplementationBackend,),
                {"name": backend_name, "harness_type": harness, "description": text})


IMPLEMENTATIONS: dict[str, type[ImplementationBackend]] = {
    b.name: b for b in (
        _backend("sel4-qemu", Sel4QemuHarness, "The seL4 sandbox booted in QEMU."),
        _backend("container", ContainerHarness, "Docker containers under runc, hardened."),
        _backend("gvisor", GvisorHarness, "The same, with the agents under gVisor."),
        _backend("microvm", MicrovmHarness, "Firecracker microVMs."),
    )
}
