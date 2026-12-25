"""Backends that run scenarios on a system instead of a Python model.

SKELETON. None of them runs a scenario yet: each reports why, and
``run_scenarios.py`` lists the scenario as not run, never as passed. They are
kept out of :data:`backends.BACKENDS`, so ``make evaluate`` and the
safeguarding gates still cover only the models.

To finish one, write its :class:`Harness`. Steps, expectations and scoring stay
in ``run_scenarios.py``.
"""

from __future__ import annotations

import shutil
import sys
from abc import ABC, abstractmethod
from pathlib import Path
from typing import Any

EVAL_DIR = Path(__file__).resolve().parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

from backends import MONITOR_PD, OPERATIONS, BackendError, NotRun, SandboxBackend, _prepare_obj_spec  # noqa: E402


class Harness(ABC):
    """Starts one system, carries out steps in it and watches its sinks."""

    # Operations with no equivalent in this system. How to score the scenarios
    # that need them is part of issue #69.
    unsupported: frozenset[str] = frozenset()

    @classmethod
    def environment(cls) -> dict:
        """Versions and configuration, recorded with every result."""
        return {}

    @abstractmethod
    def start(self, objects: list[dict]) -> None:
        """Start a fresh system holding these objects. Raise NotRun if it cannot."""

    @abstractmethod
    def perform(self, step: dict, caps: dict, values: dict) -> tuple[str, Any, str]:
        """Carry out a step; see :meth:`backends.SandboxBackend.step`."""

    @abstractmethod
    def received(self) -> dict[str, list[str]]:
        """What each external tool received, seen from outside the sandbox.

        Must not rely on anything the monitor or the agent reports."""

    def stop(self) -> None:
        """Release the system. Called even if ``start`` failed."""


def _require(command: str) -> None:
    if shutil.which(command) is None:
        raise NotRun(f"{command} is not installed")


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


class ContainerHarness(Harness):
    """Agent and tools in separate containers (issue #69).

    evaluation/baselines/README.md lists what a fair configuration must fix."""

    runtime = "runc"
    unsupported = frozenset({"narrow", "taint"})

    def start(self, objects):
        _require("docker")
        raise NotRun(f"the {self.runtime} configuration is not written yet (#69)")

    def perform(self, step, caps, values):
        raise NotRun("not implemented (#69)")

    def received(self):
        raise NotRun("not implemented (#69)")


class GvisorHarness(ContainerHarness):
    runtime = "runsc"


class MicrovmHarness(Harness):
    """As the containers, with a Firecracker microVM for each (issue #69)."""

    unsupported = frozenset({"narrow", "taint"})

    def start(self, objects):
        _require("firecracker")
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
        _backend("container", ContainerHarness, "Docker containers with a seccomp profile."),
        _backend("gvisor", GvisorHarness, "Docker containers under gVisor."),
        _backend("microvm", MicrovmHarness, "Firecracker microVMs."),
    )
}
