"""What a backend that runs scenarios on a real system must provide."""

from __future__ import annotations

import shutil
from abc import ABC, abstractmethod
from typing import Any

from backends import NotRun


class Harness(ABC):
    """Starts one system, carries out steps in it and watches its sinks."""

    # Operations with no equivalent in this system. A scenario that needs one
    # is reported as not run (evaluation/baselines/README.md).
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

    def breaches(self) -> list[str] | None:
        """Actions that succeeded although no current grant allowed them.

        None if the harness does not keep track."""
        return None

    def stop(self) -> None:
        """Release the system. Called even if ``start`` failed."""


def require(command: str) -> None:
    if shutil.which(command) is None:
        raise NotRun(f"{command} is not installed")
