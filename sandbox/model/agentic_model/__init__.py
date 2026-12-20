"""Executable reference model of the Agentic-seL4 capability monitor.

The model states what the monitor must do, in a form that tests and the
agent-escape scenarios can run against before the seL4 implementation exists.
See sandbox/README.md for what it covers and what it leaves out.
"""

from .monitor import (
    CLEANUP_PROPERTIES,
    OPERATIONS,
    RIGHTS,
    Capability,
    Denied,
    Monitor,
    Obj,
    ProtectionDomain,
)

__all__ = [
    "CLEANUP_PROPERTIES",
    "OPERATIONS",
    "RIGHTS",
    "Capability",
    "Denied",
    "Monitor",
    "Obj",
    "ProtectionDomain",
]
