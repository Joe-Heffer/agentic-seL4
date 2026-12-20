"""Diagnostic failure taxonomy for rejected Isabelle/HOL proof attempts.

Classifies Isabelle diagnostics, Nitpick/Quickcheck counterexamples, timeouts,
and ``proofs/audit.py`` rejections into actionable buckets (supporting metric
AI4 in ``docs/project/metrics.md``).
"""

from __future__ import annotations

import re
from enum import StrEnum


class FailureCategory(StrEnum):
    SYNTAX_ERROR = "syntax_error"
    UNKNOWN_FACT = "unknown_fact"
    TYPE_ERROR = "type_error"
    NITPICK_COUNTEREXAMPLE = "nitpick_counterexample"
    TIMEOUT_OR_UNCLOSED = "timeout_or_unclosed"
    AUDIT_FAILURE = "audit_failure"
    OTHER = "other"


FAILURE_CATEGORIES: tuple[str, ...] = tuple(c.value for c in FailureCategory)

_AUDIT_RE = re.compile(
    r"\b(?:sorry|oops|axiomatization|oracle|quick_and_dirty|Skip_Proof|audit)\b",
    re.IGNORECASE,
)

_NITPICK_RE = re.compile(
    r"(?:Nitpick found a counterexample|Quickcheck found a counterexample|"
    r"Counterexample found)",
    re.IGNORECASE,
)

_SYNTAX_RE = re.compile(
    r"(?:Outer syntax error|Inner syntax error|Malformed command|"
    r"Unexpected end of input|Unclosed (?:comment|string|cartouche))",
    re.IGNORECASE,
)

_UNKNOWN_FACT_RE = re.compile(
    r"(?:Undefined fact|Unknown fact|Undefined constant|Undefined type|"
    r"No such lemma|Unknown theorem)",
    re.IGNORECASE,
)

_TYPE_RE = re.compile(
    r"(?:Type unification failed|Clash of types|Type error|"
    r"Ill-typed|Cannot unify)",
    re.IGNORECASE,
)

_TIMEOUT_UNCLOSED_RE = re.compile(
    r"(?:Timeout|Timed out|Time limit exceeded|"
    r"Failed to apply proof method|Failed to finish proof|"
    r"Failed to refine any pending goal|Empty result sequence|"
    r"Unfinished proof)",
    re.IGNORECASE,
)


def classify_failure(
    errors: list[str],
    *,
    nitpick_counterexample: str | None = None,
    timed_out: bool = False,
    audit_errors: list[str] | None = None,
) -> str:
    """Return the primary ``FailureCategory`` string for a rejected attempt."""
    if audit_errors:
        return FailureCategory.AUDIT_FAILURE.value
    if nitpick_counterexample:
        return FailureCategory.NITPICK_COUNTEREXAMPLE.value

    joined = "\n".join(errors)
    if _AUDIT_RE.search(joined):
        return FailureCategory.AUDIT_FAILURE.value
    if _NITPICK_RE.search(joined):
        return FailureCategory.NITPICK_COUNTEREXAMPLE.value
    if _SYNTAX_RE.search(joined):
        return FailureCategory.SYNTAX_ERROR.value
    if _UNKNOWN_FACT_RE.search(joined):
        return FailureCategory.UNKNOWN_FACT.value
    if _TYPE_RE.search(joined):
        return FailureCategory.TYPE_ERROR.value
    if timed_out or _TIMEOUT_UNCLOSED_RE.search(joined):
        return FailureCategory.TIMEOUT_OR_UNCLOSED.value
    return FailureCategory.OTHER.value
