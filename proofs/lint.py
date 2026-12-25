#!/usr/bin/env python3
"""Check the style of the project's Isabelle theories, without running Isabelle.

Errors are the rules of the Archive of Formal Proofs that can be checked from
the source (https://www.isa-afp.org/submission/):

* no ``back``, ``sledgehammer`` or ``smt_oracle``;
* ``nitpick``, ``quickcheck`` and ``nunchaku`` only with ``expect``;
* no Isabelle-generated names, such as ``xa``, in an instantiation;
* attributes only on named lemmas.

Warnings are lemmas that no other text in the theories mentions. A warning does
not fail the check, because a result may be meant for readers.

Usage:
    python3 proofs/lint.py
"""

from __future__ import annotations

import re
import sys
import tomllib
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

from prover.extraction import extract_premises, mask_source  # noqa: E402

_BANNED_RE = re.compile(r"(?<![\w'.])(?:back|sledgehammer|smt_oracle)(?![\w'.])")
_FINDER_RE = re.compile(r"(?<![\w'.])(nitpick|quickcheck|nunchaku)(?![\w'.])\s*(\[[^\]]*\])?")
# Isabelle renames a clashing x to xa, then xb. Only x, y and z are covered: names such as
# sa or pda may be deliberate, and xs, ys and zs are the usual names for lists.
_GENERATED_RE = re.compile(r"_tac\s+(?:\(\S+\)\s+)?\"?([xyz]a?[a-e])\b")
_ANONYMOUS_RE = re.compile(r"^[ \t]*(?:lemma|theorem|corollary|proposition)\s*\[", re.MULTILINE)
_NAME_RE = re.compile(r"[^\W\d][\w']*")
_LEMMA_KINDS = frozenset({"lemma", "theorem", "corollary", "proposition"})


def lint_text(file: str, raw: str) -> list[str]:
    """The style errors in one theory."""
    clean, mask = mask_source(raw)
    found: list[tuple[int, str]] = []
    found += [(m.start(), f"{m.group()!r} is not allowed in a finished theory") for m in _BANNED_RE.finditer(mask)]
    found += [
        (m.start(), f"{m.group(1)!r} needs an 'expect' parameter")
        for m in _FINDER_RE.finditer(mask)
        if "expect" not in (m.group(2) or "")
    ]
    found += [
        (m.start(), f"{m.group(1)!r} looks like a name that Isabelle generated; name it yourself")
        for m in _GENERATED_RE.finditer(clean)
        if mask[m.start() : m.start() + 4] == "_tac"
    ]
    found += [(m.start(), "only a named lemma may have attributes") for m in _ANONYMOUS_RE.finditer(mask)]
    return [f"{file}:{raw.count(chr(10), 0, pos) + 1}: {message}" for pos, message in sorted(found)]


def unused_lemmas(theories: dict[str, str], registered: set[str]) -> list[str]:
    """Lemmas whose name appears once, in their own declaration."""
    words: Counter[str] = Counter()
    for raw in theories.values():
        words.update(_NAME_RE.findall(mask_source(raw)[0]))
    return [
        f"{file}:{p.line}: {p.kind} {p.name!r} is not used"
        for file, raw in theories.items()
        for p in extract_premises(Path(file).stem, raw, file)
        if p.kind in _LEMMA_KINDS
        and words[p.name] == 1
        and p.name not in registered
        and not re.search(rf"\b{re.escape(p.name)}\s*\[", p.statement)  # may be used through its attribute
    ]


def main(root: Path = ROOT) -> int:
    theories = {
        str(path.relative_to(root)): path.read_text(encoding="utf-8")
        for path in sorted((root / "proofs" / "theories").rglob("*.thy"))
    }
    with open(root / "project" / "plan.toml", "rb") as f:
        plan = tomllib.load(f)
    registered = {t.get(key, "") for t in plan.get("theorem", []) for key in ("name", "witness")}

    errors = [e for file, raw in theories.items() for e in lint_text(file, raw)]
    warnings = unused_lemmas(theories, registered)
    for e in errors:
        print(f"error: {e}", file=sys.stderr)
    for w in warnings:
        print(f"warning: {w}", file=sys.stderr)
    print(f"proof style: {len(theories)} theory file(s), {len(errors)} error(s), {len(warnings)} warning(s)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
