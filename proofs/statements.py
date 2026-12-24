#!/usr/bin/env python3
"""Snapshots of what each proved theorem says.

Isabelle checks proofs, not meaning. Weakening a statement, or a definition it
uses, can leave every proof passing. For each proved theorem in
``project/plan.toml``, this writes ``proofs/statements/<id>.txt`` with the
statement, its witness and every project definition they depend on.
``proofs/audit.py`` fails when a snapshot is out of date, so a change of meaning
always appears in a diff that a person can review.

Usage: statements.py [--check]
"""

from __future__ import annotations

import argparse
import re
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

from prover.extraction import _CONST_KINDS, _ELEMENT_RE, _LEMMA_KINDS, extract_premises, mask_source  # noqa: E402
from prover.library import _HEADER_RE, _IMPORT_RE, parse_root  # noqa: E402

SESSION = "Agentic_seL4"
_SYMBOL_RE = re.compile(r"\\<\^?\w+>")
_WORD_RE = re.compile(r"[A-Za-z][\w']*")
_STRING_RE = re.compile(r'"[^"]*"')
# Commands that change what other text means without naming a constant that a
# statement mentions. They are always included.
_AMBIENT_RE = re.compile(
    r"^[ \t]*(?:notation|no_notation|syntax|no_syntax|translations|no_translations|consts|overloading|"
    r"adhoc_overloading|hide_const|hide_type|typedecl|unbundle|bundle|interpretation|global_interpretation)\b"
    r".*(?:\n(?![ \t]*$).*)*",
    re.MULTILINE,
)
# ROOT options under which a build can pass without checking every proof.
_UNSAFE_OPTION_RE = re.compile(r"\b(quick_and_dirty|skip_proofs|condition)\b")


@dataclass(frozen=True)
class Declaration:
    name: str
    kind: str
    theory: str
    text: str
    locale: str
    order: tuple[int, int]


class Theories:
    """The declarations of the theories that the ``Agentic_seL4`` session builds."""

    def __init__(self, directory: Path) -> None:
        self.errors: list[str] = []
        self.built: list[str] = []
        self.declarations: list[Declaration] = []
        self.ambient: list[str] = []
        self._load_session(directory)
        for i, theory in enumerate(self.built):
            raw = (directory / f"{theory}.thy").read_text(encoding="utf-8")
            clean, mask = mask_source(raw)
            self.declarations += [
                Declaration(p.name, p.kind, theory, p.statement, p.locale, (i, p.line))
                for p in extract_premises(theory, raw, theory)
            ]
            self.ambient += [clean[m.start() : m.end()].strip() for m in _AMBIENT_RE.finditer(mask)]
        self._by_word: dict[str, list[Declaration]] = {}
        for decl in self.declarations:
            if decl.kind not in _CONST_KINDS:
                continue
            for word in {decl.name, *_members(decl)}:
                self._by_word.setdefault(word, []).append(decl)

    def _load_session(self, directory: Path) -> None:
        root = directory / "ROOT"
        if not root.is_file():
            self.errors.append("proofs/theories/ROOT is missing")
            return
        clean, _ = mask_source(root.read_text(encoding="utf-8"))
        for option in sorted(set(_UNSAFE_OPTION_RE.findall(clean))):
            self.errors.append(f"proofs/theories/ROOT must not set {option!r}")
        session = next((s for s in parse_root(root, "") if s.name == SESSION), None)
        if session is None:
            self.errors.append(f"proofs/theories/ROOT does not define session {SESSION}")
            return

        def visit(name: str) -> None:
            path = directory / f"{name}.thy"
            if name in self.built or not path.is_file():
                return
            header = _HEADER_RE.search(mask_source(path.read_text(encoding="utf-8"))[0])
            for quoted, bare in _IMPORT_RE.findall(header.group("imports")) if header else ():
                visit((quoted or bare).rpartition(".")[2])
            self.built.append(name)

        for name in session.roots:
            visit(name)

    def lemma(self, theory: str, name: str) -> Declaration | None:
        return next(
            (d for d in self.declarations if (d.theory, d.name) == (theory, name) and d.kind in _LEMMA_KINDS), None
        )

    def definitions_for(self, *texts: str) -> list[Declaration]:
        """Every project definition that ``texts`` depend on, directly or not.

        Matching is by name, so a variable that shares a constant's name adds
        a definition that is not needed. None is left out.
        """
        found: set[Declaration] = set()
        queue = list(texts)
        while queue:
            for word in _words(queue.pop()):
                for decl in self._by_word.get(word, ()):
                    if decl not in found:
                        found.add(decl)
                        queue.append(decl.text)
        return sorted(found, key=lambda d: d.order)


def _words(text: str) -> set[str]:
    return set(_WORD_RE.findall(_SYMBOL_RE.sub(" ", text)))


def _members(decl: Declaration) -> list[str]:
    """Fields and constructors, which are used without naming their type."""
    _, mask = mask_source(decl.text)
    if decl.kind == "record":
        return re.findall(r"([A-Za-z][\w']*)\s*::", mask)
    if decl.kind in ("datatype", "codatatype"):
        # Constructors follow "=" or "|". Selectors, as in (hd: 'a), come before ":".
        return re.findall(r"[=|]\s*(?:[A-Za-z][\w']*\s*:\s*)?([A-Za-z][\w']*)", mask) + re.findall(
            r"([A-Za-z][\w']*)\s*:(?!:)", mask
        )
    return []


def _tidy(prop: str) -> str:
    return " ".join(prop.split())


def hypotheses(statement: str) -> list[str] | None:
    """The ``assumes`` of a statement, or None if some are not written there."""
    clean, mask = mask_source(statement)
    elements = list(_ELEMENT_RE.finditer(mask))
    found: list[str] = []
    for m, end in zip(elements, [*(e.start() for e in elements[1:]), len(clean)]):
        if m.group() == "assumes":
            found += [_tidy(s[1:-1]) for s in _STRING_RE.findall(clean[m.end() : end])]
    shows = next((m.end() for m in elements if m.group() in ("shows", "obtains")), 0)
    if re.search(r"\\<Longrightarrow>|==>|⟹", clean[shows:]) or re.search(r"\b(?:if|when)\b", mask[shows:]):
        return None
    return found


def render(theories: Theories, thm: dict) -> str | None:
    """The snapshot for one register entry, or None if a declaration is missing."""
    names = [thm["name"], *([thm["witness"]] if thm.get("witness") else [])]
    lemmas = [theories.lemma(thm["theory"], n) for n in names]
    if None in lemmas:
        return None
    texts = [d.text for d in lemmas]
    parts = [
        f"{thm['id']} {thm['name']}\n\n"
        "Generated by proofs/statements.py (make statements). A change here is a change to\n"
        "what the theorem means: review it against docs/spec/ before accepting it.",
        "== Theorem ==",
        texts[0],
    ]
    if len(texts) > 1:
        parts += ["== Witness ==", texts[1]]
    parts.append("== Definitions ==")
    parts += [f"[{d.theory}]\n{d.text}" for d in theories.definitions_for(*texts)]
    if theories.ambient:
        parts += ["== Notation and other global commands ==", *theories.ambient]
    return "\n\n".join("\n".join(line.rstrip() for line in p.splitlines()) for p in parts) + "\n"


def expected(plan: dict, theories: Theories) -> dict[str, str]:
    """File name and contents of every snapshot that should exist."""
    out = {}
    for thm in plan.get("theorem", []):
        if thm.get("status") == "proved" and (text := render(theories, thm)) is not None:
            out[f"{thm['id'].lower()}.txt"] = text
    return out


def stale(plan: dict, theories: Theories, root: Path) -> list[str]:
    directory = root / "proofs" / "statements"
    want = expected(plan, theories)
    have = {p.name: p.read_text(encoding="utf-8") for p in directory.glob("*.txt")}
    return sorted(n for n in want.keys() | have.keys() if want.get(n) != have.get(n))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="report out-of-date snapshots without writing them")
    args = ap.parse_args(argv)
    plan = tomllib.loads((ROOT / "project" / "plan.toml").read_text(encoding="utf-8"))
    theories = Theories(ROOT / "proofs" / "theories")
    changed = stale(plan, theories, ROOT)
    if args.check:
        for name in changed:
            print(f"error: proofs/statements/{name} is out of date", file=sys.stderr)
        return 1 if changed else 0
    want = expected(plan, theories)
    directory = ROOT / "proofs" / "statements"
    directory.mkdir(exist_ok=True)
    for name in changed:
        if name in want:
            (directory / name).write_text(want[name], encoding="utf-8")
        else:
            (directory / name).unlink()
        print(f"updated proofs/statements/{name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
