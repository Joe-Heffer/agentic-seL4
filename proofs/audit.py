#!/usr/bin/env python3
"""Static auditor for Isabelle/HOL theories, theorem status and AI provenance.

Checks three invariants without requiring Isabelle to be installed:

1. No trust-bypassing constructs (``axiomatization``, ``oracle``,
   ``quick_and_dirty``, ``Skip_Proof``) appear outside comments, strings or
   cartouches in ``proofs/theories/*.thy``.
2. ``sorry`` and ``oops`` placeholders are accurately counted (for metric V2).
3. Every ``[[theorem]]`` entry in ``project/plan.toml`` matches what is in the
   ``.thy`` files, dynamic-policy proved theorems have a proved non-vacuity
   witness, and AI-generated proofs have a valid provenance TOML record in
   ``proofs/provenance/`` (metric AI5).

Usage:
    audit.py [--strict] [--json]
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from dataclasses import asdict, dataclass, field
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PLAN = ROOT / "project" / "plan.toml"

THEOREM_STATUS_VALUES = ("planned", "stated", "proved")
PROVED_BY_VALUES = ("none", "human", "ai-assisted", "ai-auto")
AI_PROVED_BY = ("ai-assisted", "ai-auto")

FORBIDDEN_TOKENS = ("axiomatization", "oracle", "quick_and_dirty", "Skip_Proof")
SORRY_TOKENS = ("sorry", "oops")

PROVENANCE_REQUIRED_KEYS = ("theorem", "model", "prompt", "tool_version", "date")

_FORBIDDEN_RE = re.compile(r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b")
_SORRY_RE = re.compile(r"\b(" + "|".join(SORRY_TOKENS) + r")\b")

_THEOREM_DECL_RE = re.compile(
    r"^[ \t]*(?:lemma|theorem|corollary|proposition)[ \t]+"
    r'(?:(?:"([^"\n]+)")|([A-Za-z][A-Za-z0-9_\']*))[ \t]*(?::|\[|\bfixes\b|\bassumes\b|\bshows\b|\bobtains\b|\bin\b|\bfor\b|\bwhere\b|=|\()',
    re.MULTILINE,
)

_TOP_LEVEL_CMD_RE = re.compile(
    r"^[ \t]*(?:lemma|theorem|corollary|proposition|definition|fun|function|"
    r"primrec|inductive|inductive_set|datatype|record|type_synonym|locale|"
    r"context|section|subsection|subsubsection|chapter|text|text_raw|"
    r"axiomatization|declare|end|theory|imports|begin|ML|ML_file|notepad|"
    r"interpretation|sublocale|global_interpretation|instantiation|instance|"
    r"lifting_setup|setup_lifting|bundle|unbundle|named_theorems|lemmas|"
    r"abbreviation|consts|overloading|judgment)\b",
    re.MULTILINE,
)


@dataclass
class Finding:
    file: str
    line: int
    token: str


@dataclass
class TheoremDecl:
    name: str
    file: str
    line: int
    has_sorry: bool


@dataclass
class AuditResult:
    theory_files: list[str] = field(default_factory=list)
    sorries: list[Finding] = field(default_factory=list)
    axioms: list[Finding] = field(default_factory=list)
    theorems_found: dict[str, list[TheoremDecl]] = field(default_factory=dict)
    provenance_files: list[str] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return not self.errors and not self.axioms


def _mask_isabelle(text: str) -> tuple[str, str]:
    """Return two equal-length copies of ``text`` preserving all newlines.

    ``no_all`` blanks comments, double-quoted strings and cartouches.
    ``no_comments`` blanks comments and cartouches but keeps double-quoted
    strings intact so quoted theorem names can still be matched.
    """
    n = len(text)
    no_all = list(text)
    no_comments = list(text)
    i = 0
    comment_depth = 0
    cartouche_depth = 0
    in_string = False

    def blank(idx: int, *, all_only: bool = False) -> None:
        if text[idx] != "\n":
            no_all[idx] = " "
            if not all_only:
                no_comments[idx] = " "

    while i < n:
        if comment_depth > 0:
            if text.startswith("(*", i):
                comment_depth += 1
                blank(i)
                blank(i + 1)
                i += 2
            elif text.startswith("*)", i):
                comment_depth -= 1
                blank(i)
                blank(i + 1)
                i += 2
            else:
                blank(i)
                i += 1
            continue

        if cartouche_depth > 0:
            if text.startswith(r"\<open>", i):
                cartouche_depth += 1
                for k in range(len(r"\<open>")):
                    blank(i + k)
                i += len(r"\<open>")
            elif text.startswith(r"\<close>", i):
                cartouche_depth -= 1
                for k in range(len(r"\<close>")):
                    blank(i + k)
                i += len(r"\<close>")
            elif text[i] == "‹":
                cartouche_depth += 1
                blank(i)
                i += 1
            elif text[i] == "›":
                cartouche_depth -= 1
                blank(i)
                i += 1
            else:
                blank(i)
                i += 1
            continue

        if in_string:
            if text[i] == "\\" and i + 1 < n:
                blank(i, all_only=True)
                blank(i + 1, all_only=True)
                i += 2
            elif text[i] == '"':
                in_string = False
                blank(i, all_only=True)
                i += 1
            else:
                blank(i, all_only=True)
                i += 1
            continue

        # Top-level code
        if text.startswith("(*", i):
            comment_depth = 1
            blank(i)
            blank(i + 1)
            i += 2
        elif text.startswith(r"\<open>", i):
            cartouche_depth = 1
            for k in range(len(r"\<open>")):
                blank(i + k)
            i += len(r"\<open>")
        elif text[i] == "‹":
            cartouche_depth = 1
            blank(i)
            i += 1
        elif text[i] == '"':
            in_string = True
            blank(i, all_only=True)
            i += 1
        else:
            i += 1

    return "".join(no_all), "".join(no_comments)


def strip_isabelle_comments_and_strings(text: str) -> str:
    """Strip nested Isabelle comments, double-quoted strings and cartouches.

    Newlines are preserved so line numbers match the original file.
    """
    return _mask_isabelle(text)[0]


def _line_number(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


def scan_theory(path: Path, rel_path: str) -> tuple[list[Finding], list[Finding], list[TheoremDecl]]:
    raw = path.read_text(encoding="utf-8")
    code, code_with_strings = _mask_isabelle(raw)

    sorries = [
        Finding(rel_path, _line_number(code, m.start()), m.group(1))
        for m in _SORRY_RE.finditer(code)
    ]
    axioms = [
        Finding(rel_path, _line_number(code, m.start()), m.group(1))
        for m in _FORBIDDEN_RE.finditer(code)
    ]

    cmd_starts = [m.start() for m in _TOP_LEVEL_CMD_RE.finditer(code)]
    decls: list[TheoremDecl] = []
    for m in _THEOREM_DECL_RE.finditer(code_with_strings):
        name = m.group(1) or m.group(2)
        start = m.start()
        end = len(code)
        for cs in cmd_starts:
            if cs > start:
                end = cs
                break
        has_sorry = bool(_SORRY_RE.search(code[start:end]))
        decls.append(TheoremDecl(name, rel_path, _line_number(code, start), has_sorry))

    return sorries, axioms, decls


def validate_provenance_file(path: Path, rel_path: str) -> tuple[dict | None, list[str]]:
    errors: list[str] = []
    try:
        with open(path, "rb") as f:
            data = tomllib.load(f)
    except (OSError, tomllib.TOMLDecodeError) as e:
        return None, [f"provenance {rel_path}: failed to parse TOML: {e}"]

    for key in PROVENANCE_REQUIRED_KEYS:
        if key not in data:
            errors.append(f"provenance {rel_path}: missing required key {key!r}")
        elif key == "date":
            if not isinstance(data[key], date):
                errors.append(f"provenance {rel_path}: 'date' must be a TOML date")
        elif not isinstance(data[key], str) or not data[key].strip():
            errors.append(f"provenance {rel_path}: {key!r} must be a non-empty string")
    return data, errors


def audit(plan: dict | None = None, root: Path = ROOT) -> AuditResult:
    result = AuditResult()
    theories_dir = root / "proofs" / "theories"
    prov_dir = root / "proofs" / "provenance"

    if theories_dir.is_dir():
        for thy in sorted(theories_dir.rglob("*.thy")):
            rel = str(thy.relative_to(root))
            result.theory_files.append(rel)
            sorries, axioms, decls = scan_theory(thy, rel)
            result.sorries.extend(sorries)
            result.axioms.extend(axioms)
            theory_key = thy.stem
            result.theorems_found.setdefault(theory_key, []).extend(decls)

    prov_data_by_rel: dict[str, dict] = {}
    if prov_dir.is_dir():
        for pf in sorted(prov_dir.rglob("*.toml")):
            rel = str(pf.relative_to(root))
            result.provenance_files.append(rel)
            data, errs = validate_provenance_file(pf, rel)
            result.errors.extend(errs)
            if data is not None:
                prov_data_by_rel[rel] = data

    if plan is None:
        return result

    for thm in plan.get("theorem", []):
        tid = thm.get("id", "<unknown>")
        name = thm.get("name", "<unknown>")
        theory = thm.get("theory", "")
        status = thm.get("status", "")
        proved_by = thm.get("proved_by", "none")
        dynamic = thm.get("dynamic_policy", False)
        witness = thm.get("witness")

        if status not in THEOREM_STATUS_VALUES:
            result.errors.append(f"theorem {tid}: status must be one of {THEOREM_STATUS_VALUES}")
            continue
        if proved_by not in PROVED_BY_VALUES:
            result.errors.append(f"theorem {tid}: proved_by must be one of {PROVED_BY_VALUES}")
            continue
        if dynamic and (not isinstance(witness, str) or not witness.strip()):
            result.errors.append(f"theorem {tid}: dynamic_policy = true requires a non-empty witness")

        decls = {d.name: d for d in result.theorems_found.get(theory, [])}
        if status in ("stated", "proved"):
            if name not in decls:
                result.errors.append(
                    f"theorem {tid} ({name}): marked {status!r} but not found in "
                    f"proofs/theories/{theory}.thy"
                )
            elif status == "proved" and decls[name].has_sorry:
                result.errors.append(
                    f"theorem {tid} ({name}): marked 'proved' but contains sorry/oops "
                    f"in {decls[name].file}"
                )

        if status == "proved" and dynamic and witness:
            if witness not in decls:
                result.errors.append(
                    f"theorem {tid} ({name}): dynamic_policy witness {witness!r} "
                    f"not found in proofs/theories/{theory}.thy"
                )
            elif decls[witness].has_sorry:
                result.errors.append(
                    f"theorem {tid} ({name}): dynamic_policy witness {witness!r} "
                    f"contains sorry/oops in {decls[witness].file}"
                )

        prov_rel = thm.get("provenance")
        if proved_by in AI_PROVED_BY:
            if status != "proved":
                result.errors.append(
                    f"theorem {tid}: proved_by={proved_by!r} requires status = 'proved'"
                )
            if not prov_rel:
                result.errors.append(
                    f"theorem {tid}: proved_by={proved_by!r} requires a 'provenance' file path"
                )
            elif prov_rel not in prov_data_by_rel:
                prov_path = root / prov_rel
                if not prov_path.is_file():
                    result.errors.append(
                        f"theorem {tid}: provenance file {prov_rel!r} does not exist"
                    )
                else:
                    data, errs = validate_provenance_file(prov_path, prov_rel)
                    result.errors.extend(errs)
                    if data is not None:
                        prov_data_by_rel[prov_rel] = data
            if prov_rel in prov_data_by_rel:
                recorded_thm = prov_data_by_rel[prov_rel].get("theorem")
                if recorded_thm not in (name, tid):
                    result.errors.append(
                        f"theorem {tid}: provenance {prov_rel!r} records theorem "
                        f"{recorded_thm!r}, expected {name!r} or {tid!r}"
                    )

    return result


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--strict", action="store_true", help="also fail if any sorry/oops exists")
    ap.add_argument("--json", action="store_true", help="emit audit result as JSON")
    ap.add_argument("--plan", type=Path, default=PLAN, help="path to plan.toml")
    args = ap.parse_args(argv)

    plan = None
    if args.plan.is_file():
        with open(args.plan, "rb") as f:
            plan = tomllib.load(f)

    res = audit(plan, ROOT)
    failed = (not res.ok) or (args.strict and bool(res.sorries))

    if args.json:
        payload = asdict(res)
        payload["ok"] = not failed
        print(json.dumps(payload, indent=2))
        return 1 if failed else 0

    for a in res.axioms:
        print(f"error: forbidden token {a.token!r} at {a.file}:{a.line}", file=sys.stderr)
    for err in res.errors:
        print(f"error: {err}", file=sys.stderr)
    if args.strict:
        for s in res.sorries:
            print(f"error: {s.token} at {s.file}:{s.line}", file=sys.stderr)

    print(
        f"proofs: {len(res.theory_files)} theory file(s), "
        f"{len(res.sorries)} sorry/oops, "
        f"{len(res.axioms)} forbidden axiom/oracle token(s), "
        f"{len(res.provenance_files)} provenance file(s), "
        f"{len(res.errors)} error(s)"
    )
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
