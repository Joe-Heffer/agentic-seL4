#!/usr/bin/env python3
"""Static auditor for Isabelle/HOL theories, theorem status and AI provenance.

Checks six invariants without requiring Isabelle to be installed:

1. No trust-bypassing constructs (``axiomatization``, ``oracle``,
   ``quick_and_dirty``, ``Skip_Proof``) appear outside comments, strings or
   cartouches in ``proofs/theories/*.thy``.
2. ``sorry`` and ``oops`` placeholders are accurately counted (for metric V2).
3. Every ``[[theorem]]`` entry in ``project/plan.toml`` matches what is in the
   ``.thy`` files, dynamic-policy proved theorems have a proved non-vacuity
   witness, and AI-generated proofs have a valid provenance TOML record in
   ``proofs/provenance/`` (metric AI5).
4. Every proved theorem is in a theory that the ``Agentic_seL4`` session builds,
   is restated in ``Agentic_Checks.thy``, is denied there without each of its
   hypotheses, and matches its snapshot in ``proofs/statements/``.
5. No theorem or witness in the proof skeleton (``proofs/theories/skeleton/``)
   counts as proved. Its own text may contain no ``sorry`` while the lemmas it
   rests on still do.
6. No theory runs ML, apart from the reviewed blocks of ``Agentic_Checks.thy``
   (see ``proofs/ml_guard.py``).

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
SKELETON_PREFIX = "proofs/theories/skeleton/"

THEOREM_STATUS_VALUES = ("planned", "stated", "proved")
PROVED_BY_VALUES = ("none", "human", "ai-assisted", "ai-auto")
AI_PROVED_BY = ("ai-assisted", "ai-auto")

FORBIDDEN_TOKENS = ("axiomatization", "oracle", "quick_and_dirty", "Skip_Proof")
ML_FORBIDDEN_TOKENS = (
    "Skip_Proof",
    "quick_and_dirty",
    "add_oracle",
    "add_axiom",
    "cheat_tac",
    "oracle",
)
SORRY_TOKENS = ("sorry", "oops")

PROVENANCE_REQUIRED_KEYS = ("theorem", "model", "prompt", "tool_version", "date")

_ML_DIRECT_CMDS = frozenset({
    "ML",
    "ML_prf",
    "ML_val",
    "ML_command",
    "setup",
    "local_setup",
    "declaration",
    "tactic",
    "raw_tactic",
    "SML_export",
    "SML_import",
})

_ML_SETUP_CMDS = frozenset({
    "method_setup",
    "attribute_setup",
    "simproc_setup",
    "parse_translation",
    "print_translation",
    "typed_print_translation",
    "oracle",
})

_ML_FILE_CMDS = frozenset({
    "ML_file",
    "ML_file_debug",
    "ML_file_no_debug",
    "SML_file",
})

_FORBIDDEN_RE = re.compile(r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b")
_QUOTED_CONFIG_RE = re.compile(
    r'(?:["`]|\\<open>)\s*(?:[\w\']+\.)*(quick_and_dirty|skip_proofs)\s*(?:["`]|\\<close>)'
)
_ML_FORBIDDEN_RE = re.compile(r"\b(" + "|".join(ML_FORBIDDEN_TOKENS) + r")\b")
_SORRY_RE = re.compile(r"\b(" + "|".join(SORRY_TOKENS) + r")\b")
_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

_THEOREM_DECL_RE = re.compile(
    r"^[ \t]*(?:lemma|theorem|corollary|proposition)[ \t]+"
    r'(?:(?:"([^"\n]+)")|([A-Za-z][A-Za-z0-9_\']*))[ \t]*(?::|\[|\bfixes\b|\bassumes\b|\bshows\b|\bobtains\b|\bin\b|\bfor\b|\bwhere\b|=|\()',
    re.MULTILINE,
)

_TOP_LEVEL_CMD_WORDS = frozenset({
    "lemma", "theorem", "corollary", "proposition", "definition", "fun", "function",
    "primrec", "inductive", "inductive_set", "datatype", "record", "type_synonym",
    "locale", "context", "section", "subsection", "subsubsection", "paragraph",
    "subparagraph", "chapter", "header", "text", "txt", "text_raw", "axiomatization",
    "declare", "end", "theory", "imports", "begin", "ML", "ML_prf", "ML_val",
    "ML_command", "ML_file", "ML_file_debug", "ML_file_no_debug", "SML_file",
    "SML_export", "SML_import", "setup", "local_setup", "declaration",
    "method_setup", "attribute_setup", "simproc_setup", "parse_translation",
    "print_translation", "typed_print_translation", "oracle", "notepad",
    "interpretation", "sublocale", "global_interpretation", "instantiation",
    "instance", "lifting_setup", "setup_lifting", "bundle", "unbundle",
    "named_theorems", "lemmas", "abbreviation", "consts", "overloading", "judgment",
})

_TOP_LEVEL_CMD_RE = re.compile(
    r"^[ \t]*(?:" + "|".join(sorted(_TOP_LEVEL_CMD_WORDS)) + r")\b",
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


def _strip_sml_comments(text: str) -> str:
    """Blank nested SML ``(* ... *)`` comments while preserving newlines.

    SML string literals are left intact (not blanked) so strings such as
    ``"quick_and_dirty"`` inside ML blocks are still caught, while ``(*``
    inside a string literal cannot mask subsequent code.
    """
    n = len(text)
    out = list(text)
    i = 0
    comment_depth = 0
    in_string = False

    while i < n:
        if comment_depth > 0:
            if text.startswith("(*", i):
                comment_depth += 1
                out[i] = " "
                out[i + 1] = " "
                i += 2
            elif text.startswith("*)", i):
                comment_depth -= 1
                out[i] = " "
                out[i + 1] = " "
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
            continue

        if in_string:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue

        if text.startswith("(*", i):
            comment_depth = 1
            out[i] = " "
            out[i + 1] = " "
            i += 2
        elif text[i] == '"':
            in_string = True
            i += 1
        else:
            i += 1

    return "".join(out)


def _line_number(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


def _scan_isabelle_lex(
    text: str,
) -> tuple[str, str, list[tuple[int, str]], list[tuple[int, str]]]:
    """Lex Isabelle theory text into masked copies plus ML code and ML_file refs.

    Returns ``(no_all, no_comments, ml_spans, ml_files)`` where:
    - ``no_all`` blanks comments, double-quoted strings and cartouches.
    - ``no_comments`` blanks comments and cartouches, preserving double-quoted
      strings so quoted theorem names can still be matched.
    - ``ml_spans`` lists ``(inner_start_offset, inner_text)`` for cartouches
      and double-quoted strings belonging to ML commands/tactics/setup blocks.
    - ``ml_files`` lists ``(line_number, raw_path)`` for ``ML_file`` commands.
    """
    n = len(text)
    no_all = list(text)
    no_comments = list(text)
    ml_spans: list[tuple[int, str]] = []
    ml_files: list[tuple[int, str]] = []

    i = 0
    comment_depth = 0
    cartouche_depth = 0
    cartouche_inner_start = 0
    cartouche_is_ml = False
    cartouche_is_ml_file = False
    in_string = False
    string_inner_start = 0
    string_is_ml = False
    string_is_ml_file = False

    pending_direct_ml = False
    pending_ml_file = False
    active_ml_setup = False
    qualifier_depth = 0
    at_line_start = True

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
                if cartouche_depth == 0:
                    inner = text[cartouche_inner_start:i]
                    if cartouche_is_ml:
                        ml_spans.append((cartouche_inner_start, inner))
                    elif cartouche_is_ml_file:
                        ml_files.append((_line_number(text, cartouche_inner_start), inner.strip()))
                    cartouche_is_ml = False
                    cartouche_is_ml_file = False
                for k in range(len(r"\<close>")):
                    blank(i + k)
                i += len(r"\<close>")
            elif text[i] == "‹":
                cartouche_depth += 1
                blank(i)
                i += 1
            elif text[i] == "›":
                cartouche_depth -= 1
                if cartouche_depth == 0:
                    inner = text[cartouche_inner_start:i]
                    if cartouche_is_ml:
                        ml_spans.append((cartouche_inner_start, inner))
                    elif cartouche_is_ml_file:
                        ml_files.append((_line_number(text, cartouche_inner_start), inner.strip()))
                    cartouche_is_ml = False
                    cartouche_is_ml_file = False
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
                inner = text[string_inner_start:i]
                if string_is_ml:
                    ml_spans.append((string_inner_start, inner))
                elif string_is_ml_file:
                    ml_files.append((_line_number(text, string_inner_start), inner.strip()))
                string_is_ml = False
                string_is_ml_file = False
                in_string = False
                blank(i, all_only=True)
                i += 1
            else:
                blank(i, all_only=True)
                i += 1
            continue

        # Top-level code
        ch = text[i]
        if text.startswith("(*", i):
            comment_depth = 1
            blank(i)
            blank(i + 1)
            i += 2
            continue

        if ch in (" ", "\t", "\r"):
            i += 1
            continue

        if ch == "\n":
            at_line_start = True
            i += 1
            continue

        if qualifier_depth > 0:
            if ch == "(":
                qualifier_depth += 1
            elif ch == ")":
                qualifier_depth -= 1
            i += 1
            continue

        if text.startswith(r"\<open>", i):
            cartouche_depth = 1
            cartouche_is_ml_file = pending_ml_file
            cartouche_is_ml = (not pending_ml_file) and (pending_direct_ml or active_ml_setup)
            pending_direct_ml = False
            pending_ml_file = False
            at_line_start = False
            for k in range(len(r"\<open>")):
                blank(i + k)
            i += len(r"\<open>")
            cartouche_inner_start = i
            continue

        if ch == "‹":
            cartouche_depth = 1
            cartouche_is_ml_file = pending_ml_file
            cartouche_is_ml = (not pending_ml_file) and (pending_direct_ml or active_ml_setup)
            pending_direct_ml = False
            pending_ml_file = False
            at_line_start = False
            blank(i)
            i += 1
            cartouche_inner_start = i
            continue

        if ch == '"':
            in_string = True
            string_is_ml_file = pending_ml_file
            string_is_ml = (not pending_ml_file) and (pending_direct_ml or active_ml_setup)
            pending_direct_ml = False
            pending_ml_file = False
            at_line_start = False
            blank(i, all_only=True)
            i += 1
            string_inner_start = i
            continue

        if ch == "(" and (pending_direct_ml or pending_ml_file):
            qualifier_depth = 1
            at_line_start = False
            i += 1
            continue

        if pending_ml_file:
            j = i
            while j < n and text[j] not in " \t\r\n()\"‹›" and not text.startswith("(*", j):
                j += 1
            raw_path = text[i:j].strip()
            if raw_path:
                ml_files.append((_line_number(text, i), raw_path))
            pending_ml_file = False
            at_line_start = False
            i = j if j > i else i + 1
            continue

        m = _IDENT_RE.match(text, i)
        if m:
            word = m.group(0)
            if at_line_start and word in _TOP_LEVEL_CMD_WORDS:
                active_ml_setup = word in _ML_SETUP_CMDS
            if word in _ML_FILE_CMDS:
                pending_ml_file = True
                pending_direct_ml = False
            elif word in _ML_DIRECT_CMDS:
                pending_direct_ml = True
                pending_ml_file = False
            else:
                pending_direct_ml = False
            at_line_start = False
            i = m.end()
            continue

        pending_direct_ml = False
        at_line_start = False
        i += 1

    return "".join(no_all), "".join(no_comments), ml_spans, ml_files


def _mask_isabelle(text: str) -> tuple[str, str]:
    """Return two equal-length copies of ``text`` preserving all newlines.

    ``no_all`` blanks comments, double-quoted strings and cartouches.
    ``no_comments`` blanks comments and cartouches but keeps double-quoted
    strings intact so quoted theorem names can still be matched.
    """
    no_all, no_comments, _, _ = _scan_isabelle_lex(text)
    return no_all, no_comments


def strip_isabelle_comments_and_strings(text: str) -> str:
    """Strip nested Isabelle comments, double-quoted strings and cartouches.

    Newlines are preserved so line numbers match the original file.
    """
    return _mask_isabelle(text)[0]


def scan_theory_full(
    path: Path,
    rel_path: str,
    *,
    theories_root: Path | None = None,
    root: Path | None = None,
) -> tuple[list[Finding], list[Finding], list[TheoremDecl], list[str]]:
    """Scan a theory file, its embedded ML blocks, and any referenced ML_file targets."""
    raw = path.read_text(encoding="utf-8")
    code, code_with_strings, ml_spans, ml_files = _scan_isabelle_lex(raw)

    sorries = [
        Finding(rel_path, _line_number(code, m.start()), m.group(1))
        for m in _SORRY_RE.finditer(code)
    ]
    axioms = [
        Finding(rel_path, _line_number(code, m.start()), m.group(1))
        for m in _FORBIDDEN_RE.finditer(code)
    ]
    base_dir = (theories_root or path.parent).resolve()
    # Imported here because the prover package, which it uses, imports this module.
    if str(ROOT / "proofs") not in sys.path:
        sys.path.insert(0, str(ROOT / "proofs"))
    import ml_guard
    from prover.extraction import mask_source

    clean_text, _ = mask_source(raw)
    for bracket in re.finditer(r"\[\[[^\]]*\]\]", code):
        span_clean = clean_text[bracket.start() : bracket.end()]
        for m in _QUOTED_CONFIG_RE.finditer(span_clean):
            axioms.append(Finding(rel_path, _line_number(raw, bracket.start() + m.start(1)), m.group(1)))

    theory_name = path.stem if path.parent.resolve() == base_dir else ""
    ml_errors = [f"{rel_path}:{line}: {message}" for line, message in ml_guard.ml_errors(theory_name, raw)]

    for inner_start, inner_text in ml_spans:
        cleaned = _strip_sml_comments(inner_text)
        for m in _ML_FORBIDDEN_RE.finditer(cleaned):
            axioms.append(Finding(rel_path, _line_number(raw, inner_start + m.start()), m.group(1)))

    root_resolved = root.resolve() if root is not None else None
    seen_ml_files: set[Path] = set()
    for line_no, target in ml_files:
        resolved = (path.parent / target).resolve()
        try:
            resolved.relative_to(base_dir)
        except ValueError:
            ml_errors.append(
                f"{rel_path}:{line_no}: ML_file path {target!r} escapes theories directory"
            )
            continue
        if not resolved.is_file():
            ml_errors.append(f"{rel_path}:{line_no}: ML_file target {target!r} not found")
            continue
        if resolved in seen_ml_files:
            continue
        seen_ml_files.add(resolved)
        if root_resolved is not None:
            try:
                ml_rel = str(resolved.relative_to(root_resolved))
            except ValueError:
                ml_rel = str(resolved.relative_to(base_dir))
        else:
            ml_rel = str(resolved.relative_to(base_dir))
        ml_text = _strip_sml_comments(resolved.read_text(encoding="utf-8"))
        for m in _ML_FORBIDDEN_RE.finditer(ml_text):
            axioms.append(Finding(ml_rel, _line_number(ml_text, m.start()), m.group(1)))

    axioms.sort(key=lambda f: (f.file, f.line, f.token))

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

    return sorries, axioms, decls, ml_errors


def scan_theory(path: Path, rel_path: str) -> tuple[list[Finding], list[Finding], list[TheoremDecl]]:
    sorries, axioms, decls, _ = scan_theory_full(path, rel_path)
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


CHECK_THEORY = "Agentic_Checks"


def audit_meaning(plan: dict, root: Path) -> list[str]:
    """Check that the proved theorems are built, and that they say what they should.

    Isabelle cannot do this part: a weakened statement still has a valid proof.
    """
    proved = [t for t in plan.get("theorem", []) if t.get("status") == "proved"]
    if not proved:
        return []
    # Imported here because the prover package imports this module.
    if str(ROOT / "proofs") not in sys.path:
        sys.path.insert(0, str(ROOT / "proofs"))
    from prover.extraction import _LEMMA_KINDS, _lemma_names, scan_commands
    from statements import StatementError, Theories, denied, parse_statement, stale, without

    theories_dir = root / "proofs" / "theories"
    theories = Theories(theories_dir)
    errors = list(theories.errors)
    check_path = theories_dir / f"{CHECK_THEORY}.thy"
    check_proofs: dict[str, str] = {}
    if check_path.is_file():
        raw = check_path.read_text(encoding="utf-8")
        check_ml = "\n".join(_strip_sml_comments(ml) for _, ml in _scan_isabelle_lex(raw)[2])
        for cmd in scan_commands(raw):
            if cmd.kind in _LEMMA_KINDS:
                full_end = cmd.segment.end
                names = _lemma_names(cmd.segment)
                proof = cmd.segment.clean[cmd.segment.end : full_end].strip()
                for lemma_name in names:
                    check_proofs[lemma_name] = proof
    else:
        check_ml = ""
    if CHECK_THEORY not in theories.built:
        errors.append(f"proofs/theories/{CHECK_THEORY}.thy is not built by proofs/theories/ROOT")

    oracle_checked_names: set[str] = set()
    if re.search(r"\bThm_Deps\.all_oracles\s+checked\b", check_ml):
        for m in re.finditer(r"\bval\s+checked\s*=\s*@\{thms\b([^}]*)\}", check_ml):
            oracle_checked_names.update(m.group(1).split())
    for m in re.finditer(r"\bThm_Deps\.all_oracles\s+@\{thms\b([^}]*)\}", check_ml):
        oracle_checked_names.update(m.group(1).split())

    def oracle_checked(name: str) -> bool:
        return name in oracle_checked_names

    for thm in proved:
        tid, name, theory = thm.get("id", "<unknown>"), thm.get("name", "<unknown>"), thm.get("theory", "")
        label = f"theorem {tid} ({name})"
        if theory not in theories.built:
            errors.append(f"{label}: proofs/theories/{theory}.thy is not built by proofs/theories/ROOT")
            continue
        decl = theories.lemma(theory, name)
        if decl is None:
            continue  # reported by audit()
        if decl.locale:
            errors.append(f"{label}: state it outside locale {decl.locale}, whose assumptions it hides")

        for original in (name, *([thm["witness"]] if thm.get("witness") else [])):
            check = f"check_{original}"
            if theories.lemma(CHECK_THEORY, check) is None:
                errors.append(f"{label}: {CHECK_THEORY}.thy has no lemma {check}")
            elif not re.fullmatch(
                rf"by\s*\(\s*fact\s+{re.escape(original)}(?:\[[^\]]*\])?\s*\)\+?",
                check_proofs.get(check, ""),
            ):
                errors.append(f"{label}: {check} must be proved by (fact {original}...)")
            elif not oracle_checked(check):
                errors.append(f"{label}: {check} is missing from the oracle check in {CHECK_THEORY}.thy")

        try:
            assumed, conclusions = parse_statement(decl.text)
        except StatementError as e:
            errors.append(f"{label}: {e}")
            continue
        needed = {" ".join(h.split()): lemma for h, lemma in thm.get("hypotheses", {}).items()}
        for hypothesis in needed:
            if hypothesis not in assumed:
                errors.append(f"{label}: registered hypothesis {hypothesis!r} is not in the statement")
        for i, hypothesis in enumerate(assumed):
            lemma = needed.get(hypothesis)
            if lemma is None:
                errors.append(f"{label}: no counterexample registered for hypothesis {hypothesis!r}")
                continue
            found = theories.lemma(CHECK_THEORY, lemma)
            expected = without(assumed, conclusions, i)
            if found is None:
                errors.append(f"{label}: counterexample {lemma!r} not found in {CHECK_THEORY}.thy")
            elif denied(found) != expected:
                errors.append(
                    f"{label}: counterexample {lemma!r} must say "
                    f'"\\<not> (\\<forall>variables. {expected})", which is the theorem without {hypothesis!r}'
                )
            elif not oracle_checked(lemma):
                errors.append(f"{label}: {lemma} is missing from the oracle check in {CHECK_THEORY}.thy")

        def facts(*names: str) -> str:
            return f"@{{thms {' '.join(names)}}}" if names else "[]"

        # Isabelle compares the parsed statements, which decides what the text above only suggests.
        witness = [thm["witness"]] if thm.get("witness") else []
        call = (
            f'check_statement "{tid}" {facts(name)} {facts(*witness)} '
            f"{facts(*(needed.get(h, '<counterexample>') for h in assumed))}"
        )
        if call not in " ".join(check_ml.split()):
            errors.append(f"{label}: {CHECK_THEORY}.thy must run {call}")

    for name in stale(plan, theories, root):
        errors.append(
            f"proofs/statements/{name} is out of date: a theorem or a definition it uses has changed. "
            "Run 'make statements' and have a person review the difference"
        )
    return errors


def audit(plan: dict | None = None, root: Path = ROOT) -> AuditResult:
    result = AuditResult()
    theories_dir = root / "proofs" / "theories"
    prov_dir = root / "proofs" / "provenance"

    if theories_dir.is_dir():
        for thy in sorted(theories_dir.rglob("*.thy")):
            rel = str(thy.relative_to(root))
            result.theory_files.append(rel)
            sorries, axioms, decls, ml_errors = scan_theory_full(
                thy, rel, theories_root=theories_dir, root=root
            )
            result.sorries.extend(sorries)
            result.axioms.extend(axioms)
            result.errors.extend(ml_errors)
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
            elif status == "proved" and decls[name].file.startswith(SKELETON_PREFIX):
                result.errors.append(
                    f"theorem {tid} ({name}): marked 'proved' but {decls[name].file} is in the "
                    "proof skeleton, where lemmas may still be sorry"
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
            elif decls[witness].file.startswith(SKELETON_PREFIX):
                result.errors.append(
                    f"theorem {tid} ({name}): dynamic_policy witness {witness!r} "
                    "is in the proof skeleton"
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

    result.errors.extend(audit_meaning(plan, root))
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
