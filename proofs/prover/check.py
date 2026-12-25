"""Check one proof snippet and report errors, remaining goals and tool results.

This backs ``python3 -m proofs.prover check``. It needs only an ``IsabelleBackend``,
so the mock backend covers it offline.
"""

from __future__ import annotations

import re
import sys
import time
from collections.abc import Callable, Iterable, Mapping
from dataclasses import asdict, dataclass, field
from pathlib import Path

from .isabelle_backend import CheckResult, IsabelleBackend
from .isabelle_tools import (
    IsabelleMessage,
    OpenProof,
    ToolFindings,
    char_to_symbol_offset,
    extract_goals,
    insert_tools,
    open_proof_at,
    tool_findings,
)
from .orchestrator import _audit_theory_source

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

import audit as proof_audit  # noqa: E402

THEORIES_DIR = ROOT / "proofs" / "theories"
SKELETON_DIR = THEORIES_DIR / "skeleton"
PROJECT_SESSION = "Agentic_seL4"
SNIPPET_THEORY = "Snippet"
MAX_TOOL_SITES = 3

EXIT_CODES = {
    "ok": 0,
    "failed": 1,
    "counterexample": 1,
    "audit_failed": 1,
    "error": 2,
    "timeout": 3,
}

_HEADER_RE = re.compile(r"\btheory\s+(\"[^\"\n]+\"|[A-Za-z][\w']*)(?=\s)")
_IMPORTS_RE = re.compile(r"\bimports\b(.*?)\b(?:keywords|abbrevs|begin)\b", re.DOTALL)
_IMPORT_NAME_RE = re.compile(r"\"([^\"\n]+)\"|([A-Za-z][\w'.]*)")
_RESULT_RE = re.compile(r"(?:theorem|have|show|hence|thus)\b")
_PLACEHOLDER_RE = re.compile(r"\b(sorry|oops)\b")
_LEMMA_START_RE = re.compile(
    r"^[ \t]*(?:lemma|theorem|corollary|proposition|schematic_goal)\b", re.MULTILINE
)


class SnippetError(ValueError):
    """The snippet cannot be turned into a theory."""


@dataclass
class Snippet:
    """A theory to check and the local theories it imports."""

    theory: str
    source: str
    dependencies: dict[str, str] = field(default_factory=dict)
    missing_end: bool = False


@dataclass
class ReportedError:
    line: int | None
    message: str
    goals: list[str]
    theory: str | None = None  # set when the error is in an imported theory


@dataclass
class ToolResult:
    line: int | None
    text: str


@dataclass
class CheckReport:
    status: str
    theory: str
    errors: list[ReportedError] = field(default_factory=list)
    counterexamples: list[ToolResult] = field(default_factory=list)
    suggestions: list[ToolResult] = field(default_factory=list)
    audit_errors: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    start_s: float = 0.0  # finding or starting the server and session
    check_s: float = 0.0
    tools_s: float = 0.0
    total_s: float = 0.0
    server_started: bool = False
    session_started: bool = False

    @property
    def ok(self) -> bool:
        return self.status == "ok"

    @property
    def exit_code(self) -> int:
        return EXIT_CODES[self.status]

    def to_dict(self) -> dict:
        return {"ok": self.ok, **asdict(self)}


def _masked(source: str) -> str:
    return proof_audit.strip_isabelle_comments_and_strings(source)


def _code_with_strings(source: str) -> str:
    return proof_audit._mask_isabelle(source)[1]


def _imports(source: str) -> list[tuple[int, int, str]]:
    """The start, end and name of each import in a theory header."""
    code = _code_with_strings(source)
    m = _IMPORTS_RE.search(code)
    if m is None:
        return []
    found = _IMPORT_NAME_RE.finditer(code, m.start(1), m.end(1))
    return [(n.start(), n.end(), n.group(1) or n.group(2)) for n in found]


def import_names(source: str) -> list[str]:
    return [name for _, _, name in _imports(source)]


def _replace(source: str, edits: Iterable[tuple[int, int, str]]) -> str:
    for start, end, text in sorted(edits, reverse=True):
        source = source[:start] + text + source[end:]
    return source


def qualify_imports(source: str, session_of: Mapping[str, str]) -> str:
    """Name the session of each import listed in ``session_of``, keeping line numbers."""
    return _replace(
        source,
        [(s, e, f"{session_of[name]}.{name}") for s, e, name in _imports(source) if name in session_of],
    )


def load_snippet(
    text: str,
    *,
    source_dir: Path | None = None,
    imports: Iterable[str] = ("Agentic_Invariants",),
    qualified_project_imports: bool = False,
) -> Snippet:
    """Build a theory from a file or fragment and collect the local theories it needs.

    A fragment without a ``theory`` header gets one on its first line, which keeps
    line numbers unchanged. Imports are looked up beside the snippet, then in
    ``proofs/theories`` and its ``skeleton``, so the snippet is checked against the current sources and
    not a prebuilt session. ``qualified_project_imports`` leaves ``Agentic_seL4.X``
    for Isabelle to resolve.
    """
    text = text.replace("\r\n", "\n")
    header = _HEADER_RE.match(_code_with_strings(text).lstrip())
    if header is None:
        names = " ".join(imports)
        text = f"theory {SNIPPET_THEORY} imports {names} begin {text.rstrip()}\nend\n"
        theory = SNIPPET_THEORY
    else:
        theory = header.group(1).strip('"')
        if not re.fullmatch(r"[A-Za-z][\w']*", theory):
            raise SnippetError(f"unsupported theory name {theory!r}")

    # Without `end` the server waits for more input until its watchdog fires, so add
    # one and report it as an error.
    missing_end = re.search(r"\bend\s*$", _masked(text)) is None
    if missing_end:
        text = f"{text.rstrip()}\nend\n"

    search = [d for d in (source_dir, THEORIES_DIR, SKELETON_DIR) if d is not None]
    snippet = Snippet(theory, "", missing_end=missing_end)

    def resolve(source: str) -> str:
        """Collect the imports of ``source`` and drop qualifiers that no longer apply."""
        edits = []
        for start, end, name in _imports(source):
            qualifier, _, base = name.rpartition(".")
            if "/" in name or (qualifier and qualifier != PROJECT_SESSION):
                continue
            if qualifier and qualified_project_imports:
                continue
            dirs = [THEORIES_DIR] if qualifier else search
            path = next((d / f"{base}.thy" for d in dirs if (d / f"{base}.thy").is_file()), None)
            if path is None:
                continue
            if qualifier:
                edits.append((start, end, base))
            if base != theory and base not in snippet.dependencies:
                snippet.dependencies[base] = ""  # breaks import cycles
                snippet.dependencies[base] = resolve(path.read_text(encoding="utf-8"))
        return _replace(source, edits)

    snippet.source = resolve(text)
    return snippet


def _line_at(source: str, index: int) -> int:
    return source.count("\n", 0, index) + 1


def _lemma_offsets(snippet: Snippet) -> list[int]:
    """Where each lemma starts. A proof state from before that belongs to another one."""
    masked = _masked(snippet.source)
    starts = _LEMMA_START_RE.finditer(masked)
    return [char_to_symbol_offset(snippet.source, m.start()) for m in starts]


def _proof_boundaries(snippet: Snippet) -> list[int]:
    """Symbol offsets where a previous proof ends (at ``oops`` or a new lemma)."""
    masked = _masked(snippet.source)
    abandoned = [
        char_to_symbol_offset(snippet.source, m.start())
        for m in _PLACEHOLDER_RE.finditer(masked)
        if m.group(1) == "oops"
    ]
    return abandoned + _lemma_offsets(snippet)


def _failures(
    snippet: Snippet, messages: list[IsabelleMessage]
) -> tuple[list[ReportedError], list[OpenProof]]:
    """Attach the remaining goals to each error, and find where the tools can run."""
    own = [m for m in messages if m.theory in (snippet.theory, None)]
    masked = _masked(snippet.source)
    placeholders = [
        (char_to_symbol_offset(snippet.source, m.start()), m.start(), m.group(1))
        for m in _PLACEHOLDER_RE.finditer(masked)
    ]
    abandoned = _proof_boundaries(snippet)
    end_offset = char_to_symbol_offset(snippet.source, len(snippet.source))
    end_line = _line_at(snippet.source, len(snippet.source.rstrip()))

    errors: list[ReportedError] = []
    proofs: list[OpenProof] = []
    for msg in messages:
        if msg.kind != "error":
            continue
        if msg.theory not in (snippet.theory, None):
            errors.append(ReportedError(msg.line, msg.text, extract_goals(msg.text), msg.theory))
            continue
        offset = msg.offset if msg.offset is not None else end_offset
        line = msg.line if msg.line is not None else end_line
        proof = open_proof_at(own, offset, line, error_text=msg.text, boundaries=abandoned)
        errors.append(ReportedError(msg.line, msg.text, proof.goals))
        if msg.offset is not None:
            proofs.append(proof)

    # Isabelle accepts `sorry` in an interactive session, so it reports no error.
    for offset, index, token in placeholders:
        line = _line_at(snippet.source, index)
        proof = open_proof_at(own, offset, line, boundaries=abandoned)
        errors.append(ReportedError(line, f"proof left open by `{token}`", proof.goals))
        proofs.append(proof)

    errors.sort(key=lambda e: (e.theory is None, e.line or sys.maxsize))
    sites: dict[int, OpenProof] = {}
    for proof in sorted(proofs, key=lambda p: p.offset):
        if proof.goals:
            # Later errors in a proof that has already failed share its last state.
            sites.setdefault(proof.state_offset or proof.offset, proof)
    return errors, list(sites.values())


def _goals_before(snippet: Snippet, messages: list[IsabelleMessage], line: int) -> list[str]:
    """The goals that a command on ``line`` had to prove, if it never finished."""
    own = [m for m in messages if m.theory in (snippet.theory, None) and m.offset is not None]
    # A final `by` reports its result before its proof is done, so its own messages
    # are left out. Otherwise the goals are the last ones printed up to that line.
    results = [
        m.offset
        for m in own
        if m.kind == "writeln" and m.line == line and _RESULT_RE.match(m.text)
    ]
    following = snippet.source.split("\n", line)[line:]
    end = len(snippet.source) - len(following[0]) if following else len(snippet.source)
    offset = min(results) if results else char_to_symbol_offset(snippet.source, end)
    return open_proof_at(own, offset, line, boundaries=_proof_boundaries(snippet)).goals


def _unproved_lemmas(snippet: Snippet, errors: list[ReportedError]) -> set[str]:
    """Names of lemmas with an error in their statement or proof.

    Isabelle records a lemma before its proof is checked, so Sledgehammer can use one
    whose proof fails.
    """
    source = _code_with_strings(snippet.source)
    begin = re.search(r"\bbegin\b", _masked(source))
    if begin:  # a fragment's first lemma is on the same line as its added header
        source = re.sub(r"[^\n]", " ", source[: begin.end()]) + source[begin.end():]
    masked = _masked(source)
    starts = [
        (_line_at(masked, m.start()), m.start())
        for m in proof_audit._TOP_LEVEL_CMD_RE.finditer(masked)
    ]
    unproved = set()
    for m in proof_audit._THEOREM_DECL_RE.finditer(source):
        first = _line_at(masked, m.start())
        last = next((line for line, pos in starts if pos > m.start()), sys.maxsize)
        # An error at the next command counts only if it says that this proof is open.
        if any(
            first <= e.line < max(last, first + 1)
            or (e.line == last and e.message.startswith("Bad context for command"))
            for e in errors
            if e.theory is None and e.line is not None
        ):
            unproved.add(m.group(1) or m.group(2))
    return unproved


def _run_tools(
    backend: IsabelleBackend,
    snippet: Snippet,
    sites: list[OpenProof],
    *,
    nitpick: bool,
    sledgehammer: bool,
    timeout_s: float,
    tool_timeout_s: int,
) -> tuple[CheckResult, ToolFindings]:
    source = insert_tools(
        snippet.source,
        [site.offset for site in sites],
        nitpick=nitpick,
        sledgehammer=sledgehammer,
        tool_timeout_s=tool_timeout_s,
    )
    # Each tool overruns its own timeout slightly while it stops the provers.
    budget = timeout_s + len(sites) * (nitpick + sledgehammer) * (tool_timeout_s + 5)
    result = backend.check_snippet(
        snippet.theory, source, timeout_s=budget, extra_theories=snippet.dependencies
    )
    return result, tool_findings(m for m in result.messages if m.theory in (snippet.theory, None))


def check_proof(
    backend: IsabelleBackend,
    snippet: Snippet,
    *,
    timeout_s: float = 60.0,
    nitpick: bool = False,
    sledgehammer: bool = False,
    tool_timeout_s: int = 30,
    stall_s: float | None = None,
    find_stuck: Callable[[], list[tuple[int, str]]] | None = None,
) -> CheckReport:
    """Check a snippet, then run the requested tools on each proof that is open.

    The tools run in a second check, so a snippet that passes costs one check and the
    time limit on the proof itself does not depend on them.

    ``stall_s`` stops the check when nothing has finished for that long. If the check
    does not finish, ``find_stuck`` returns the line and name of each command to blame.
    """
    t0 = time.monotonic()
    report = CheckReport(status="ok", theory=snippet.theory)
    report.audit_errors = _audit_theory_source(snippet.theory, snippet.source)
    for name, source in snippet.dependencies.items():
        report.audit_errors += [f"{name}.thy: {e}" for e in _audit_theory_source(name, source)]

    result = backend.check_snippet(
        snippet.theory,
        snippet.source,
        timeout_s=timeout_s,
        extra_theories=snippet.dependencies,
        **({} if stall_s is None else {"stall_s": stall_s}),
    )
    report.check_s = result.elapsed_s
    if result.backend_error:
        report.status = "error"
        report.errors = [ReportedError(None, e, []) for e in result.errors]
        report.total_s = time.monotonic() - t0
        return report

    report.errors, sites = _failures(snippet, result.messages)
    if snippet.missing_end:
        report.errors.append(ReportedError(None, "the theory has no final `end`", []))
    if result.timed_out and find_stuck is not None:
        stuck = find_stuck()
        for line, command in stuck:
            goals = _goals_before(snippet, result.messages, line)
            report.errors.append(ReportedError(line, f"`{command}` did not finish", goals))
        report.errors.sort(key=lambda e: (e.theory is None, e.line or sys.maxsize))
        if stuck:
            report.notes.append("later errors may be missing, because the check was stopped")
        else:
            report.notes.append("no single command ran for too long when the theory was built again")
    if not result.ok and not result.timed_out and not report.errors:
        report.errors = [ReportedError(None, e, []) for e in result.errors]
    found = tool_findings(m for m in result.messages if m.theory in (snippet.theory, None))
    if (nitpick or sledgehammer) and result.timed_out:
        report.notes.append("the tools did not run because the check timed out")
    elif (nitpick or sledgehammer) and sites:
        if len(sites) > MAX_TOOL_SITES:
            report.notes.append(
                f"tools ran on the first {MAX_TOOL_SITES} of {len(sites)} open proofs"
            )
        tools, tool_found = _run_tools(
            backend,
            snippet,
            sites[:MAX_TOOL_SITES],
            nitpick=nitpick,
            sledgehammer=sledgehammer,
            timeout_s=timeout_s,
            tool_timeout_s=tool_timeout_s,
        )
        report.tools_s = tools.elapsed_s
        found.counterexamples += [c for c in tool_found.counterexamples if c not in found.counterexamples]
        found.suggestions += [s for s in tool_found.suggestions if s not in found.suggestions]
        if tools.backend_error:
            report.notes.append(f"the tools did not run: {'; '.join(tools.errors)}")
        elif tools.timed_out:
            report.notes.append("the time limit passed while the tools were running")
    elif (nitpick or sledgehammer) and not result.ok:
        report.notes.append("the tools did not run: no open goal was found")

    unproved = _unproved_lemmas(snippet, report.errors)
    for line, suggestion in found.suggestions:
        used = sorted(unproved & set(re.findall(r"[A-Za-z][\w']*", suggestion)))
        if used:
            note = f"suggestions that use the unproved lemma {', '.join(used)} were left out"
            if note not in report.notes:
                report.notes.append(note)
        else:
            report.suggestions.append(ToolResult(line, suggestion))
    report.counterexamples = [ToolResult(line, text) for line, text in found.counterexamples]

    if result.timed_out:
        report.status = "timeout"
    elif report.counterexamples:
        report.status = "counterexample"
    elif not result.ok or snippet.missing_end:
        report.status = "failed"
    elif report.audit_errors:
        report.status = "audit_failed"
    report.total_s = time.monotonic() - t0
    return report


def _indented(text: str, prefix: str) -> str:
    return "\n".join(prefix + line for line in text.splitlines())


def format_report(report: CheckReport, label: str) -> str:
    """Render a report as text, with ``label:line:`` in front of each error."""
    session = "new session" if report.session_started else "reused session"
    lines = [f"{label}: {report.status} ({report.total_s:.1f}s, {session})"]
    for err in report.errors:
        file = label if err.theory is None else f"{err.theory}.thy"
        where = file if err.line is None else f"{file}:{err.line}"
        # The goals are listed separately below.
        message = re.sub(r":?\s*\ngoal(?: \(\d+ subgoals?\))?:.*", "", err.message, flags=re.DOTALL)
        lines.append(f"{where}: error: {message}")
        if err.goals:
            lines.append("  remaining goals:")
            lines += [f"    {i}. {goal}" for i, goal in enumerate(err.goals, start=1)]
    if report.status == "timeout":
        lines.append(f"{label}: error: time limit reached before the check finished")
    for item in report.counterexamples:
        lines.append(f"{label}:{item.line}: counterexample:")
        lines.append(_indented(item.text, "    "))
    for item in report.suggestions:
        lines.append(f"{label}:{item.line}: suggested proof: {item.text}")
    lines += [f"{label}: {e}" for e in report.audit_errors]
    lines += [f"note: {n}" for n in report.notes]
    return "\n".join(lines)
