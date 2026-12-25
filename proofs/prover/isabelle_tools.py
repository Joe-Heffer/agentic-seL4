"""Shared parsing of Isabelle messages and driving of Nitpick and Sledgehammer.

Positions reported by Isabelle count *symbols* from 1, where ``\\<Longrightarrow>``
is one symbol, so this module converts between symbol and character offsets.
"""

from __future__ import annotations

import re
import sys
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path

_PROOFS_DIR = Path(__file__).resolve().parent.parent
if str(_PROOFS_DIR) not in sys.path:
    sys.path.insert(0, str(_PROOFS_DIR))
import audit as proof_audit  # noqa: E402

MAX_TOOL_SITES = 3
_PLACEHOLDER_RE = re.compile(r"\b(sorry|oops)\b")
_LEMMA_START_RE = re.compile(
    r"^[ \t]*(?:lemma|theorem|corollary|proposition|schematic_goal)\b", re.MULTILINE
)
_SYMBOL_RE = re.compile(r"\\<\^?[A-Za-z][A-Za-z0-9_']*>|\r\n|.", re.DOTALL)
_GOAL_HEADER_RE = re.compile(r"^goal(?: \(\d+ subgoals?\))?:\s*$", re.MULTILINE)
_GOAL_ITEM_RE = re.compile(r"^ ?\d+\. ")
_COUNTEREXAMPLE_RE = re.compile(
    r"\b(?:Nitpick|Quickcheck) found a (?:quasi genuine )?counterexample", re.IGNORECASE
)
_TRY_THIS_RE = re.compile(r"Try this: (.*)", re.DOTALL)
_TIMING_RE = re.compile(r"\s*\((?:> ?)?[\d.]+ m?s(?:, timed out)?\)\s*$")
_THEOREM_MESSAGE_RE = re.compile(r"theorem\b")
# YXML markup in messages that are not attached to a theory node.
_MARKUP_RE = re.compile(r"\x05[^\x05]*\x05")
_MARKUP_POSITION_RE = re.compile(r"\x06position((?:\x06\w+=[^\x05\x06]*)*)\x05")
_BAD_CONTEXT = "Bad context for command"


@dataclass
class IsabelleMessage:
    """One message from ``use_theories``; ``offset`` is a 1-based symbol offset."""

    kind: str
    text: str
    theory: str | None = None
    line: int | None = None
    offset: int | None = None


@dataclass
class OpenProof:
    """A point in the snippet where a proof failed or was left open."""

    offset: int
    line: int
    goals: list[str]
    state_offset: int | None = None


@dataclass
class ToolFindings:
    """Results of the Nitpick and Sledgehammer commands in one check."""

    counterexamples: list[tuple[int | None, str]] = field(default_factory=list)
    suggestions: list[tuple[int | None, str]] = field(default_factory=list)


def symbol_to_char_offset(source: str, offset: int) -> int:
    """Convert a 1-based Isabelle symbol offset to a 0-based character offset."""
    for count, m in enumerate(_SYMBOL_RE.finditer(source), start=1):
        if count == offset:
            return m.start()
    return len(source)


def char_to_symbol_offset(source: str, index: int) -> int:
    """Convert a 0-based character offset to a 1-based Isabelle symbol offset."""
    return 1 + sum(1 for _ in _SYMBOL_RE.finditer(source, 0, index))


def parse_failure(body: dict) -> IsabelleMessage:
    """Read the error in a ``FAILED`` reply, such as one for a bad theory header."""
    text = str(body.get("message", body.get("raw", body)))
    position: dict[str, str] = {}
    m = _MARKUP_POSITION_RE.search(text)
    if m:
        position = dict(item.split("=", 1) for item in m.group(1).split("\x06") if item)
    return IsabelleMessage(
        kind="error",
        text=_MARKUP_RE.sub("", text).strip(),
        theory=_theory_name(position.get("file", "")),
        line=int(position["line"]) if "line" in position else None,
        offset=int(position["offset"]) if "offset" in position else None,
    )


def _theory_name(file: str) -> str | None:
    return file.replace("\\", "/").rsplit("/", 1)[-1].removesuffix(".thy") or None


def parse_messages(body: dict) -> list[IsabelleMessage]:
    """Collect the messages in a ``use_theories`` result, without repeats.

    The server lists every error twice: under its theory node and under ``errors``.
    """
    raw = [m for node in body.get("nodes", []) for m in node.get("messages", [])]
    seen = set()
    messages = []
    for item in raw + list(body.get("errors", [])):
        if not isinstance(item, dict):
            item = {"kind": "error", "message": str(item)}
        pos = item.get("pos") or {}
        msg = IsabelleMessage(
            kind=str(item.get("kind", "error")),
            text=str(item.get("message", item)).replace(r"\<^here>", "").strip(),
            theory=_theory_name(str(pos.get("file", ""))),
            line=pos.get("line"),
            offset=pos.get("offset"),
        )
        key = (msg.kind, msg.text, msg.theory, msg.offset)
        if key not in seen:
            seen.add(key)
            messages.append(msg)
    return messages


def extract_goals(text: str) -> list[str]:
    """Return the numbered subgoals printed in a proof state or error message."""
    header = _GOAL_HEADER_RE.search(text)
    if header is None:
        return []
    goals: list[str] = []
    for line in text[header.end():].lstrip("\n").split("\n"):
        if _GOAL_ITEM_RE.match(line):
            goals.append(_GOAL_ITEM_RE.sub("", line).strip())
        elif goals and line.startswith("  "):
            goals[-1] += " " + line.strip()
        else:
            break
    return goals


def is_counterexample(text: str) -> bool:
    """True for a counterexample, but not for ``found no counterexample`` or a
    counterexample that Nitpick calls potentially spurious."""
    return _COUNTEREXAMPLE_RE.search(text) is not None


def parse_suggestion(text: str) -> str | None:
    """Return the proof in a Sledgehammer ``Try this:`` message, without its timing."""
    m = _TRY_THIS_RE.search(text)
    return _TIMING_RE.sub("", m.group(1)).strip() if m else None


def tool_findings(messages: Iterable[IsabelleMessage]) -> ToolFindings:
    found = ToolFindings()
    for msg in messages:
        if is_counterexample(msg.text):
            found.counterexamples.append((msg.line, msg.text))
            continue
        suggestion = parse_suggestion(msg.text)
        if suggestion and (msg.line, suggestion) not in found.suggestions:
            found.suggestions.append((msg.line, suggestion))
    return found


def open_proof_at(
    messages: Iterable[IsabelleMessage],
    offset: int,
    line: int,
    *,
    error_text: str = "",
    boundaries: Iterable[int] = (),
) -> OpenProof:
    """Work out which goals remain at ``offset``.

    ``messages`` are those of one theory, checked with ``show_states=true``. Goals
    printed in the error itself take precedence. Otherwise the goals are those of
    the last proof state, unless that proof ended before ``offset``: at a finished
    theorem, a command in the wrong context, or a position in ``boundaries``.
    """
    messages = [m for m in messages if m.offset is not None and m.offset < offset]
    states = [m for m in messages if m.kind == "state"]
    state = max(states, key=lambda m: m.offset, default=None)
    if state is not None:
        ends = [
            m.offset
            for m in messages
            if (m.kind == "writeln" and _THEOREM_MESSAGE_RE.match(m.text))
            or (m.kind == "error" and m.text.startswith(_BAD_CONTEXT))
        ]
        # A command that fails in the wrong context can still open a new proof, so
        # its own state (same offset) counts.
        if any(state.offset < end < offset for end in [*ends, *boundaries]):
            state = None
    goals = extract_goals(error_text) or (extract_goals(state.text) if state else [])
    return OpenProof(offset, line, goals, state.offset if state else None)


def insert_tools(
    source: str,
    offsets: Iterable[int],
    *,
    nitpick: bool,
    sledgehammer: bool,
    tool_timeout_s: int,
) -> str:
    """Insert tool commands before the commands at the given symbol offsets.

    The commands go on the existing line, so reported line numbers still match.
    """
    commands = ""
    if nitpick:
        commands += f"nitpick [timeout = {tool_timeout_s}] "
    if sledgehammer:
        commands += f"sledgehammer [timeout = {tool_timeout_s}] "
    for index in sorted({symbol_to_char_offset(source, o) for o in offsets}, reverse=True):
        source = source[:index] + commands + source[index:]
    return source


def find_placeholders(source: str) -> list[tuple[int, int, str]]:
    """Return ``(symbol_offset, char_index, token)`` for each ``sorry`` or ``oops``."""
    masked = proof_audit.strip_isabelle_comments_and_strings(source)
    return [
        (char_to_symbol_offset(source, m.start()), m.start(), m.group(1))
        for m in _PLACEHOLDER_RE.finditer(masked)
    ]


def proof_boundaries(source: str) -> list[int]:
    """Symbol offsets where a previous proof ends (at ``oops`` or a new lemma).

    A proof state from before one of these belongs to another lemma."""
    masked = proof_audit.strip_isabelle_comments_and_strings(source)
    lemmas = [char_to_symbol_offset(source, m.start()) for m in _LEMMA_START_RE.finditer(masked)]
    return [offset for offset, _, token in find_placeholders(source) if token == "oops"] + lemmas


def find_open_proofs(
    theory_name: str,
    source: str,
    messages: Iterable[IsabelleMessage],
    *,
    include_placeholders: bool = True,
    fallback_sorry_without_states: bool = False,
) -> list[OpenProof]:
    """Find deduplicated open proof sites in ``theory_name`` where tools can run."""
    own = [m for m in messages if m.theory in (theory_name, None)]
    placeholders = find_placeholders(source)
    boundaries = proof_boundaries(source)

    proofs: list[OpenProof] = []
    for msg in own:
        if msg.kind != "error" or msg.offset is None:
            continue
        line = (
            msg.line
            if msg.line is not None
            else source.count("\n", 0, symbol_to_char_offset(source, msg.offset)) + 1
        )
        proofs.append(
            open_proof_at(own, msg.offset, line, error_text=msg.text, boundaries=boundaries)
        )

    if include_placeholders:
        for offset, index, _ in placeholders:
            line = source.count("\n", 0, index) + 1
            proofs.append(open_proof_at(own, offset, line, boundaries=boundaries))

    sites: dict[int, OpenProof] = {}
    for proof in sorted(proofs, key=lambda p: p.offset):
        if proof.goals:
            sites.setdefault(proof.state_offset or proof.offset, proof)

    if (
        not sites
        and fallback_sorry_without_states
        and not any(m.kind == "state" for m in own)
    ):
        for offset, index, token in placeholders:
            if token == "sorry":
                line = source.count("\n", 0, index) + 1
                sites.setdefault(offset, OpenProof(offset, line, [], None))

    return list(sites.values())


def unproved_lemmas(source: str, errors: Iterable[tuple[int | None, str]]) -> set[str]:
    """Names of lemmas with an error in their statement or proof.

    Isabelle records a lemma before its proof is checked, so Sledgehammer can use one
    whose proof fails.
    """
    code = proof_audit._mask_isabelle(source)[1]
    masked = proof_audit.strip_isabelle_comments_and_strings(code)
    begin = re.search(r"\bbegin\b", masked)
    if begin:  # a fragment's first lemma is on the same line as its added header
        code = re.sub(r"[^\n]", " ", code[: begin.end()]) + code[begin.end() :]
        masked = proof_audit.strip_isabelle_comments_and_strings(code)
    starts = [
        (masked.count("\n", 0, m.start()) + 1, m.start())
        for m in proof_audit._TOP_LEVEL_CMD_RE.finditer(masked)
    ]
    error_list = list(errors)
    unproved: set[str] = set()
    for m in proof_audit._THEOREM_DECL_RE.finditer(code):
        first = masked.count("\n", 0, m.start()) + 1
        last = next((line for line, pos in starts if pos > m.start()), sys.maxsize)
        # An error at the next command counts only if it says that this proof is open.
        if any(
            first <= line < max(last, first + 1)
            or (line == last and message.startswith(_BAD_CONTEXT))
            for line, message in error_list
            if line is not None
        ):
            unproved.add(m.group(1) or m.group(2))
    return unproved


def suggestion_uses_unproved(suggestion: str, unproved: set[str]) -> list[str]:
    """Return sorted unproved lemma names referenced by a Sledgehammer suggestion."""
    return sorted(unproved & set(re.findall(r"[A-Za-z][\w']*", suggestion)))
