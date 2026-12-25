"""Extract declarations from Isabelle theory sources without running Isabelle.

This is a scanner for outer syntax, not a parser. It covers plain Isabelle/HOL
and the l4v commands that produce facts: ``crunch``, ``lemmas``, and lemmas
stated in a locale. Facts made by other commands (``interpretation``,
``datatype`` theorems, ``requalify_facts``) are not listed.
"""

from __future__ import annotations

import re
from collections.abc import Iterator
from dataclasses import dataclass

_LEMMA_KINDS = ("lemma", "theorem", "corollary", "proposition", "schematic_goal")
_CONST_KINDS = (
    "definition", "fun", "function", "primrec", "partial_function", "inductive",
    "inductive_set", "coinductive", "datatype", "codatatype", "record",
    "type_synonym", "typedef", "abbreviation",
)
_LOCALE_KINDS = ("locale", "class")
# Commands that open a block when followed by ``begin``.
_OTHER_BLOCKS = ("context", "theory", "instantiation", "overloading", "bundle", "notepad", "experiment")
# Commands that only mark where the previous declaration ends.
_OTHER_COMMANDS = (
    "ML", "ML_file", "ML_val", "SML_file", "add_try_method", "arch_requalify_consts",
    "arch_requalify_facts", "arch_requalify_types", "attribute_setup", "axiomatization",
    "adhoc_overloading", "bnf", "chapter", "clear_named_theorems", "code_printing", "coinductive_set",
    "consts", "copy_bnf", "corec", "corecursive", "crunch_ignore",
    "declaration", "declare", "export_code", "find_theorems", "free_constructors",
    "global_interpretation", "global_naming", "arch_global_naming", "hide_const", "hide_fact",
    "hide_type", "inductive_cases", "inductive_simps", "instance", "interpretation",
    "lift_bnf", "lift_definition", "local_setup", "method", "method_setup", "named_theorems",
    "no_adhoc_overloading", "no_notation", "no_syntax", "no_translations", "no_type_notation", "nonterminal",
    "notation", "paragraph", "parse_ast_translation", "parse_translation", "primcorec", "primcorecursive",
    "print_ast_translation", "print_translation", "quotient_definition", "quotient_type", "requalify_consts", "requalify_facts",
    "requalify_types", "section", "setup", "setup_lifting", "simproc_setup", "specification", "subclass", "sublocale",
    "subparagraph", "subsection", "subsubsection", "syntax", "syntax_declaration", "term", "termination", "text",
    "text_raw", "thm", "translations", "type_notation", "typed_print_translation", "typedecl", "unbundle", "value",
)  # fmt: skip

_COMMANDS = frozenset(
    (*_LEMMA_KINDS, *_CONST_KINDS, *_LOCALE_KINDS, *_OTHER_BLOCKS, *_OTHER_COMMANDS, "lemmas", "crunch", "begin", "end")
)
# Matching any word and looking it up is much faster than an alternation of every command.
_WORD_RE = re.compile(r"(?<![\w'.\-])[A-Za-z_]++(?![\w'.\-])")
# What may precede a command on its line.
_LINE_PREFIX_RE = re.compile(r"(?:^|(?<![\w'.])(?:begin|end))[ \t]*(?P<mod>(?:(?:private|qualified)\s+)*)$")
_PROOF_RE = re.compile(
    r"(?<![\w'.])(?:by|apply|proof|using|unfolding|supply|including|sorry|oops|done|nitpick|quickcheck|"
    r"sledgehammer|subgoal)(?![\w'.])|(?<=\s)\.\.?(?=\s|$)"
)
_IDENT_RE = re.compile(r"(?:[^\W\d]|\\<\^?\w+>)(?:[\w']|\\<\^?\w+>|\.(?=\w))*")
_LEX_RE = re.compile(r'\(\*|"|`|\\<open>|‹')
# The contents of a string, in which only the delimiter and backslash are escaped.
_STRING_RES = {
    '"': re.compile(r'(?:[^"\\]+|\\["\\]|\\)*+'),
    "`": re.compile(r"(?:[^`\\]+|\\[`\\]|\\)*+"),
}
_COMMENT_RE = re.compile(r"\(\*|\*\)")
_CARTOUCHE_RE = re.compile(r"\\<open>|‹|\\<close>|›")
_CONTEXT_ELEMENTS = frozenset(
    {"assumes", "begin", "constrains", "defines", "fixes", "for", "if", "in", "includes", "notes", "obtains",
     "shows", "when", "where"}
)  # fmt: skip
_ELEMENT_RE = re.compile(r"(?<![\w'.])(assumes|fixes|constrains|defines|notes|includes|shows|obtains)(?![\w'.])")
_AND_RE = re.compile(r"(?<![\w'.])and(?![\w'.])")

# crunch instances with ``prefix_name_scheme = true`` in lib/Crunch_Instances_*.thy,
# which name facts ``no_fail_f`` rather than ``f_no_fail``.
_PREFIX_CRUNCH = frozenset({"no_fail"})


@dataclass(frozen=True)
class Premise:
    name: str
    kind: str
    theory: str
    statement: str
    file: str
    line: int
    session: str = ""
    locale: str = ""

    @property
    def qualified_theory(self) -> str:
        return f"{self.session}.{self.theory}" if self.session else self.theory

    def format_prompt_line(self) -> str:
        compact = " ".join(self.statement.split())
        if len(compact) > 220:
            compact = compact[:217] + "..."
        where = f"{self.theory}, locale {self.locale}" if self.locale else self.theory
        return f"[{where}] {self.kind} {self.name}: {compact}"


def _blank(text: str) -> str:
    return "\n".join([" " * len(line) for line in text.split("\n")])


def _nested_end(text: str, pos: int, pattern: re.Pattern[str], openers: tuple[str, ...]) -> int:
    depth = 0
    for m in pattern.finditer(text, pos):
        depth += 1 if m.group() in openers else -1
        if depth == 0:
            return m.end()
    return len(text)


def mask_source(text: str) -> tuple[str, str]:
    """Return ``(clean, mask)``, both the same length as ``text``.

    ``clean`` has comments blanked. ``mask`` also has the contents of strings
    and cartouches blanked, so any word left in it is outer syntax.
    """
    clean: list[str] = []
    mask: list[str] = []
    pos = 0
    while m := _LEX_RE.search(text, pos):
        start = m.start()
        clean.append(text[pos:start])
        mask.append(text[pos:start])
        opener = m.group()
        if opener == "(*":
            pos = _nested_end(text, start, _COMMENT_RE, ("(*",))
            blank = _blank(text[start:pos])
            clean.append(blank)
            mask.append(blank)
            continue
        if opener in ('"', "`"):
            m = _STRING_RES[opener].match(text, start + 1)
            pos = min(m.end() + 1, len(text))
        else:
            pos = _nested_end(text, start, _CARTOUCHE_RE, ("\\<open>", "‹"))
        body = text[start:pos]
        clean.append(body)
        mask.append('"' + _blank(body[1:-1]) + '"' if len(body) > 1 else body)
    clean.append(text[pos:])
    mask.append(text[pos:])
    return "".join(clean), "".join(mask)


def _skip_space(mask: str, pos: int, end: int) -> int:
    while pos < end and mask[pos].isspace():
        pos += 1
    return pos


def _skip_group(mask: str, pos: int, end: int) -> int:
    """Skip a bracketed group at ``pos``, if there is one, and following space."""
    pos = _skip_space(mask, pos, end)
    closer = {"(": ")", "[": "]"}.get(mask[pos : pos + 1])
    if closer is None or pos >= end:
        return pos
    opener, depth = mask[pos], 0
    while pos < end:
        depth += (mask[pos] == opener) - (mask[pos] == closer)
        pos += 1
        if depth == 0:
            break
    return _skip_space(mask, pos, end)


class _Segment:
    """One command and its arguments, up to the start of the next command."""

    def __init__(self, clean: str, mask: str, kind: str, start: int, args: int, end: int) -> None:
        self.clean, self.mask, self.kind = clean, mask, kind
        self.start, self.end = start, end
        self.locale = ""
        self.pos = _skip_space(mask, args, end)
        target = re.compile(r"\(\s*in\s+").match(mask, self.pos, end)
        if target:
            self.locale = self._name_at(target.end())[0]
            self.pos = _skip_group(mask, self.pos, end)

    def _name_at(self, pos: int) -> tuple[str, int]:
        """Read an identifier or quoted name; the name is empty if there is none."""
        if pos < self.end and self.mask[pos] == '"':
            close = self.mask.find('"', pos + 1, self.end)
            if close < 0:
                return "", pos
            raw = self.clean[pos : close + 1]
            for opener, closer in (("\\<open>", "\\<close>"), ("‹", "›"), ('"', '"')):
                if raw.startswith(opener):
                    raw = raw[len(opener) : -len(closer)]
                    break
            return raw.strip(), close + 1
        m = _IDENT_RE.match(self.mask, pos, self.end)
        return (m.group(), m.end()) if m else ("", pos)

    def label_at(self, pos: int, closer: str = ":") -> str:
        """The fact name in ``name[attributes]:`` at ``pos``, or an empty string."""
        name, after = self._name_at(_skip_space(self.mask, pos, self.end))
        after = _skip_group(self.mask, after, self.end) if self.mask[after : after + 1] != "(" else after
        after = _skip_space(self.mask, after, self.end)
        ok = self.mask[after : after + 1] == closer and self.mask[after : after + 2] != "::"
        return name if ok and name not in _CONTEXT_ELEMENTS and not re.search(r"\s", name) else ""

    def labelled(self, start: int, end: int, closer: str = ":") -> list[tuple[str, str]]:
        """The name and text of each fact in ``a: ... and b: ...`` between two positions."""
        def outside(m: re.Match[str]) -> bool:  # not the ``and`` of an attribute such as [where x=y and z=w]
            before = self.mask[start : m.start()]
            return before.count("[") <= before.count("]")

        ands = [m for m in _AND_RE.finditer(self.mask, start, end) if outside(m)]
        starts = [start, *(m.end() for m in ands)]
        ends = [*(m.start() for m in ands), end]
        return [
            (name, self.clean[pos:stop].strip())
            for pos, stop in zip(starts, ends)
            if (name := self.label_at(pos, closer))
        ]

    def labels(self, start: int, end: int) -> list[str]:
        return [name for name, _ in self.labelled(start, end)]

    def cut(self, pattern: re.Pattern[str]) -> None:
        if m := pattern.search(self.mask, self.pos, self.end):
            self.end = m.start()

    @property
    def text(self) -> str:
        return self.clean[self.start : self.end].strip()


def _lemma_names(seg: _Segment) -> list[str]:
    seg.cut(_PROOF_RE)
    names = [name] if (name := seg.label_at(seg.pos)) else []
    elements = list(_ELEMENT_RE.finditer(seg.mask, seg.pos, seg.end))
    if shows := [m for m in elements if m.group() == "shows"]:
        names += seg.labels(shows[-1].end(), seg.end)
    elif not elements:
        names += seg.labels(seg.pos, seg.end)
    return names


def declared_name(seg: _Segment, pos: int) -> str:
    """The constant or type declared at ``pos``, or an empty string."""
    # Options, attributes and type arguments: (sequential), [simp]:, 'a, ('a, 'b).
    while True:
        after = _skip_group(seg.mask, pos, seg.end)
        if m := re.compile(r"'\w+|:(?!:)").match(seg.mask, after, seg.end):
            after = _skip_space(seg.mask, m.end(), seg.end)
        if after == pos:
            break
        pos = after
    name, _ = seg._name_at(pos)
    if seg.mask[pos : pos + 1] == '"':  # definition "f x = ...", with no declared name
        m = _IDENT_RE.search(name)
        name = m.group() if m else ""
    return name if name not in _CONTEXT_ELEMENTS else ""


def _const_names(seg: _Segment) -> list[str]:
    seg.cut(_PROOF_RE)
    return [name] if (name := declared_name(seg, seg.pos)) else []


def _lemmas_facts(seg: _Segment) -> list[tuple[str, str]]:
    return [(name, f"lemmas {body}") for name, body in seg.labelled(seg.pos, seg.end, "=")]


def _crunch_facts(seg: _Segment) -> list[tuple[str, str]]:
    """The facts a ``crunch`` names directly.

    ``crunch f, g for inv[wp]: P`` proves ``f_inv`` and ``g_inv``. It also
    proves facts about functions that ``f`` and ``g`` call, and may add
    preconditions. Neither is visible in the source.
    """
    split = re.compile(r"(?<![\w'.])for(?![\w'.])").search(seg.mask, seg.pos, seg.end)
    if not split:
        return []
    consts = [c.strip().strip('"') for c in seg.clean[seg.pos : split.start()].split(",")]
    facts = []
    starts = [split.end(), *(m.end() for m in _AND_RE.finditer(seg.mask, split.end(), seg.end))]
    for pos in starts:
        pos = _skip_space(seg.mask, pos, seg.end)
        instance = ""
        if seg.mask[pos : pos + 1] == "(":
            after = _skip_group(seg.mask, pos, seg.end)
            instance, pos = seg.clean[pos:after].strip(" \t\n()"), after
        prop, pos = seg._name_at(pos)
        if not prop:
            continue
        pos = _skip_group(seg.mask, pos, seg.end) if seg.mask[pos : pos + 1] == "[" else pos
        pos = _skip_space(seg.mask, pos, seg.end)
        term = ""
        if seg.mask[pos : pos + 1] == ":":
            term, _ = seg._name_at(_skip_space(seg.mask, pos + 1, seg.end))
        for const in filter(None, consts):
            base = const.rsplit(".", 1)[-1]
            if instance in _PREFIX_CRUNCH:
                facts.append((f"{prop}_{base}", f"{prop} {const}"))
            else:
                shown = f"\\<lbrace>{term}\\<rbrace> {const} \\<lbrace>\\<lambda>_. {term}\\<rbrace>"
                facts.append((f"{base}_{prop}", shown if term else f"{prop} {const}"))
    return facts


def _locale_assumptions(seg: _Segment) -> list[tuple[str, str]]:
    elements = list(_ELEMENT_RE.finditer(seg.mask, seg.pos, seg.end))
    ends = [*(m.start() for m in elements[1:]), seg.end]
    return [
        (name, f"assumes {body}")
        for m, end in zip(elements, ends)
        if m.group() == "assumes"
        for name, body in seg.labelled(m.end(), end)
    ]


@dataclass(frozen=True)
class Command:
    """A command in a theory, with the blocks that enclose it."""

    kind: str
    segment: _Segment
    locale: str
    modifiers: str  # ``private`` or ``qualified``
    blocks: tuple[str, ...]  # the command that opened each enclosing block


def scan_commands(raw: str) -> Iterator[Command]:
    """Every known command of a theory in order, other than ``begin`` and ``end``."""
    clean, mask = mask_source(raw)
    tokens: list[tuple[str, int, int, str]] = []  # word, start, end, modifiers
    for m in _WORD_RE.finditer(mask):
        if m.group() not in _COMMANDS:
            continue
        if m.group() in ("begin", "end"):
            tokens.append((m.group(), m.start(), m.end(), ""))
            continue
        line_start = mask.rfind("\n", 0, m.start()) + 1
        prefix = _LINE_PREFIX_RE.search(mask[line_start : m.start()])
        if prefix:
            tokens.append((m.group(), m.start(), m.end(), prefix.group("mod")))

    blocks: list[tuple[str, str]] = []  # command and locale of each enclosing block
    pending = ("", "")  # the last command and the locale it names, in case ``begin`` follows
    for i, (kind, start, args, modifiers) in enumerate(tokens):
        if kind == "begin":
            blocks.append(pending)
            pending = ("", "")
            continue
        if kind == "end":
            if blocks:
                blocks.pop()
            continue
        end = tokens[i + 1][1] if i + 1 < len(tokens) else len(clean)
        seg = _Segment(clean, mask, kind, start, args, end)
        opens = ""
        if kind in _LOCALE_KINDS or kind == "context":
            opens, _ = seg._name_at(seg.pos)
            if kind == "context" and opens in _CONTEXT_ELEMENTS:
                opens = ""
        pending = (kind, opens)
        locale = seg.locale or next((name for _, name in reversed(blocks) if name), "")
        yield Command(kind, seg, locale, modifiers, tuple(k for k, _ in blocks))


def extract_premises(theory_name: str, raw: str, file: str, session: str = "") -> list[Premise]:
    premises: list[Premise] = []
    line, line_pos = 1, 0
    for command in scan_commands(raw):
        kind, seg, locale = command.kind, command.segment, command.locale
        facts: list[tuple[str, str, str, str]] = []  # name, kind, statement, locale
        if kind in _LEMMA_KINDS:
            names = _lemma_names(seg)
            facts = [(name, kind, seg.text, locale) for name in dict.fromkeys(names)]
        elif kind in _CONST_KINDS:
            names = _const_names(seg)
            facts = [(name, kind, seg.text, locale) for name in names]
        elif kind == "lemmas":
            facts = [(name, kind, body, locale) for name, body in _lemmas_facts(seg)]
        elif kind == "crunch":
            facts = [(name, kind, body, locale) for name, body in _crunch_facts(seg)]
        elif kind in _LOCALE_KINDS:
            opens, _ = seg._name_at(seg.pos)
            if opens:
                facts = [(opens, kind, seg.text, "")]
                facts += [(name, "assumes", body, opens) for name, body in _locale_assumptions(seg)]

        if "private" in command.modifiers or not facts:
            continue  # a private fact cannot be used outside its block
        line += seg.clean.count("\n", line_pos, seg.start)
        line_pos = seg.start
        premises.extend(
            Premise(name, fact_kind, theory_name, statement, file, line, session, where)
            for name, fact_kind, statement, where in facts
        )
    return premises
