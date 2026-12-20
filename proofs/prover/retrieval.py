"""Lightweight premise retrieval (BM25) over Isabelle/HOL ``.thy`` files.

Indexes definitions, datatypes, records, inductive predicates, functions and
lemmas so proof workers receive relevant local context instead of hallucinating
fact names.
"""

from __future__ import annotations

import math
import re
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

_TOKEN_RE = re.compile(r"[A-Za-z][A-Za-z0-9_']*")

_DECL_START_RE = re.compile(
    r"^[ \t]*(?P<kind>definition|fun|function|primrec|inductive|inductive_set|"
    r"datatype|record|type_synonym|abbreviation|lemma|theorem|corollary|"
    r"proposition)[ \t]+"
    r'(?:(?:"(?P<qname>[^"\n]+)")|(?P<name>[A-Za-z][A-Za-z0-9_\']*))',
    re.MULTILINE,
)

_STOP_WORDS = frozenset(
    {
        "a",
        "an",
        "and",
        "assumes",
        "begin",
        "by",
        "case",
        "const",
        "datatype",
        "definition",
        "end",
        "fixes",
        "for",
        "if",
        "in",
        "is",
        "lemma",
        "let",
        "of",
        "or",
        "proof",
        "qed",
        "record",
        "section",
        "shows",
        "simp",
        "some",
        "the",
        "then",
        "theorem",
        "to",
        "where",
    }
)


def _tokenize(text: str) -> list[str]:
    """Tokenize identifiers, splitting snake_case and lowercasing."""
    out: list[str] = []
    for raw in _TOKEN_RE.findall(text):
        low = raw.lower()
        if low not in _STOP_WORDS:
            out.append(low)
        if "_" in raw:
            for part in raw.split("_"):
                p = part.lower()
                if p and p not in _STOP_WORDS and p != low:
                    out.append(p)
    return out


def _strip_comments(text: str) -> str:
    """Blank nested ``(* ... *)`` comments while preserving line numbers."""
    out = list(text)
    n = len(text)
    i = 0
    depth = 0
    while i < n:
        if depth > 0:
            if text.startswith("(*", i):
                depth += 1
                out[i] = out[i + 1] = " "
                i += 2
            elif text.startswith("*)", i):
                depth -= 1
                out[i] = out[i + 1] = " "
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif text.startswith("(*", i):
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
        else:
            i += 1
    return "".join(out)


@dataclass(frozen=True)
class Premise:
    name: str
    kind: str
    theory: str
    statement: str
    file: str
    line: int

    def format_prompt_line(self) -> str:
        compact = " ".join(self.statement.split())
        if len(compact) > 220:
            compact = compact[:217] + "..."
        return f"[{self.theory}] {self.kind} {self.name}: {compact}"


class PremiseIndex:
    """BM25 index over declarations extracted from Isabelle theory files."""

    def __init__(self, premises: list[Premise], *, k1: float = 1.5, b: float = 0.75) -> None:
        self.premises = list(premises)
        self.k1 = k1
        self.b = b
        self._doc_tfs: list[Counter[str]] = []
        self._doc_lens: list[int] = []
        df: Counter[str] = Counter()

        for p in self.premises:
            tokens = _tokenize(f"{p.name} {p.name} {p.kind} {p.theory} {p.statement}")
            tf = Counter(tokens)
            self._doc_tfs.append(tf)
            self._doc_lens.append(len(tokens))
            for tok in tf:
                df[tok] += 1

        n_docs = len(self.premises)
        self._avg_len = (sum(self._doc_lens) / n_docs) if n_docs else 1.0
        self._idf = {
            tok: math.log(1.0 + (n_docs - freq + 0.5) / (freq + 0.5))
            for tok, freq in df.items()
        }

    @classmethod
    def from_source(cls, theory_name: str, text: str, file: str = "<string>") -> "PremiseIndex":
        return cls(_extract_premises(theory_name, text, file))

    @classmethod
    def from_directory(cls, theories_dir: Path) -> "PremiseIndex":
        premises: list[Premise] = []
        if theories_dir.is_dir():
            for thy in sorted(theories_dir.rglob("*.thy")):
                text = thy.read_text(encoding="utf-8")
                premises.extend(_extract_premises(thy.stem, text, str(thy)))
        return cls(premises)

    def search(self, query: str, top_k: int = 8) -> list[Premise]:
        if top_k <= 0 or not self.premises:
            return []
        q_tokens = _tokenize(query)
        if not q_tokens:
            return []

        scored: list[tuple[float, int, Premise]] = []
        for idx, (premise, tf, dlen) in enumerate(
            zip(self.premises, self._doc_tfs, self._doc_lens)
        ):
            score = 0.0
            for tok in q_tokens:
                freq = tf.get(tok, 0)
                if freq == 0:
                    continue
                idf = self._idf.get(tok, 0.0)
                denom = freq + self.k1 * (1.0 - self.b + self.b * dlen / self._avg_len)
                score += idf * (freq * (self.k1 + 1.0)) / denom
            if score > 0.0:
                scored.append((score, -idx, premise))

        scored.sort(key=lambda item: (item[0], item[1]), reverse=True)
        return [item[2] for item in scored[:top_k]]


def _extract_premises(theory_name: str, raw: str, file: str) -> list[Premise]:
    cleaned = _strip_comments(raw)
    matches = list(_DECL_START_RE.finditer(cleaned))
    premises: list[Premise] = []
    for i, m in enumerate(matches):
        name = m.group("qname") or m.group("name")
        kind = m.group("kind")
        start = m.start()
        end = matches[i + 1].start() if i + 1 < len(matches) else len(cleaned)
        snippet = cleaned[start:end].strip()
        # Trim trailing section / end commands from the last declaration
        snippet = re.split(r"\n[ \t]*(?:section|subsection|end)\b", snippet, maxsplit=1)[0].strip()
        line = cleaned.count("\n", 0, start) + 1
        premises.append(
            Premise(
                name=name,
                kind=kind,
                theory=theory_name,
                statement=snippet,
                file=file,
                line=line,
            )
        )
    return premises
