"""Lightweight premise retrieval (BM25) over Isabelle/HOL ``.thy`` files.

``extraction.py`` finds the declarations; this module ranks them against a
query so proof workers receive relevant context instead of hallucinating fact
names. ``library.py`` builds an index over l4v and the AFP.
"""

from __future__ import annotations

import math
import re
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path

from .extraction import Premise, extract_premises

_TOKEN_RE = re.compile(r"[A-Za-z][A-Za-z0-9_']*")
_SYMBOL_RE = re.compile(r"\\<\^?[A-Za-z]+>")
_OPERATOR_RE = re.compile(r"\\<\^?[A-Za-z]+>|,-|>>=|>>|@|#|\[\]|:=|\|`|`|=|<|\+|\*|::|\||~")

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
    """Tokenize identifiers, splitting snake_case and lowercasing, then symbols and operators.

    Some rules, such as those about ``@`` or ``\\<lbrace>_\\<rbrace>,-``, have little else to match.
    """
    out: list[str] = []
    for raw in _TOKEN_RE.findall(_SYMBOL_RE.sub(" ", text)):
        low = raw.lower()
        if low not in _STOP_WORDS:
            out.append(low)
        if "_" in raw:
            for part in raw.split("_"):
                p = part.lower()
                if p and p not in _STOP_WORDS and p != low:
                    out.append(p)
    out += _OPERATOR_RE.findall(text)
    return out


@dataclass
class TermCounts:
    """How often each term occurs in a list of premises, in a form that is quick to save and load.

    ``postings`` maps a term to ``"position count position count ..."``. A search
    parses only the few strings its query needs.
    """

    lengths: list[int]
    postings: dict[str, str]

    @classmethod
    def of(cls, premises: list[Premise]) -> "TermCounts":
        lengths: list[int] = []
        postings: dict[str, list[str]] = {}
        for idx, p in enumerate(premises):
            tokens = _tokenize(f"{p.name} {p.name} {p.kind} {p.theory} {p.locale} {p.statement}")
            lengths.append(len(tokens))
            for tok, freq in Counter(tokens).items():
                postings.setdefault(tok, []).append(f"{idx} {freq}")
        return cls(lengths, {tok: " ".join(found) for tok, found in postings.items()})

    def find(self, term: str) -> Iterator[tuple[int, int]]:
        numbers = map(int, self.postings.get(term, "").split())
        return zip(numbers, numbers)


class PremiseIndex:
    """BM25 index over declarations extracted from Isabelle theory files.

    ``saved`` holds counts made earlier for the premises at the end of the list,
    so that only the ones before them are counted here.
    """

    def __init__(
        self, premises: list[Premise], *, saved: TermCounts | None = None, k1: float = 1.5, b: float = 0.75
    ) -> None:
        self.premises = list(premises)
        self.k1 = k1
        self.b = b
        saved = saved or TermCounts([], {})
        n_fresh = len(self.premises) - len(saved.lengths)
        fresh = TermCounts.of(self.premises[:n_fresh])
        self._counts = ((0, fresh), (n_fresh, saved))
        self._doc_lens = fresh.lengths + saved.lengths
        n_docs = len(self.premises)
        self._avg_len = (sum(self._doc_lens) / n_docs) if n_docs else 1.0

    @classmethod
    def from_source(cls, theory_name: str, text: str, file: str = "<string>") -> "PremiseIndex":
        return cls(extract_premises(theory_name, text, file))

    @classmethod
    def from_directory(cls, theories_dir: Path) -> "PremiseIndex":
        premises: list[Premise] = []
        if theories_dir.is_dir():
            for thy in sorted(theories_dir.rglob("*.thy")):
                # Facts in the proof skeleton may rest on sorry.
                if "skeleton" in thy.relative_to(theories_dir).parts:
                    continue
                text = thy.read_text(encoding="utf-8")
                premises.extend(extract_premises(thy.stem, text, str(thy)))
        return cls(premises)

    def search(
        self,
        query: str,
        top_k: int = 8,
        *,
        keep: Callable[[Premise], bool] | None = None,
    ) -> list[Premise]:
        """Return the best matches, best first, optionally only those ``keep`` accepts."""
        if top_k <= 0:
            return []
        n_docs = len(self.premises)
        scores: dict[int, float] = {}
        # Each term counts once: a goal repeats its variables, which says nothing about the fact.
        for tok in dict.fromkeys(_tokenize(query)):
            postings = [(start + idx, freq) for start, counts in self._counts for idx, freq in counts.find(tok)]
            df = len(postings)
            idf = math.log(1.0 + (n_docs - df + 0.5) / (df + 0.5))
            for idx, freq in postings:
                dlen = self._doc_lens[idx]
                denom = freq + self.k1 * (1.0 - self.b + self.b * dlen / self._avg_len)
                scores[idx] = scores.get(idx, 0.0) + idf * freq * (self.k1 + 1.0) / denom

        found: list[Premise] = []
        for idx in sorted(scores, key=lambda i: (-scores[i], i)):
            if keep is None or keep(self.premises[idx]):
                found.append(self.premises[idx])
                if len(found) == top_k:
                    break
        return found
