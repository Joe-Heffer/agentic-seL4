"""The held-out benchmark for metric AI2, and its contamination checks.

``benchmarks/proving/holdout_suite.toml`` names lemmas in l4v and the AFP without
quoting them. This module rebuilds each one from the pinned sources: the theory
as it stood just before the lemma, then the statement. Everything stated later,
including the lemma itself, is therefore out of reach of a proof.

Each lemma is also given in a renamed form, in which the names that its own
theory declares, and the variables of the statement, are replaced. See
``docs/proposals/holdout-protocol.md`` for the protocol this supports.
"""

from __future__ import annotations

import hashlib
import re
import tomllib
from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from datetime import date
from functools import cached_property
from pathlib import Path

from .extraction import _LEMMA_KINDS, Command, Premise, _lemma_names, extract_premises, scan_commands
from .library import (
    _HEADER_RE,
    _IMPORT_RE,
    HOLDOUT,
    PROJECT_DIR,
    ROOT,
    SOURCES_DIR,
    LibraryError,
    TheoryGraph,
    find_sessions,
    load_holdout,
)
from .orchestrator import Obligation
from .retrieval import PremiseIndex

SUITE = ROOT / "benchmarks" / "proving" / "holdout_suite.toml"
VARIANTS = ("original", "renamed")
RENAMED_SUFFIX = "-R"
_DOCUMENT_COMMANDS = frozenset(
    {"text", "text_raw", "chapter", "section", "subsection", "subsubsection", "paragraph", "subparagraph"}
)
_FACT_KINDS = frozenset({*_LEMMA_KINDS, "lemmas", "crunch", "assumes"})
_REQUIRED = {"id", "source", "session", "theory", "name", "difficulty", "public", "statement_sha256", "variables"}
_OPTIONAL = {"commit", "declared", "keep"}

_GREEK = (
    "alpha|beta|gamma|delta|epsilon|zeta|eta|theta|iota|kappa|mu|nu|xi|pi|rho|sigma|tau|upsilon|phi|chi|psi|omega|"
    "Gamma|Delta|Theta|Lambda|Xi|Pi|Sigma|Upsilon|Phi|Psi|Omega"
)
_LETTER = rf"(?:[A-Za-z]|\\<(?:[A-Za-z]{{1,2}}|{_GREEK})>)"
# \<in> and \<or> look like two-letter names but are operators.
_NOT_LETTERS = r"(?!\\<(?:in|or|le|ge|lt|gt|ll|gg|Or|Un|to|mp|pm|bar|eq)>)"
_WORD = rf"(?:{_NOT_LETTERS}{_LETTER})(?:{_NOT_LETTERS}{_LETTER}|[\w']|\\<\^sub>(?=\w))*"
# A type variable, a possibly qualified name, or any other symbol, which is left alone.
_TOKEN_RE = re.compile(rf"'{_WORD}|(?P<name>{_WORD}(?:\.{_WORD})*)|\\<\^?\w+>|\d\w*")
_DERIVED_RE = re.compile(r"(.+?)(_def|_defs|_axioms|_raw_def|_tac)")
_VARIABLE_RE = re.compile(r"[A-Za-z][A-Za-z0-9]?'*")


class HoldoutError(LibraryError):
    """The held-out suite is malformed, or does not match its sources."""


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def squash(text: str) -> str:
    return " ".join(text.split())


def proposition(statement: str) -> str:
    """The statement without its command, name and attributes."""
    m = re.search(r'"|\\<open>|‹', statement)
    return squash(statement[m.start() :]) if m else ""


def shape(statement: str) -> str:
    """A proposition with its short variables numbered, so that renaming one does not hide a copy."""
    seen: dict[str, str] = {}

    def number(m: re.Match[str]) -> str:
        name = m.group("name")
        if not name or not _VARIABLE_RE.fullmatch(name):
            return m.group()
        return seen.setdefault(name, f"?{len(seen)}")

    return re.sub(r"\s+", "", _TOKEN_RE.sub(number, proposition(statement)))


# ---------------------------------------------------------------------------
# Finding a lemma in its theory
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Lemma:
    """A lemma, the theory text before it, and the proof its authors gave."""

    prefix: str
    statement: str
    proof: str

    @property
    def difficulty(self) -> str:
        """From the length of the authors' proof: one line, up to nine, or more."""
        lines = sum(1 for line in self.proof.splitlines() if line.strip())
        return "easy" if lines <= 1 else "medium" if lines < 10 else "hard"


def cut_theory(raw: str, name: str) -> Lemma:
    """Split a theory at the lemma called ``name``, dropping comments and document text."""
    parts: list[str] = []
    pos = 0
    for command in scan_commands(raw):
        seg, end = command.segment, command.segment.end
        if command.kind in _LEMMA_KINDS and name in _lemma_names(seg):  # also cuts seg at the proof
            _require_top_level(command, name)
            parts.append(seg.clean[pos : seg.start])
            prefix = re.sub(r"[ \t]+$", "", "".join(parts), flags=re.MULTILINE)
            prefix = re.sub(r"\n{3,}", "\n\n", prefix).strip()
            return Lemma(prefix, seg.text, seg.clean[seg.end : end].strip())
        if command.kind in _DOCUMENT_COMMANDS:
            parts.append(seg.clean[pos : seg.start])
            pos = end
    raise HoldoutError(f"no lemma called {name}")


def _require_top_level(command: Command, name: str) -> None:
    if command.blocks != ("theory",) or command.locale:
        raise HoldoutError(f"{name} is stated inside a locale or context, which is not supported")


# ---------------------------------------------------------------------------
# The renamed form
# ---------------------------------------------------------------------------


def rename(text: str, names: dict[str, str]) -> str:
    """Replace whole names, including in ``foo_def`` and ``foo.simps``."""

    def part(word: str) -> str:
        if word in names:
            return names[word]
        m = _DERIVED_RE.fullmatch(word)
        return names[m.group(1)] + m.group(2) if m and m.group(1) in names else word

    def replace(m: re.Match[str]) -> str:
        name = m.group("name")
        return ".".join(part(word) for word in name.split(".")) if name else m.group()

    return _TOKEN_RE.sub(replace, text)


def words(text: str) -> set[str]:
    return {word for m in _TOKEN_RE.finditer(text) if m.group("name") for word in m.group("name").split(".")}


def _letters(number: int) -> str:
    """a, b, ..., z, aa, ab, ...: Isabelle reads digits at the end of ``?x1`` as an index, not as part of the name."""
    text = ""
    number += 1
    while number:
        number, digit = divmod(number - 1, 26)
        text = chr(ord("a") + digit) + text
    return text


def replaceable(prefix: str, keep: Iterable[str]) -> list[Premise]:
    """What a theory declares, apart from ``keep`` and names used before they are declared.

    A name used earlier refers to something in an imported theory as well, so
    replacing it would change what the earlier text means.
    """
    kept, seen, line = set(keep), set(), 1
    lines, found = prefix.split("\n"), []
    for premise in extract_premises("T", prefix, "T.thy"):
        seen |= words("\n".join(lines[line - 1 : premise.line - 1]))
        line = max(line, premise.line)
        if premise.name not in kept and premise.name not in seen:
            found.append(premise)
        elif premise.name not in {p.name for p in found}:
            kept.add(premise.name)
    return found


def renamed_lemma(
    lemma: Lemma, name: str, variables: Iterable[str], declared: Iterable[str] = (), keep: Iterable[str] = ()
) -> Lemma:
    """Rename what the theory declares everywhere, and ``variables`` in the statement and proof."""
    used = words("\n".join((lemma.prefix, lemma.statement, lemma.proof)))
    fresh: dict[str, str] = {}

    def add(old: str, stem: str) -> None:
        if old not in fresh:
            new = f"{stem}_{_letters(len(fresh))}"
            if new in used:
                raise HoldoutError(f"the new name {new} is already in use")
            fresh[old] = new

    for premise in replaceable(lemma.prefix, keep):
        add(premise.name, "fact" if premise.kind in _FACT_KINDS else "const")
    add(name, "fact")
    in_scope = words(lemma.prefix)
    for extra in declared:
        if extra not in in_scope:
            raise HoldoutError(f"{name}: declared name {extra} is not in the theory")
        add(extra, "const")
    everywhere = dict(fresh)
    in_statement = words(lemma.statement)
    for variable in variables:
        if variable not in in_statement or variable in everywhere:
            raise HoldoutError(f"{name}: {variable} is not a variable of the statement")
        add(variable, "v")
    return Lemma(rename(lemma.prefix, everywhere), rename(lemma.statement, fresh), rename(lemma.proof, fresh))


# ---------------------------------------------------------------------------
# The suite
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Item:
    """One held-out lemma, rebuilt from the sources."""

    entry: dict
    lemma: Lemma
    renamed: Lemma
    context: tuple[Premise, ...]  # what the theory can see: its own facts first, then its imports'
    imports: str

    def theory_name(self, variant: str) -> str:
        number = self.entry["id"].replace("-", "_")
        return f"Holdout_{number}" + ("_R" if variant == "renamed" else "")

    def obligation(self, variant: str) -> Obligation:
        form = self.lemma if variant == "original" else self.renamed
        renamed = variant == "renamed"
        theory = self.theory_name(variant)
        name = next(iter(_lemma_names(next(scan_commands(form.statement)).segment)), self.entry["name"])
        return Obligation(
            id=self.entry["id"] + (RENAMED_SUFFIX if renamed else ""),
            name=name,
            theory=theory,
            statement=form.statement,
            difficulty=self.entry["difficulty"],
            theory_prefix=_with_header(form.prefix, theory, self.imports),
            reviewed_prefix=True,
            premises=self._index(form, theory),
        )

    def _index(self, form: Lemma, theory: str) -> PremiseIndex:
        return PremiseIndex([*extract_premises(theory, form.prefix, f"{theory}.thy"), *self.context])


def _with_header(prefix: str, theory: str, imports: str) -> str:
    """Give the theory a new name, and imports that resolve from any directory."""
    m = _HEADER_RE.search(prefix)
    if not m:
        raise HoldoutError(f"{theory}: no theory header")
    start = re.search(r"\btheory\b", prefix[m.start() :]).start() + m.start()
    old = prefix[start + len("theory") : m.start("imports")].split()[0].strip('"')
    body = re.sub(rf"(?<![\w.'>]){re.escape(old)}\.(?=\w)", f"{theory}.", prefix[m.end("imports") :])
    return f"theory {theory}\n  imports {imports}\n{body.lstrip()}"


class Suite:
    """The register of held-out lemmas, and the sources it is rebuilt from."""

    def __init__(self, path: Path = SUITE, sources_dir: Path = SOURCES_DIR) -> None:
        raw = tomllib.loads(path.read_text(encoding="utf-8"))
        self.path, self.sources_dir = path, sources_dir
        self.meta: dict = raw.get("suite", {})
        self.sources: dict[str, dict] = raw.get("source", {})
        self.entries: list[dict] = raw.get("obligation", [])

    # -- checks that need no sources ---------------------------------------

    def register_errors(self, holdout: Path = HOLDOUT, repository: Iterable[Path] | None = None) -> list[str]:
        """Problems visible from the committed files alone."""
        errors: list[str] = []
        ids = [entry.get("id", "?") for entry in self.entries]
        errors += [f"{i}: id used more than once" for i in sorted({i for i in ids if ids.count(i) > 1})]
        excluded = load_holdout(holdout)
        for entry in self.entries:
            label = entry.get("id", "?")
            if (missing := _REQUIRED - set(entry)) or (unknown := set(entry) - _REQUIRED - _OPTIONAL):
                what = f"missing {sorted(missing)}" if missing else f"unknown {sorted(unknown)}"
                errors.append(f"{label}: {what}")
                continue
            source = self.sources.get(entry["source"])
            if source is None:
                errors.append(f"{label}: unknown source {entry['source']}")
                continue
            if not entry["public"] > source["baseline_date"]:
                errors.append(f"{label}: public {entry['public']} is not after the baseline {source['baseline_date']}")
            if entry["source"] == "afp":
                record = source["entries"].get(entry["session"])
                if record is None or record["submitted"] != entry["public"]:
                    errors.append(f"{label}: public date differs from that of AFP entry {entry['session']}")
            elif not re.fullmatch(r"[0-9a-f]{40}", entry.get("commit", "")):
                errors.append(f"{label}: needs the full commit that introduced it")
            if not any(self._covers(rule, entry) for rule in excluded):
                errors.append(f"{label}: {entry['session']}.{entry['theory']}.{entry['name']} is not in {holdout.name}")
        return errors + list(self._mentions(_repository_text() if repository is None else repository))

    @staticmethod
    def _covers(rule: dict[str, str], entry: dict) -> bool:
        return all(rule[key] == entry[key] for key in ("session", "theory", "name") if key in rule)

    def _mentions(self, files: Iterable[Path]) -> Iterator[str]:
        """Held-out names in files that a prover, or a prompt built from them, could read."""
        names = {entry["name"]: entry["id"] for entry in self.entries if "name" in entry and "id" in entry}
        for path in files:
            for name in sorted(names.keys() & words(path.read_text(encoding="utf-8"))):
                yield f"{names[name]}: {name} is mentioned in {path}"

    # -- rebuilding ---------------------------------------------------------

    def source_dir(self, source: str) -> Path:
        pin = self.sources[source]
        return self.sources_dir / (f"l4v-{pin['commit']}" if source == "l4v" else f"afp-{pin['version']}")

    @cached_property
    def graph(self) -> TheoryGraph:
        roots = [self.source_dir("l4v")] if "l4v" in self.sources else []
        roots += [self.source_dir("afp") / "thys" / name for name in self.sources.get("afp", {}).get("entries", {})]
        if absent := [str(root) for root in roots if not root.is_dir()]:
            raise HoldoutError(
                f"held-out sources are not downloaded ({', '.join(absent)}); run scripts/fetch-proof-sources.sh holdout"
            )
        sessions = {}
        for root in roots:
            sessions |= find_sessions(root, self.sources.get("l4v", {}).get("arch", ""))
        return TheoryGraph(sessions)

    @cached_property
    def _premises(self) -> dict[str, list[Premise]]:
        return {}

    def _facts(self, theory: str) -> list[Premise]:
        if theory not in self._premises:
            path, session = self.graph.path(theory), theory.rpartition(".")[0]
            raw = path.read_text(encoding="utf-8") if path else ""
            self._premises[theory] = extract_premises(theory.rpartition(".")[2], raw, f"{theory}.thy", session)
        return self._premises[theory]

    def item(self, entry: dict) -> Item:
        theory = f"{entry['session']}.{entry['theory']}"
        path = self.graph.path(theory)
        if path is None:
            raise HoldoutError(f"{entry['id']}: no theory {theory} in the sources")
        lemma = cut_theory(path.read_text(encoding="utf-8"), entry["name"])
        renamed = renamed_lemma(lemma, entry["name"], entry["variables"], entry.get("declared", ()), entry.get("keep", ()))
        header = _HEADER_RE.search(lemma.prefix)
        names = [a or b for a, b in _IMPORT_RE.findall(header.group("imports"))] if header else []
        imports = [self.graph.resolve(name, entry["session"]) for name in names]
        context = [fact for name in sorted(self.graph.closure(imports)) for fact in self._facts(name)]
        return Item(entry, lemma, renamed, tuple(context), " ".join(f'"{name}"' for name in imports))

    def items(self) -> Iterator[Item]:
        return map(self.item, self.entries)

    def obligations(self) -> list[Obligation]:
        """Both forms of every lemma, after checking them against the register."""
        found = []
        for item in self.items():
            if errors := self.item_errors(item):
                raise HoldoutError("; ".join(errors))
            found += [item.obligation(variant) for variant in VARIANTS]
        return found

    def public_dates(self) -> dict[str, date]:
        return {entry["id"]: entry["public"] for entry in self.entries}

    # -- checks that need the sources ----------------------------------------

    def item_errors(self, item: Item) -> list[str]:
        entry, lemma = item.entry, item.lemma
        label, errors = entry["id"], []
        if sha256(squash(lemma.statement)) != entry["statement_sha256"]:
            errors.append(f"{label}: the statement differs from the one that was registered")
        if lemma.difficulty != entry["difficulty"]:
            errors.append(f"{label}: difficulty is {lemma.difficulty}, not {entry['difficulty']}")
        # Earlier held-out lemmas may be used, as they were by the authors, but not this one.
        visible = [*extract_premises(entry["theory"], lemma.prefix, "", entry["session"]), *item.context]
        said, wanted = proposition(lemma.statement), shape(lemma.statement)
        for fact in visible:
            if (said and said in squash(fact.statement)) or (wanted and shape(fact.statement) == wanted):
                errors.append(f"{label}: {fact.qualified_theory}.{fact.name} states the same thing")
        old = {entry["name"], *entry.get("declared", ())}
        old |= {fact.name for fact in replaceable(lemma.prefix, entry.get("keep", ()))}
        form = item.renamed
        for name in sorted(old & words("\n".join((form.prefix, form.statement, form.proof)))):
            errors.append(f"{label}: the renamed form still contains {name}")
        return errors

    def baseline_errors(self, trees: Iterable[Path]) -> list[str]:
        """Held-out lemmas that older sources already state.

        A lemma is found by what it says, whatever its name, or by its name and
        theory, whatever it says: the older one may be an earlier version of it.
        """
        names = {(entry["theory"], entry["name"]): entry["id"] for entry in self.entries}
        shapes = {shape(item.lemma.statement): item.entry["id"] for item in self.items()}
        errors = []
        for tree in trees:
            files = sorted(tree.rglob("*.thy"))
            if not files:
                raise HoldoutError(f"no theories in the baseline {tree}")
            for path in files:
                raw = path.read_text(encoding="utf-8", errors="replace")
                for fact in extract_premises(path.stem, raw, str(path)):
                    if fact.kind not in _LEMMA_KINDS:
                        continue
                    same, namesake = shapes.get(shape(fact.statement)), names.get((fact.theory, fact.name))
                    if label := same or namesake:
                        why = "states the same thing" if same else "has the same name and theory"
                        errors.append(f"{label}: {fact.name} at {path}:{fact.line} {why}")
        return errors


def _repository_text() -> list[Path]:
    """The project's theories and the other benchmarks, which prompts are built from."""
    benchmarks = SUITE.parent
    others = [path for path in benchmarks.glob("*.toml") if path not in (SUITE, HOLDOUT)]
    return [*sorted(PROJECT_DIR.rglob("*.thy")), *others, *sorted((benchmarks.parent / "retrieval").glob("*.toml"))]


def write_session(suite: Suite, directory: Path) -> int:
    """Write every obligation with its authors' proof, and a ROOT, to be checked by ``isabelle build``."""
    directory.mkdir(parents=True, exist_ok=True)
    theories = []
    for item in suite.items():
        for variant, form in zip(VARIANTS, (item.lemma, item.renamed)):
            obligation = item.obligation(variant)
            text = f"{obligation.theory_prefix}\n\n{form.statement}\n  {form.proof}\n\nend\n"
            (directory / f"{obligation.theory}.thy").write_text(text, encoding="utf-8")
            theories.append(obligation.theory)
    listing = "".join(f"    {name}\n" for name in theories)
    parent = suite.meta["session"]
    (directory / "ROOT").write_text(f"session Holdout_Check = {parent} +\n  theories\n{listing}", encoding="utf-8")
    return len(theories)


def summarise(results: Iterable, public: dict[str, date], cutoff: date | None, score) -> dict:
    """``score`` for each form of the lemmas made public after ``cutoff``, and for the rest."""
    groups: dict[str, dict[str, list]] = {}
    for result in results:
        renamed = result.obligation_id.endswith(RENAMED_SUFFIX)
        published = public[result.obligation_id.removesuffix(RENAMED_SUFFIX)]
        when = "cutoff_unknown" if cutoff is None else "after_cutoff" if published > cutoff else "not_after_cutoff"
        groups.setdefault(when, {}).setdefault("renamed" if renamed else "original", []).append(result)
    return {
        "model_cutoff": cutoff.isoformat() if cutoff else None,
        **{when: {variant: score(found) for variant, found in forms.items()} for when, forms in groups.items()},
    }
