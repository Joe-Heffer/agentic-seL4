"""Premise index over the project's theories, l4v and the AFP.

``scripts/fetch-proof-sources.sh`` downloads the sources and ``library.toml``
chooses the sessions. The extracted facts are cached on disk under a key that
covers the pinned versions, the choice of sessions, the held-out facts and the
extraction and
indexing code, so a change to any of them rebuilds the index.
"""

from __future__ import annotations

import gzip
import hashlib
import json
import os
import re
import tomllib
from collections.abc import Iterable
from dataclasses import astuple, dataclass, field
from pathlib import Path

from .extraction import Premise, extract_premises, mask_source
from .retrieval import PremiseIndex, TermCounts

ROOT = Path(__file__).resolve().parent.parent.parent
CONFIG = Path(__file__).resolve().parent / "library.toml"
DOCKERFILE = ROOT / "proofs" / "docker" / "Dockerfile"
HOLDOUT = ROOT / "benchmarks" / "proving" / "holdout.toml"
SOURCES_DIR = ROOT / "workspace" / "proof-sources"
PROJECT_DIR = ROOT / "proofs" / "theories"
PROJECT_SESSION = "Agentic_seL4"
DEFAULT_IMPORTS = ("Agentic_Invariants",)

_PINS = {"l4v": "L4V_COMMIT", "afp": "AFP_VERSION"}
_ROOT_TOKEN_RE = re.compile(r'"[^"]*"|\\<open>.*?\\<close>|‹[^›]*›|[()\[\]=+,]|[^\s()\[\]=+,"]+', re.DOTALL)
_ROOT_SECTIONS = frozenset(
    {"description", "options", "sessions", "directories", "theories", "document_theories",
     "document_files", "export_files", "export_classpath"}
)  # fmt: skip
_HEADER_RE = re.compile(r"\btheory\b.*?\bimports\b(?P<imports>.*?)\b(?:keywords|abbrevs|begin)\b", re.DOTALL)
_IMPORT_RE = re.compile(r'"([^"]+)"|([^\s"]+)')


class LibraryError(ValueError):
    """The sources, configuration or held-out list cannot be used."""


# ---------------------------------------------------------------------------
# Sessions and the theories they load
# ---------------------------------------------------------------------------


@dataclass
class Session:
    name: str
    parent: str
    directory: Path
    directories: list[Path] = field(default_factory=list)
    roots: list[str] = field(default_factory=list)
    files: dict[str, Path] = field(default_factory=dict)  # theory name -> file

    def load_files(self) -> None:
        for directory in (self.directory, *self.directories):
            if directory.is_dir():
                for path in sorted(directory.glob("*.thy")):
                    self.files.setdefault(path.stem, path)


def parse_root(path: Path, arch: str) -> list[Session]:
    """Read the sessions in a ``ROOT`` file."""
    clean, _ = mask_source(path.read_text(encoding="utf-8"))
    tokens = _ROOT_TOKEN_RE.findall(clean.replace("$L4V_ARCH", arch))
    sessions: list[Session] = []
    section = ""
    depth = 0
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        i += 1
        if tok in "([":
            depth += 1
        elif tok in ")]":
            depth -= 1
        elif depth:
            continue
        elif tok == "session":
            name, directory, before_plus = tokens[i].strip('"'), path.parent, []
            i += 1
            while i < len(tokens) and tokens[i] != "=":
                if tokens[i] == "in":
                    directory = path.parent / tokens[i + 1].strip('"')
                i += 1
            i += 1
            # "= Parent + ..."; a session without "+" has no parent (only Pure).
            if i + 1 < len(tokens) and tokens[i + 1] == "+":
                before_plus = [tokens[i].strip('"')]
                i += 2
            sessions.append(Session(name, before_plus[0] if before_plus else "", directory))
            section = ""
        elif tok in _ROOT_SECTIONS:
            section = tok
        elif sessions and section == "directories":
            sessions[-1].directories.append(sessions[-1].directory / tok.strip('"'))
        elif sessions and section == "theories":
            sessions[-1].roots.append(tok.strip('"'))
    return sessions


def find_sessions(base: Path, arch: str) -> dict[str, Session]:
    """All sessions under ``base``, following its ``ROOTS`` files."""
    found: dict[str, Session] = {}
    queue, seen = [base], set()
    while queue:
        directory = queue.pop(0)
        if directory in seen:
            continue
        seen.add(directory)
        if (directory / "ROOT").is_file():
            for session in parse_root(directory / "ROOT", arch):
                found.setdefault(session.name, session)
        if (directory / "ROOTS").is_file():
            for line in (directory / "ROOTS").read_text(encoding="utf-8").splitlines():
                if (entry := line.strip()) and not entry.startswith("#"):
                    queue.append(directory / entry)
    return found


class TheoryGraph:
    """Which theories each theory imports, by qualified name."""

    def __init__(self, sessions: dict[str, Session]) -> None:
        self.sessions = sessions
        self.imports: dict[str, list[str]] = {}
        for session in sessions.values():
            session.load_files()

    def resolve(self, name: str, session: str) -> str:
        """Qualify an import. A name outside the known sessions is returned as it is."""
        head, _, tail = name.rpartition(".")
        if head in self.sessions and tail in self.sessions[head].files:
            return name
        base = name.rsplit("/", 1)[-1]
        if session in self.sessions and base in self.sessions[session].files:
            return f"{session}.{base}"
        return name

    def path(self, theory: str) -> Path | None:
        session, _, name = theory.rpartition(".")
        return self.sessions[session].files.get(name) if session in self.sessions else None

    def _read(self, theory: str) -> list[str]:
        if theory not in self.imports:
            path = self.path(theory)
            if path is None:
                return []
            clean, _ = mask_source(path.read_text(encoding="utf-8"))
            m = _HEADER_RE.search(clean)
            names = [a or b for a, b in _IMPORT_RE.findall(m.group("imports"))] if m else []
            self.imports[theory] = [self.resolve(n, theory.rpartition(".")[0]) for n in names]
        return self.imports[theory]

    def closure(self, theories: Iterable[str]) -> set[str]:
        seen: set[str] = set()
        queue = list(theories)
        while queue:
            theory = queue.pop()
            if theory not in seen:
                seen.add(theory)
                queue.extend(self._read(theory))
        return seen

    def loaded_by(self, session: str) -> set[str]:
        """Every theory in the session's image, including its ancestors'."""
        loaded: set[str] = set()
        while session in self.sessions:
            entry = self.sessions[session]
            loaded |= self.closure(self.resolve(t, session) for t in entry.roots)
            session = entry.parent
        return loaded


# ---------------------------------------------------------------------------
# Held-out facts
# ---------------------------------------------------------------------------


def load_holdout(path: Path = HOLDOUT) -> list[dict[str, str]]:
    entries = tomllib.loads(path.read_text(encoding="utf-8")).get("holdout", [])
    for entry in entries:
        if not entry.get("session") or set(entry) - {"session", "theory", "name"}:
            raise LibraryError(f"{path.name}: an entry needs a session, and may have a theory and name: {entry}")
        if "name" in entry and "theory" not in entry:
            raise LibraryError(f"{path.name}: an entry with a name also needs a theory: {entry}")
    return entries


def _proposition(premise: Premise) -> str:
    """The statement without its name and attributes, for finding copies."""
    m = re.search(r'"|\\<open>|‹', premise.statement)
    return " ".join(premise.statement[m.start() :].split()) if m else ""


def exclude_holdout(
    premises: list[Premise], holdout: list[dict[str, str]], indexed_sessions: set[str]
) -> list[Premise]:
    """Drop held-out facts, copies of them, and ``lemmas`` that refer to them.

    Copies matter because l4v states some lemmas once per architecture or in
    more than one session.
    """
    held: list[Premise] = []
    for entry in holdout:
        matched = [
            p
            for p in premises
            if p.session == entry["session"]
            and entry.get("theory", p.theory) == p.theory
            and entry.get("name", p.name) == p.name
        ]
        if not matched and entry["session"] in indexed_sessions:
            raise LibraryError(f"held-out entry matches no fact: {entry}")
        held += matched
    if not held:
        return premises
    dropped = set(held)
    names = {p.name for p in held if p.kind not in ("locale", "class")}
    propositions = {_proposition(p) for p in held} - {""}

    def keep(p: Premise) -> bool:
        # A locale's text can contain the proposition among its assumptions.
        text = " ".join(p.statement.split())
        if p in dropped or any(prop in text for prop in propositions):
            return False
        return p.kind != "lemmas" or names.isdisjoint(re.findall(r"[\w']+", p.statement))

    return [p for p in premises if keep(p)]


# ---------------------------------------------------------------------------
# Building, caching and searching
# ---------------------------------------------------------------------------


@dataclass
class Availability:
    """Whether a proof can use a fact, and what to add if it cannot."""

    status: str  # "imported", "in-session" or "other-session"
    needs_import: str = ""
    needs_session: str = ""

    def describe(self) -> str:
        if self.status == "imported":
            return "available"
        if self.status == "in-session":
            return f"needs import {self.needs_import}"
        return f"needs import {self.needs_import} and session {self.needs_session}"


class Library:
    """The searchable facts and the theory graph they come from."""

    def __init__(
        self,
        premises: list[Premise],
        graph: TheoryGraph,
        missing: tuple[str, ...] = (),
        saved: TermCounts | None = None,
    ) -> None:
        self.index = PremiseIndex(premises, saved=saved)
        self.graph = graph
        self.missing = missing  # sources that have not been downloaded

    def availability(self, session: str = PROJECT_SESSION, imports: Iterable[str] = DEFAULT_IMPORTS):
        """Return a function giving the ``Availability`` of a fact in this context."""
        if session not in self.graph.sessions:
            raise LibraryError(f"unknown session: {session}")
        qualified = [self.graph.resolve(name, session) for name in imports]
        if unknown := [q for q in qualified if self.graph.path(q) is None and q != "Main"]:
            raise LibraryError(f"unknown theory: {', '.join(unknown)}")
        imported = self.graph.closure(qualified)
        in_session = self.graph.loaded_by(session)

        def check(premise: Premise) -> Availability:
            theory = premise.qualified_theory
            if theory in imported:
                return Availability("imported")
            if theory in in_session:
                return Availability("in-session", theory)
            return Availability("other-session", theory, premise.session)

        return check


def read_pins(dockerfile: Path = DOCKERFILE) -> dict[str, str]:
    text = dockerfile.read_text(encoding="utf-8")
    pins = {}
    for source, arg in _PINS.items():
        m = re.search(rf"^ARG {arg}=(\S+)$", text, re.MULTILINE)
        if not m:
            raise LibraryError(f"{arg} is not set in {dockerfile}")
        pins[source] = m.group(1)
    return pins


def _source_dirs(entry: dict, path: Path) -> list[Path]:
    """The directories a source needs: each chosen AFP entry, or the whole of l4v."""
    return [path / "thys" / name for name in entry["entries"]] if "entries" in entry else [path]


def _cache_key(present: list[tuple[str, Path]], config: Path, holdout: Path) -> str:
    here = Path(__file__).resolve()
    digest = hashlib.sha256()
    for source, path in present:
        digest.update(f"{source}={path.name}\n".encode())
    for path in (config, holdout, here, here.with_name("extraction.py"), here.with_name("retrieval.py")):
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def _build(
    present: list[tuple[str, Path]], settings: dict, holdout: list[dict[str, str]], sources_dir: Path
) -> tuple[list[Premise], dict[str, Session], dict[str, list[str]]]:
    sessions: dict[str, Session] = {}
    entries = {entry["id"]: entry for entry in settings["source"]}
    for source, path in present:
        for directory in _source_dirs(entries[source], path):
            sessions |= find_sessions(directory, settings["arch"])
    wanted = [name for entry in settings["source"] if entry["id"] in dict(present) for name in entry["sessions"]]
    if absent := [name for name in wanted if name not in sessions]:
        raise LibraryError(f"sessions not found in the sources: {', '.join(absent)}")

    graph = TheoryGraph(sessions)
    premises: list[Premise] = []
    for name in wanted:
        for theory in sorted(graph.loaded_by(name)):
            path = graph.path(theory)
            if path is not None and theory.rpartition(".")[0] == name:
                file = os.path.relpath(path, sources_dir)
                premises += extract_premises(path.stem, path.read_text(encoding="utf-8"), file, name)
    premises = exclude_holdout(premises, holdout, set(wanted))

    # Keep only what is needed to answer questions about the indexed sessions.
    used = {theory.rpartition(".")[0] for theory in graph.imports} | set(wanted)
    for name in list(used):
        while name in sessions:
            used.add(name)
            name = sessions[name].parent
    return premises, {n: s for n, s in sessions.items() if n in used}, graph.imports


def load_library(
    *,
    sources_dir: Path = SOURCES_DIR,
    config: Path = CONFIG,
    dockerfile: Path = DOCKERFILE,
    holdout: Path = HOLDOUT,
    project_dir: Path = PROJECT_DIR,
    rebuild: bool = False,
) -> Library:
    """Load the index, building the l4v and AFP part if the cached copy is out of date.

    The project's own theories are read every time, since they change often.
    """
    settings = tomllib.loads(config.read_text(encoding="utf-8"))
    pins = read_pins(dockerfile)
    entries = load_holdout(holdout)
    paths = [(s["id"], sources_dir / f"{s['id']}-{pins[s['id']]}") for s in settings["source"]]
    complete = {s["id"] for s, (_, path) in zip(settings["source"], paths) if all(map(Path.is_dir, _source_dirs(s, path)))}
    present = [(source, path) for source, path in paths if source in complete]
    missing = tuple(source for source, _ in paths if source not in complete)

    premises: list[Premise] = []
    sessions: dict[str, Session] = {}
    imports: dict[str, list[str]] = {}
    counts: TermCounts | None = None
    if present:
        key = _cache_key(present, config, holdout)
        cache = sources_dir / "premise-index.json.gz"
        data = None if rebuild else _read_cache(cache, key)
        if data is None:
            premises, sessions, imports = _build(present, settings, entries, sources_dir)
            counts = TermCounts.of(premises)
            _write_cache(cache, key, premises, counts, sessions, imports, sources_dir)
        else:
            premises = [Premise(*row) for row in data["premises"]]
            counts = TermCounts(*data["counts"])
            imports = data["imports"]
            for name, (parent, roots, files) in data["sessions"].items():
                sessions[name] = Session(
                    name, parent, sources_dir, roots=roots, files={t: sources_dir / f for t, f in files.items()}
                )

    project = parse_root(project_dir / "ROOT", settings["arch"])
    graph = TheoryGraph({})
    for session in project:
        session.load_files()
        own: list[Premise] = []
        for name, path in session.files.items():
            file = os.path.relpath(path, ROOT) if path.is_relative_to(ROOT) else str(path)
            own += extract_premises(name, path.read_text(encoding="utf-8"), file, session.name)
        premises = exclude_holdout(own, entries, {session.name}) + premises
        sessions[session.name] = session
    graph.sessions, graph.imports = sessions, imports
    return Library(premises, graph, missing, counts)


def _read_cache(cache: Path, key: str) -> dict | None:
    try:
        with gzip.open(cache, "rt", encoding="utf-8") as handle:
            data = json.load(handle)
    except (OSError, EOFError, ValueError):
        return None
    return data if isinstance(data, dict) and data.get("key") == key else None


def _write_cache(
    cache: Path,
    key: str,
    premises: list[Premise],
    counts: TermCounts,
    sessions: dict[str, Session],
    imports: dict[str, list[str]],
    sources_dir: Path,
) -> None:
    data = {
        "key": key,
        "premises": [astuple(p) for p in premises],
        "counts": astuple(counts),
        "sessions": {
            s.name: (s.parent, s.roots, {t: os.path.relpath(f, sources_dir) for t, f in s.files.items()})
            for s in sessions.values()
        },
        "imports": imports,
    }
    partial = cache.with_name(f"{cache.name}.{os.getpid()}")
    with gzip.open(partial, "wt", encoding="utf-8", compresslevel=5) as handle:
        json.dump(data, handle)
    partial.replace(cache)


def evaluate_queries(library: Library, suite: Path, top_k: int = 8) -> dict:
    """Run known-item queries and report the share whose fact is in the top ``top_k``.

    Queries for a source that has not been downloaded are counted as skipped.
    """
    rows = []
    for item in tomllib.loads(suite.read_text(encoding="utf-8"))["query"]:
        session, theory, name = item["session"], item["theory"], item["name"]
        targets = [p for p in library.index.premises if (p.session, p.theory, p.name) == (session, theory, name)]
        rank = None
        if targets:
            found = library.index.search(item["text"], top_k=100)
            rank = next((i for i, p in enumerate(found, 1) if p in targets), None)
        elif item["source"] not in library.missing:
            raise LibraryError(f"query {item['id']}: no fact {session}.{theory}.{name} in the index")
        rows.append({"id": item["id"], "source": item["source"], "name": name, "rank": rank, "skipped": not targets})
    asked = [r for r in rows if not r["skipped"]]
    hits = sum(1 for r in asked if r["rank"] is not None and r["rank"] <= top_k)
    return {"top_k": top_k, "asked": len(asked), "hits": hits, "skipped": len(rows) - len(asked), "queries": rows}
