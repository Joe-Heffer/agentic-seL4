"""Check a theory again and again while its proofs are being written.

This backs ``python3 -m proofs.prover watch``. ``check`` reads every project theory
that a snippet imports on each run. Here each import is a session of its own with a
saved heap, so only the theory being edited is checked. The sessions form a chain,
and Isabelle rebuilds an import only if it, or one before it in the chain, changed.

The Isabelle server reports errors and goals while another command is stuck, but does
not say which command that is. ``isabelle build`` says which, but hides all errors.
So the server does the checking, and a build runs only to find a stuck command.
"""

from __future__ import annotations

import contextlib
import hashlib
import re
import subprocess
import threading
import time
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

from .check import SKELETON_DIR, THEORIES_DIR, Snippet, _masked, import_names, load_snippet, qualify_imports
from .server import CHECK_OPTIONS, CheckServer

SESSION_PREFIX = "Watch_"
IMPORT_TIMEOUT_S = 1200
MAX_ERROR_LINES = 20

# Runs a command until it ends or standard input closes. Isabelle's Java process stops
# Poly/ML when it is asked to end, so it goes first. If the whole process group got the
# signal at once, a helper could die too early and leave a stuck Poly/ML running.
_STOPPABLE = """set -m
exec 3<&0
"$@" </dev/null &
pid=$!
(
    cat <&3
    kill -0 "$pid" || exit
    pkill -TERM -g "$pid" -x java && for _ in 1 2 3 4 5 6 7 8 9 10; do
        kill -0 "$pid" || exit
        sleep 1
    done
    kill -TERM -- "-$pid"
) >/dev/null 2>&1 &
wait "$pid"
"""
_RUNNING_RE = re.compile(r'command "([^"]+)" running for ([\d.]+)s \(line (\d+) of theory "([^"]+)"\)')


@dataclass
class Plan:
    """The theory to check, and the sessions that hold what it imports."""

    snippet: Snippet
    imports: list[str]  # in the order they are built
    sessions: list[str]
    session_dirs: list[str]
    target_session: str
    target_dir: str
    unproved: list[str]  # imports with a `sorry` or `oops`

    @property
    def parent(self) -> str:
        return self.sessions[-1] if self.sessions else "HOL"


def _in_order(snippet: Snippet) -> list[str]:
    """The project theories that a snippet imports, each after its own imports."""
    order: list[str] = []
    visited: set[str] = set()

    def visit(source: str) -> None:
        for name in import_names(source):
            if name in snippet.dependencies and name not in visited:
                visited.add(name)
                visit(snippet.dependencies[name])
                order.append(name)

    visit(snippet.source)
    return order


def _unfinished(source: str) -> bool:
    return re.search(r"\b(?:sorry|oops)\b", _masked(source)) is not None


def _write_session(folder: Path, session: str, parent: str, theory: str, source: str) -> None:
    folder.mkdir(parents=True, exist_ok=True)
    folder.chmod(0o755)
    # Only where a `sorry` needs it: it also lets Isabelle's own commands skip proofs,
    # and the oracle check in Agentic_Checks.thy rejects the result.
    dirty = ", quick_and_dirty" if _unfinished(source) else ""
    root = (
        f"session {session} = {parent} +\n"
        f"  options [timeout = {IMPORT_TIMEOUT_S}{dirty}]\n"
        f"  theories {theory}\n"
    )
    for name, text in (("ROOT", root), (f"{theory}.thy", source)):
        path = folder / name
        if not path.is_file() or path.read_text(encoding="utf-8") != text:
            path.write_text(text, encoding="utf-8")
            path.chmod(0o644)


def make_plan(path: Path, work_dir: Path) -> Plan:
    """Write a session for each import of the theory at ``path``, and one for itself."""
    snippet = load_snippet(path.read_text(encoding="utf-8"), source_dir=path.resolve().parent)
    work_dir.mkdir(parents=True, exist_ok=True)
    work_dir.chmod(0o755)
    names = _in_order(snippet)
    session_of: dict[str, str] = {}
    dirs: list[str] = []
    parent = "HOL"
    key = str(work_dir.resolve())
    for theory in [*names, snippet.theory]:
        # The name covers what comes before, because a session has one parent.
        key = hashlib.sha256(f"{key}\0{theory}".encode()).hexdigest()
        session = f"{SESSION_PREFIX}{theory}_{key[:8]}"
        target = theory == snippet.theory
        source = qualify_imports(snippet.source if target else snippet.dependencies[theory], session_of)
        _write_session(work_dir / session, session, parent, theory, source)
        if target:
            snippet.source = source
            break
        dirs.append(str(work_dir / session))
        session_of[theory] = parent = session
    unproved = [n for n in names if _unfinished(snippet.dependencies[n])]
    snippet.dependencies = {}
    return Plan(snippet, names, list(session_of.values()), dirs, session, str(work_dir / session), unproved)


def find_stuck(
    command: Sequence[str], plan: Plan, *, limit_s: float, deadline_s: float
) -> list[tuple[int, str]]:
    """Build the theory until commands have run for ``limit_s``, and return their lines.

    ``command`` runs Isabelle, as given by ``CheckServer.isabelle_command``. The
    build stops when a command is found, when it ends or after ``deadline_s``.
    """
    options = [*CHECK_OPTIONS, f"build_progress_threshold={limit_s}", "build_progress_delay=1"]
    args = ["build", "-v", *(a for d in [*plan.session_dirs, plan.target_dir] for a in ("-d", d))]
    args += [a for option in options for a in ("-o", option)]
    prefix, isabelle = command[:-1], command[-1]
    proc = subprocess.Popen(
        [*prefix, "bash", "-c", _STOPPABLE, "_", isabelle, *args, plan.target_session],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    found: dict[int, str] = {}
    stop = threading.Event()
    timer: threading.Timer | None = None

    def stop_build() -> None:
        stop.wait(deadline_s)
        with contextlib.suppress(OSError):
            proc.stdin.close()

    stopper = threading.Thread(target=stop_build, daemon=True)
    stopper.start()
    try:
        for line in proc.stdout:
            m = _RUNNING_RE.search(line)
            if m is None or m.group(4) != f"{plan.target_session}.{plan.snippet.theory}":
                continue
            if not found:  # others that are stuck are reported within a second or so
                timer = threading.Timer(1.5, stop.set)
                timer.daemon = True
                timer.start()
            found[int(m.group(3))] = m.group(1)
    finally:
        if timer is not None:
            timer.cancel()
        stop.set()
        stopper.join()
        proc.wait()
        proc.stdout.close()
    return sorted(found.items())


def broken_import(command: Sequence[str], plan: Plan) -> str | None:
    """Describe the first import whose last build failed, or None if there is none."""
    for name, session in zip(plan.imports, plan.sessions, strict=True):
        log = subprocess.run(
            [*command, "build_log", "-H", "Error", session], capture_output=True, text=True, check=False
        ).stdout
        errors = [line.removeprefix("***").strip() for line in log.splitlines() if line.startswith("***")]
        if errors:
            shown = [re.sub(r' of "[^"]*/([\w\']+\.thy)"', r" of \1", e) for e in errors[:MAX_ERROR_LINES]]
            return "\n  ".join([f"the import {name} does not build, so watch that first:", *shown])
    return None


def source_files(path: Path, plan: Plan | None) -> list[Path]:
    """The files that a check read, in any directory that could supply an import."""
    names = plan.imports if plan else []
    folders = (path.resolve().parent, THEORIES_DIR, SKELETON_DIR)
    return [path, *(folder / f"{name}.thy" for name in names for folder in folders)]


def snapshot(files: Sequence[Path]) -> dict[Path, tuple[int, int] | None]:
    state: dict[Path, tuple[int, int] | None] = {}
    for file in files:
        try:
            stat = file.stat()
            state[file] = (stat.st_mtime_ns, stat.st_size)
        except OSError:
            state[file] = None
    return state


def wait_for_change(before: dict[Path, tuple[int, int] | None], *, poll_s: float = 0.5) -> None:
    """Return once a file in ``before`` differs, and has stopped changing."""
    files = list(before)
    while (now := snapshot(files)) == before:
        time.sleep(poll_s)
    while True:
        time.sleep(0.2)
        later = snapshot(files)
        if later == now:
            return
        now = later


def make_server(plan: Plan, *, start_timeout_s: float, **kwargs) -> CheckServer:
    return CheckServer(
        session=plan.parent, session_dirs=plan.session_dirs, start_timeout_s=start_timeout_s, **kwargs
    )
