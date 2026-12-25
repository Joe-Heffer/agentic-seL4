"""Append-only activity log: one JSON Lines file per agent.

Each agent writes only its own file, so any number can run at once without
locking each other out. An agent is one process or session: a prover run is a
single agent, and its parallel proof attempts are events in its log.
"""

from __future__ import annotations

import json
import os
import re
import secrets
import socket
import subprocess
import sys
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MAX_TEXT = 500

_ID_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,99}")


def _git(*args: str) -> str | None:
    try:
        out = subprocess.run(
            ["git", "-C", str(ROOT), *args],
            capture_output=True, text=True, check=True, timeout=10,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    return out.stdout.strip() or None


def default_directory() -> Path:
    """``$AGENTLOG_DIR``, or ``workspace/agents`` in the main checkout.

    Git worktrees share the main checkout's directory, so agents working in
    separate worktrees appear together.
    """
    configured = os.environ.get("AGENTLOG_DIR")
    if configured:
        return Path(configured)
    common = _git("rev-parse", "--path-format=absolute", "--git-common-dir")
    main = Path(common).parent if common and Path(common).name == ".git" else ROOT
    return main / "workspace" / "agents"


def log_path(directory: Path, agent_id: str) -> Path:
    if not _ID_RE.fullmatch(agent_id):
        raise ValueError(f"invalid agent id: {agent_id!r}")
    return directory / f"{agent_id}.jsonl"


def _shorten(value: object) -> object:
    if isinstance(value, str) and len(value) > MAX_TEXT:
        return value[:MAX_TEXT] + "..."
    return value


class AgentLog:
    """Writer for one agent's log. Safe to share between threads.

    A failed write prints one warning and does not raise, so a full disk stops
    the logging and not the agent's work.
    """

    def __init__(self, directory: Path, agent_id: str) -> None:
        self.agent_id = agent_id
        self.path = log_path(directory, agent_id)
        self._lock = threading.Lock()
        self._warned = False

    @classmethod
    def start(
        cls,
        *,
        kind: str,
        task: str,
        model: str | None = None,
        pid: int | None = None,
        directory: Path | None = None,
    ) -> AgentLog:
        """Register a new agent. Pass ``pid`` only if that process lives as long as the agent."""
        stamp = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
        agent_id = f"{kind}-{stamp}-{secrets.token_hex(3)}"
        log = cls(directory or default_directory(), agent_id)
        log.emit(
            "started",
            kind=kind,
            task=task,
            model=model,
            host=socket.gethostname(),
            pid=pid,
            branch=_git("rev-parse", "--abbrev-ref", "HEAD"),
            commit=_git("rev-parse", "--short", "HEAD"),
        )
        return log

    @classmethod
    def open(cls, agent_id: str, directory: Path | None = None) -> AgentLog:
        """Continue the log of an agent that has already started."""
        log = cls(directory or default_directory(), agent_id)
        if not log.path.is_file():
            raise ValueError(f"unknown agent: {agent_id}")
        return log

    def emit(self, event: str, **fields: object) -> bool:
        """Append one event and return whether it was written."""
        record = {"time": time.time(), "event": event}
        record.update((k, _shorten(v)) for k, v in fields.items() if v is not None)
        line = (json.dumps(record) + "\n").encode("utf-8")
        with self._lock:
            try:
                self.path.parent.mkdir(parents=True, exist_ok=True)
                with open(self.path, "ab", buffering=0) as handle:
                    handle.write(line)
            except OSError as exc:
                if not self._warned:
                    print(f"warning: agent activity is not being logged: {exc}", file=sys.stderr)
                    self._warned = True
                return False
        return True

    def __enter__(self) -> AgentLog:
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        if exc_type is None:
            self.emit("finished", outcome="succeeded")
        else:
            detail = f"{exc_type.__name__}: {exc}" if str(exc) else exc_type.__name__
            self.emit("finished", outcome="failed", message=detail)
