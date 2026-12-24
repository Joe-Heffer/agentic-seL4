"""Work out what each agent is doing from its activity log."""

from __future__ import annotations

import json
import os
import socket
import time
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

from .log import log_path

DEFAULT_SILENT_AFTER_S = 600.0

# States that need someone to look at the agent.
ATTENTION = ("died", "failed", "silent", "waiting", "unreadable")


@dataclass
class AgentStatus:
    id: str
    state: str = "unreadable"  # running | succeeded, or one of ATTENTION
    kind: str = ""
    task: str = ""
    model: str = ""
    host: str = ""
    branch: str = ""
    commit: str = ""
    started: float | None = None
    last_event: float | None = None
    message: str = ""
    done: int | None = None
    total: int | None = None
    attempts: int = 0
    attempts_ok: int = 0
    failures: dict[str, int] = field(default_factory=dict)
    needs_human: int = 0
    cost_usd: float = 0.0
    tokens: int = 0
    in_flight: list[dict] = field(default_factory=list)
    bad_lines: int = 0


def read_events(path: Path) -> tuple[list[dict], int]:
    """Return the events in a log and the number of lines that could not be read."""
    events: list[dict] = []
    bad = 0
    for line in path.read_bytes().splitlines():
        try:
            event = json.loads(line)
        except (ValueError, RecursionError):
            bad += 1
            continue
        if (
            isinstance(event, dict)
            and isinstance(event.get("event"), str)
            and _number(event.get("time")) is not None
        ):
            events.append(event)
        else:
            bad += 1
    return events, bad


def _number(value: object) -> float | None:
    """``value`` if it is an ordinary finite number, otherwise None."""
    if isinstance(value, (int, float)) and not isinstance(value, bool) and abs(value) < 1e11:
        return value
    return None


def _text(event: dict, key: str) -> str:
    value = event.get(key)
    return "" if value is None else str(value)


def _process_gone(host: str, pid: object) -> bool:
    """True only if the process ran on this machine and no longer exists."""
    if type(pid) is not int or not 0 < pid < 2**31 or host != socket.gethostname():
        return False
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return True
    except OSError:
        return False
    return False


def summarise(
    agent_id: str,
    events: list[dict],
    *,
    bad_lines: int = 0,
    now: float | None = None,
    silent_after_s: float = DEFAULT_SILENT_AFTER_S,
) -> AgentStatus:
    now = time.time() if now is None else now
    status = AgentStatus(id=agent_id, bad_lines=bad_lines)
    if not events:
        return status

    pid: object = None
    outcome = ""
    waiting = False
    failures: Counter[str] = Counter()
    in_flight: dict[str, dict] = {}
    status.started = events[0]["time"]
    for event in events:
        name = event["event"]
        status.last_event = event["time"]
        # Anything the agent does after asking for help means it has moved on.
        waiting = name == "needs_human"
        if event.get("message") is not None:
            status.message = _text(event, "message")
        if name == "started":
            pid = event.get("pid")
            for key in ("kind", "task", "model", "host", "branch", "commit"):
                setattr(status, key, _text(event, key))
        elif name == "progress":
            for key in ("done", "total"):
                value = _number(event.get(key))
                if value is not None:
                    setattr(status, key, int(value))
        elif name == "needs_human":
            status.needs_human += 1
        elif name == "attempt_started":
            in_flight[_text(event, "attempt")] = event
        elif name == "attempt_finished":
            in_flight.pop(_text(event, "attempt"), None)
            status.attempts += 1
            if event.get("ok") is True:
                status.attempts_ok += 1
            else:
                failures[_text(event, "failure") or "other"] += 1
            status.cost_usd += _number(event.get("cost_usd")) or 0.0
            status.tokens += int(_number(event.get("tokens")) or 0)
        elif name == "finished":
            outcome = "succeeded" if event.get("outcome") == "succeeded" else "failed"

    status.failures = dict(failures.most_common())
    if outcome:
        status.state = outcome
    elif _process_gone(status.host, pid):
        status.state = "died"
    elif waiting:
        status.state = "waiting"
    elif now - status.last_event > silent_after_s:
        status.state = "silent"
    else:
        status.state = "running"
    if status.state in ("running", "silent"):
        status.in_flight = list(in_flight.values())
    return status


def load_status(directory: Path, agent_id: str, **options) -> AgentStatus:
    events, bad = read_events(log_path(directory, agent_id))
    return summarise(agent_id, events, bad_lines=bad, **options)


def load_all(directory: Path, **options) -> list[AgentStatus]:
    """Status of every agent in a log directory, most recently active first."""
    found = []
    for path in directory.glob("*.jsonl"):
        try:
            events, bad = read_events(path)
        except OSError:
            events, bad = [], 0
        found.append(summarise(path.stem, events, bad_lines=bad, **options))
    return sorted(found, key=lambda s: s.last_event or 0.0, reverse=True)
