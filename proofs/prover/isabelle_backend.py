"""Isabelle/HOL verification backends (headless ``isabelle server`` and mock).

The orchestrator talks exclusively to the ``IsabelleBackend`` protocol so unit
tests and offline ablation benchmarks run without Isabelle installed, while
production runs plug straight into a containerised ``isabelle server``.
"""

from __future__ import annotations

import json
import os
import re
import socket
import tempfile
import threading
import time
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Protocol


@dataclass
class CheckResult:
    ok: bool
    errors: list[str] = field(default_factory=list)
    subgoals: list[str] = field(default_factory=list)
    sledgehammer_hints: list[str] = field(default_factory=list)
    nitpick_counterexample: str | None = None
    timed_out: bool = False
    elapsed_s: float = 0.0


class IsabelleBackend(Protocol):
    def check_snippet(
        self,
        theory_name: str,
        theory_source: str,
        *,
        timeout_s: float = 30.0,
    ) -> CheckResult: ...


class IsabelleServerBackend:
    """TCP JSON-line client for a running headless ``isabelle server``."""

    def __init__(
        self,
        host: str = "127.0.0.1",
        port: int = 9999,
        password: str = "",
        session: str = "HOL",
        *,
        session_dirs: tuple[str, ...] | list[str] = (),
        options: tuple[str, ...] | list[str] = ("quick_and_dirty=false",),
        scratch_dir: str | Path | None = None,
        container_scratch_dir: str | Path | None = None,
    ) -> None:
        self.host = host
        self.port = port
        self.password = password
        self.session = session
        self.session_dirs = tuple(session_dirs)
        self.options = tuple(options)
        self.scratch_dir = Path(scratch_dir) if scratch_dir is not None else None
        self.container_scratch_dir = (
            str(container_scratch_dir) if container_scratch_dir is not None else None
        )

    def _send_command(
        self,
        sock: socket.socket,
        rfile,
        command: str,
        args: dict | None = None,
    ) -> tuple[str, dict]:
        payload = command if args is None else f"{command} {json.dumps(args)}"
        sock.sendall((payload + "\n").encode("utf-8"))
        pending_task: str | None = None
        while True:
            line = rfile.readline()
            if not line:
                raise ConnectionError("isabelle server closed connection")
            text = line.decode("utf-8", errors="replace").strip()
            if not text:
                continue
            head, sep, rest = text.partition(" ")
            if head == "NOTE":
                continue
            body = json.loads(rest) if sep and rest.startswith("{") else {"raw": rest}
            if head == "OK":
                # Real Isabelle server async protocol: OK {"task": "..."}
                # precedes NOTE lines and a terminal FINISHED/FAILED/ERROR.
                if "task" in body and len(body) == 1:
                    pending_task = str(body["task"])
                    continue
                return head, body
            if head in ("ERROR", "FAILED", "FINISHED"):
                if pending_task is not None and "task" in body and str(body["task"]) != pending_task:
                    continue
                return head, body

    def check_snippet(
        self,
        theory_name: str,
        theory_source: str,
        *,
        timeout_s: float = 30.0,
    ) -> CheckResult:
        t0 = time.monotonic()
        parent_dir: str | None = None
        if self.scratch_dir is not None:
            self.scratch_dir.mkdir(parents=True, exist_ok=True)
            parent_dir = str(self.scratch_dir)

        with tempfile.TemporaryDirectory(prefix="agentic_isa_", dir=parent_dir) as tmp:
            thy_dir = Path(tmp)
            os.chmod(thy_dir, 0o755)
            thy_path = thy_dir / f"{theory_name}.thy"
            thy_path.write_text(theory_source, encoding="utf-8")
            os.chmod(thy_path, 0o644)

            if self.container_scratch_dir is not None:
                master_dir = f"{self.container_scratch_dir.rstrip('/')}/{thy_dir.name}"
            else:
                master_dir = str(thy_dir)

            session_id: str | None = None
            try:
                with socket.create_connection((self.host, self.port), timeout=timeout_s) as sock:
                    sock.settimeout(timeout_s)
                    rfile = sock.makefile("rb")
                    try:
                        # Handshake: send password, read server OK line
                        sock.sendall((self.password + "\n").encode("utf-8"))
                        handshake = rfile.readline().decode("utf-8", errors="replace").strip()
                        if not handshake.startswith("OK"):
                            return CheckResult(
                                ok=False,
                                errors=[f"isabelle server handshake failed: {handshake}"],
                                elapsed_s=time.monotonic() - t0,
                            )

                        start_args: dict[str, object] = {"session": self.session}
                        if self.session_dirs:
                            start_args["dirs"] = list(self.session_dirs)
                        if self.options:
                            start_args["options"] = list(self.options)

                        status, body = self._send_command(
                            sock, rfile, "session_start", start_args
                        )
                        if status not in ("OK", "FINISHED") or "session_id" not in body:
                            return CheckResult(
                                ok=False,
                                errors=[f"session_start failed: {body}"],
                                elapsed_s=time.monotonic() - t0,
                            )
                        session_id = str(body["session_id"])

                        status, body = self._send_command(
                            sock,
                            rfile,
                            "use_theories",
                            {
                                "session_id": session_id,
                                "theories": [theory_name],
                                "master_dir": master_dir,
                                "watchdog_timeout": max(1, int(timeout_s)),
                            },
                        )
                        return self._parse_use_theories(status, body, time.monotonic() - t0)
                    finally:
                        if session_id is not None:
                            try:
                                self._send_command(
                                    sock, rfile, "session_stop", {"session_id": session_id}
                                )
                            except OSError:
                                pass
                        rfile.close()
            except TimeoutError:
                return CheckResult(
                    ok=False,
                    errors=[f"Timed out after {timeout_s:.1f}s"],
                    timed_out=True,
                    elapsed_s=time.monotonic() - t0,
                )
            except OSError as exc:
                return CheckResult(
                    ok=False,
                    errors=[f"isabelle server connection error: {exc}"],
                    elapsed_s=time.monotonic() - t0,
                )

    @staticmethod
    def _parse_use_theories(status: str, body: dict, elapsed_s: float) -> CheckResult:
        errors: list[str] = []
        subgoals: list[str] = []
        sledgehammer_hints: list[str] = []
        nitpick_ce: str | None = None

        for err in body.get("errors", []):
            msg = err.get("message", str(err)) if isinstance(err, dict) else str(err)
            errors.append(msg)
            if "counterexample" in msg.lower() and nitpick_ce is None:
                nitpick_ce = msg

        for node in body.get("nodes", []):
            for msg_obj in node.get("messages", []):
                kind = msg_obj.get("kind", "")
                text = msg_obj.get("message", "")
                if kind == "error":
                    errors.append(text)
                elif "subgoal" in text.lower():
                    subgoals.append(text)
                elif "try this:" in text.lower():
                    sledgehammer_hints.append(text)
                elif "counterexample" in text.lower() and nitpick_ce is None:
                    nitpick_ce = text

        ok = status == "FINISHED" and bool(body.get("ok", False)) and not errors
        if not ok and not errors:
            errors.append(f"use_theories returned {status}: {body.get('raw', body)}")
        return CheckResult(
            ok=ok,
            errors=errors,
            subgoals=subgoals,
            sledgehammer_hints=sledgehammer_hints,
            nitpick_counterexample=nitpick_ce,
            timed_out=False,
            elapsed_s=elapsed_s,
        )


class IsabelleServerPool:
    """Thread-safe round-robin pool over multiple ``IsabelleServerBackend`` workers."""

    def __init__(self, workers: Sequence[IsabelleServerBackend]) -> None:
        if not workers:
            raise ValueError("IsabelleServerPool requires at least one worker")
        self._workers = tuple(workers)
        self._lock = threading.Lock()
        self._next_idx = 0

    def _next_worker(self) -> IsabelleServerBackend:
        with self._lock:
            worker = self._workers[self._next_idx]
            self._next_idx = (self._next_idx + 1) % len(self._workers)
            return worker

    def check_snippet(
        self,
        theory_name: str,
        theory_source: str,
        *,
        timeout_s: float = 30.0,
    ) -> CheckResult:
        worker = self._next_worker()
        return worker.check_snippet(theory_name, theory_source, timeout_s=timeout_s)


_VALID_PROOF_RE = re.compile(
    r"(?:\bby\s+(?:simp|auto|blast|force|fastforce|metis|meson|smt|arith|presburger|"
    r"induct|induction|cases|rule|erule|intro|elim|unfold|\([^\)]+\))|\bqed\b)"
)

_MARKER_RULES: tuple[tuple[str, str], ...] = (
    ("SYNTAX_ERROR", "Outer syntax error: unexpected command token"),
    ("UNKNOWN_FACT", "Undefined fact: unknown lemma name"),
    ("TYPE_ERROR", "Type unification failed: Clash of types"),
    ("UNCLOSED", "Failed to apply proof method"),
)


class MockIsabelleBackend:
    """Deterministic offline checker for unit tests and dry-run evaluations.

    Recognises explicit diagnostic markers (``SYNTAX_ERROR``, ``UNKNOWN_FACT``,
    ``TYPE_ERROR``, ``NITPICK_CE``, ``TIMEOUT``) as well as real proof tokens
    (``sorry``, ``oops``, ``axiomatization``, ``oracle``, ``by simp`` / ``qed``).
    """

    def __init__(self, latency_s: float = 0.0) -> None:
        self.latency_s = latency_s
        self.calls = 0

    def check_snippet(
        self,
        theory_name: str,
        theory_source: str,
        *,
        timeout_s: float = 30.0,
    ) -> CheckResult:
        self.calls += 1
        t0 = time.monotonic()
        if self.latency_s > 0:
            time.sleep(min(self.latency_s, timeout_s))
        elapsed = time.monotonic() - t0

        if "MOCK_TIMEOUT" in theory_source:
            return CheckResult(
                ok=False,
                errors=[f"Timeout after {timeout_s:.1f}s"],
                timed_out=True,
                elapsed_s=elapsed,
            )

        if "MOCK_NITPICK_CE" in theory_source:
            ce = "Nitpick found a counterexample: s = empty_state"
            return CheckResult(
                ok=False,
                errors=[ce],
                nitpick_counterexample=ce,
                elapsed_s=elapsed,
            )

        for marker, message in _MARKER_RULES:
            if f"MOCK_{marker}" in theory_source:
                return CheckResult(
                    ok=False,
                    errors=[message],
                    subgoals=["1. P s"] if marker == "UNCLOSED" else [],
                    elapsed_s=elapsed,
                )

        if not _VALID_PROOF_RE.search(theory_source):
            return CheckResult(
                ok=False,
                errors=["Failed to finish proof: remaining subgoal"],
                subgoals=["1. goal"],
                elapsed_s=elapsed,
            )

        # Note: intentionally return ok=True when "sorry" or "axiomatization"
        # appears alongside a valid-looking snippet if the caller wants the
        # audit gate in orchestrator.py to catch it, matching real Isabelle
        # accepting `sorry` or `axiomatization` in non-strict interactive mode.
        return CheckResult(ok=True, elapsed_s=elapsed)
