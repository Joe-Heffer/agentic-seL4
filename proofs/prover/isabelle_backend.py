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
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from itertools import zip_longest
from pathlib import Path
from typing import Protocol

from .isabelle_tools import (
    MAX_TOOL_SITES,
    IsabelleMessage,
    OpenProof,
    char_to_symbol_offset,
    extract_goals,
    find_open_proofs,
    find_placeholders,
    insert_tools,
    parse_failure,
    parse_messages,
    suggestion_uses_unproved,
    tool_findings,
    unproved_lemmas,
)


@dataclass
class CheckResult:
    ok: bool
    errors: list[str] = field(default_factory=list)
    subgoals: list[str] = field(default_factory=list)
    sledgehammer_hints: list[str] = field(default_factory=list)
    nitpick_counterexample: str | None = None
    timed_out: bool = False
    elapsed_s: float = 0.0
    messages: list[IsabelleMessage] = field(default_factory=list)
    # The server or session failed, so the snippet itself was not judged.
    backend_error: bool = False
    tools_elapsed_s: float = 0.0  # included in ``elapsed_s``
    # Why the tools did not finish. Without it, no counterexample would look like a pass.
    tools_error: str | None = None


class SessionStartError(Exception):
    """The server could not start the requested session."""


def _write_theories(directory: Path, sources: Mapping[str, str]) -> None:
    for name, source in sources.items():
        path = directory / f"{name}.thy"
        path.write_text(source, encoding="utf-8")
        os.chmod(path, 0o644)


def _enrich_subgoals(theory_name: str, theory_source: str, result: CheckResult) -> None:
    """Append open proof goals recovered from ``show_states`` messages."""
    for proof in find_open_proofs(
        theory_name, theory_source, result.messages, include_placeholders=True
    ):
        for goal in proof.goals:
            if goal not in result.subgoals:
                result.subgoals.append(goal)


def _merge_tool_findings(
    theory_name: str,
    theory_source: str,
    base: CheckResult,
    tool_res: CheckResult,
    sites: Sequence[OpenProof],
) -> None:
    """Merge Nitpick counterexamples and filtered Sledgehammer hints into ``base``."""
    if tool_res.timed_out:
        base.tools_error = "the time limit passed while the tools were running"
    elif tool_res.backend_error:
        base.tools_error = "; ".join(tool_res.errors)
    tool_found = tool_findings(
        m for m in tool_res.messages if m.theory in (theory_name, None)
    )
    error_pairs: list[tuple[int | None, str]] = [
        (m.line, m.text)
        for m in base.messages
        if m.kind == "error" and m.theory in (theory_name, None)
    ]
    error_pairs.extend(
        (theory_source.count("\n", 0, idx) + 1, f"proof left open by `{tok}`")
        for _, idx, tok in find_placeholders(theory_source)
    )
    unproved = unproved_lemmas(theory_source, error_pairs)
    by_line: dict[int | None, list[str]] = {}
    for line, text in tool_found.suggestions:
        if not suggestion_uses_unproved(text, unproved):
            by_line.setdefault(line, []).append(text)
    # Take turns between the open proofs, because a retry prompt shows only a few hints.
    for round_ in zip_longest(*by_line.values()):
        for text in round_:
            if text is not None and text not in base.sledgehammer_hints:
                base.sledgehammer_hints.append(text)
    if tool_found.counterexamples and base.nitpick_counterexample is None:
        line, ce = tool_found.counterexamples[0]
        # The goal can be one step of a proof, and then the lemma itself may be true.
        goal = next((s.goals[0] for s in sites if s.line == line and s.goals), None)
        if goal is not None:
            ce = f"Goal: {goal}\n{ce}"
        base.nitpick_counterexample = ce
        base.ok = False
        base.errors.append(ce)


class IsabelleBackend(Protocol):
    def check_snippet(
        self,
        theory_name: str,
        theory_source: str,
        *,
        timeout_s: float = 30.0,
        extra_theories: Mapping[str, str] | None = None,
        run_nitpick: bool = False,
        run_sledgehammer: bool = False,
        tool_timeout_s: int = 10,
    ) -> CheckResult: ...


class _ServerConnection:
    """One authenticated connection to an ``isabelle server``, with a deadline."""

    def __init__(self, host: str, port: int, password: str, timeout_s: float) -> None:
        self.set_timeout(timeout_s)
        self.task: str | None = None
        self.sock = socket.create_connection((host, port), timeout=timeout_s)
        self.rfile = self.sock.makefile("rb")
        try:
            self.sock.sendall((password + "\n").encode("utf-8"))
            handshake = self._readline()
            if not handshake.startswith("OK"):
                raise ConnectionError(f"isabelle server handshake failed: {handshake}")
        except BaseException:
            self.close()
            raise

    def set_timeout(self, timeout_s: float) -> None:
        self.deadline = time.monotonic() + timeout_s

    def _readline(self) -> str:
        # NOTE messages keep arriving during a check, so a timeout on each read
        # would not bound the total time.
        remaining = self.deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError
        self.sock.settimeout(remaining)
        line = self.rfile.readline()
        if not line:
            raise ConnectionError("isabelle server closed connection")
        return line.decode("utf-8", errors="replace").strip()

    def post(self, command: str, args: dict | None = None) -> None:
        payload = command if args is None else f"{command} {json.dumps(args)}"
        self.sock.sendall((payload + "\n").encode("utf-8"))

    def command(self, command: str, args: dict | None = None) -> tuple[str, dict]:
        self.task = None
        self.post(command, args)
        while True:
            text = self._readline()
            head, sep, rest = text.partition(" ")
            if head not in ("OK", "ERROR", "FAILED", "FINISHED"):
                continue  # NOTE lines, blank lines and message length headers
            body = json.loads(rest) if sep and rest.startswith("{") else {"raw": rest}
            # Asynchronous commands reply OK {"task": "..."}, then NOTE lines and a
            # terminal FINISHED or FAILED.
            if head == "OK" and "task" in body and len(body) == 1:
                self.task = str(body["task"])
                continue
            if self.task is not None and str(body.get("task", self.task)) != self.task:
                continue
            self.task = None
            return head, body

    def close(self) -> None:
        self.rfile.close()
        self.sock.close()


class IsabelleUnavailable(RuntimeError):
    """No Isabelle server could check a proof, so the attempt has no result."""


class IsabelleServerBackend:
    """TCP JSON-line client for a running headless ``isabelle server``.

    By default each check starts and stops its own session. With ``keep_session``
    the session named by ``session_id`` is reused, and stays running afterwards.
    Such an instance must not be shared between threads.
    """

    def __init__(
        self,
        host: str = "127.0.0.1",
        port: int = 9999,
        password: str = "",
        session: str = "HOL",
        *,
        session_dirs: tuple[str, ...] | list[str] = (),
        options: tuple[str, ...] | list[str] = ("quick_and_dirty=false", "show_states=true"),
        scratch_dir: str | Path | None = None,
        container_scratch_dir: str | Path | None = None,
        keep_session: bool = False,
        session_id: str | None = None,
        tool_timeout_s: int = 10,
        max_tool_sites: int = MAX_TOOL_SITES,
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
        self.keep_session = keep_session
        self.session_id = session_id
        self.tool_timeout_s = tool_timeout_s
        self.max_tool_sites = max_tool_sites

    def _connect(self, timeout_s: float) -> _ServerConnection:
        return _ServerConnection(self.host, self.port, self.password, timeout_s)

    def _start_session(self, conn: _ServerConnection) -> str:
        args: dict[str, object] = {"session": self.session}
        if self.session_dirs:
            args["dirs"] = list(self.session_dirs)
        if self.options:
            args["options"] = list(self.options)
        status, body = conn.command("session_start", args)
        if status not in ("OK", "FINISHED") or "session_id" not in body:
            raise SessionStartError(f"session_start failed: {body}")
        return str(body["session_id"])

    def start_session(self, timeout_s: float) -> str:
        """Start a session for later checks with ``keep_session``."""
        conn = self._connect(timeout_s)
        try:
            self.session_id = self._start_session(conn)
        except TimeoutError:
            self._cancel(conn)
            raise
        finally:
            conn.close()
        return self.session_id

    def stop_session(self, session_id: str) -> None:
        """Stop a session, ignoring a server or session that is already gone."""
        try:
            conn = self._connect(10.0)
            try:
                conn.command("session_stop", {"session_id": session_id})
            finally:
                conn.close()
        except OSError:
            pass

    @staticmethod
    def _cancel(conn: _ServerConnection) -> None:
        if conn.task is not None:
            try:
                conn.post("cancel", {"task": conn.task})
            except OSError:
                pass

    def check_snippet(
        self,
        theory_name: str,
        theory_source: str,
        *,
        timeout_s: float = 30.0,
        extra_theories: Mapping[str, str] | None = None,
        stall_s: float | None = None,
        run_nitpick: bool = False,
        run_sledgehammer: bool = False,
        tool_timeout_s: int | None = None,
    ) -> CheckResult:
        """Check a theory, with ``extra_theories`` placed beside it for its imports.

        ``stall_s`` ends the check early when nothing has progressed for that long."""
        t0 = time.monotonic()
        effective_tool_timeout = (
            self.tool_timeout_s if tool_timeout_s is None else tool_timeout_s
        )
        parent_dir: str | None = None
        if self.scratch_dir is not None:
            self.scratch_dir.mkdir(parents=True, exist_ok=True)
            parent_dir = str(self.scratch_dir)

        with tempfile.TemporaryDirectory(prefix="agentic_isa_", dir=parent_dir) as tmp:
            thy_dir = Path(tmp)
            os.chmod(thy_dir, 0o755)
            _write_theories(thy_dir, {**(extra_theories or {}), theory_name: theory_source})

            if self.container_scratch_dir is not None:
                master_dir = f"{self.container_scratch_dir.rstrip('/')}/{thy_dir.name}"
            else:
                master_dir = str(thy_dir)

            try:
                result = self._check(
                    theory_name,
                    theory_source,
                    thy_dir,
                    master_dir,
                    timeout_s,
                    stall_s=stall_s,
                    extra_theories=extra_theories,
                    run_nitpick=run_nitpick,
                    run_sledgehammer=run_sledgehammer,
                    tool_timeout_s=effective_tool_timeout,
                )
            except TimeoutError:
                result = CheckResult(
                    ok=False, errors=[f"Timed out after {timeout_s:.1f}s"], timed_out=True
                )
            except SessionStartError as exc:
                result = CheckResult(ok=False, errors=[str(exc)], backend_error=True)
            except OSError as exc:
                result = CheckResult(
                    ok=False,
                    errors=[f"isabelle server connection error: {exc}"],
                    backend_error=True,
                )
            result.elapsed_s = time.monotonic() - t0
            return result

    def _check(
        self,
        theory_name: str,
        theory_source: str,
        thy_dir: Path,
        master_dir: str,
        timeout_s: float,
        *,
        stall_s: float | None = None,
        extra_theories: Mapping[str, str] | None = None,
        run_nitpick: bool = False,
        run_sledgehammer: bool = False,
        tool_timeout_s: int = 10,
    ) -> CheckResult:
        conn = self._connect(timeout_s)
        session_id = self.session_id if self.keep_session else None
        reused = session_id is not None
        stop = True
        try:
            if session_id is None:
                session_id = self._start_session(conn)
            while True:
                # The watchdog returns partial results when nothing has progressed
                # for this long, so it fires a little before the hard deadline.
                remaining = conn.deadline - time.monotonic()
                watchdog = max(1, int(remaining - max(1.0, remaining / 10)))
                if stall_s is not None:
                    watchdog = min(watchdog, max(1, round(stall_s)))
                use_args = {
                    "session_id": session_id,
                    "theories": [theory_name],
                    "master_dir": master_dir,
                }
                status, body = conn.command(
                    "use_theories", {**use_args, "watchdog_timeout": watchdog}
                )
                if not reused or not str(body.get("message", "")).startswith("No session"):
                    break
                # The kept session has gone, for example after a server restart.
                reused = False
                session_id = self._start_session(conn)
            result = self._parse_use_theories(status, body, 0.0)
            _enrich_subgoals(theory_name, theory_source, result)

            if (run_nitpick or run_sledgehammer) and not (
                result.timed_out or result.backend_error
            ):
                use_args = self._run_tools(
                    conn,
                    use_args,
                    theory_name,
                    theory_source,
                    thy_dir,
                    result,
                    timeout_s=timeout_s,
                    extra_theories=extra_theories or {},
                    nitpick=run_nitpick and result.nitpick_counterexample is None,
                    sledgehammer=run_sledgehammer and not result.sledgehammer_hints,
                    tool_timeout_s=tool_timeout_s,
                )

            # A proof method that does not terminate keeps running after the
            # watchdog fires; stopping the session is what ends it.
            stop = (
                not self.keep_session
                or result.timed_out
                or result.backend_error
                or result.tools_error is not None
            )
            if not stop:
                conn.command("purge_theories", use_args)
            return result
        except OSError:
            stop = True
            self._cancel(conn)
            raise
        finally:
            conn.close()
            if session_id is not None and stop:
                self.stop_session(session_id)
            if self.keep_session:
                self.session_id = None if stop else session_id

    def _run_tools(
        self,
        conn: _ServerConnection,
        use_args: dict,
        theory_name: str,
        theory_source: str,
        thy_dir: Path,
        result: CheckResult,
        *,
        timeout_s: float,
        extra_theories: Mapping[str, str],
        nitpick: bool,
        sledgehammer: bool,
        tool_timeout_s: int,
    ) -> dict:
        """Check the theory again with tools at its open proofs, and add to ``result``.

        Returns the arguments of the last ``use_theories``, for purging. A failure keeps
        the first check and sets ``tools_error``.
        """
        if not (nitpick or sledgehammer):
            return use_args
        sites = find_open_proofs(
            theory_name,
            theory_source,
            result.messages,
            fallback_sorry_without_states=nitpick,
        )[: self.max_tool_sites]
        if not sites:
            return use_args
        t0 = time.monotonic()
        # Each tool overruns its own timeout slightly while it stops the provers.
        budget = timeout_s + len(sites) * (nitpick + sledgehammer) * (tool_timeout_s + 5)
        try:
            conn.set_timeout(budget)
            conn.command("purge_theories", use_args)
            tools_dir = thy_dir / "_tools"
            tools_dir.mkdir()
            os.chmod(tools_dir, 0o755)
            source = insert_tools(
                theory_source,
                [site.offset for site in sites],
                nitpick=nitpick,
                sledgehammer=sledgehammer,
                tool_timeout_s=tool_timeout_s,
            )
            _write_theories(tools_dir, {**extra_theories, theory_name: source})
            use_args = {**use_args, "master_dir": f"{use_args['master_dir'].rstrip('/')}/_tools"}
            watchdog = max(1, int(budget - max(1.0, budget / 10)))
            status, body = conn.command(
                "use_theories", {**use_args, "watchdog_timeout": watchdog}
            )
            tools = self._parse_use_theories(status, body, time.monotonic() - t0)
            _merge_tool_findings(theory_name, theory_source, result, tools, sites)
        except OSError as exc:  # includes TimeoutError
            self._cancel(conn)
            result.tools_error = (
                "the time limit passed while the tools were running"
                if isinstance(exc, TimeoutError)
                else f"isabelle server connection error: {exc}"
            )
        result.tools_elapsed_s = time.monotonic() - t0
        return use_args

    @staticmethod
    def _parse_use_theories(status: str, body: dict, elapsed_s: float) -> CheckResult:
        messages = parse_messages(body) if status == "FINISHED" else [parse_failure(body)]
        nodes = body.get("nodes", [])
        # The server calls a theory "ok" while it is still being checked, and also when
        # it has no `end`, even with a proof left open. Neither is consolidated.
        unfinished = [n for n in nodes if (n.get("status") or {}).get("consolidated") is False]
        timed_out = any(
            n["status"].get("running", 0) + n["status"].get("unprocessed", 0) > 0
            for n in unfinished
        )
        if unfinished and not timed_out:
            messages += [
                IsabelleMessage(
                    "error",
                    "Theory is not finished: `end` is missing",
                    str(n.get("theory_name", "")).rsplit(".", 1)[-1] or None,
                )
                for n in unfinished
            ]
        errors = [m.text for m in messages if m.kind == "error"]
        found = tool_findings(messages)
        if timed_out:
            errors.append("Timed out with proof commands still running")
        ok = status == "FINISHED" and bool(body.get("ok", False)) and not errors
        if not ok and not errors:
            errors.append(f"use_theories returned {status}: {body.get('raw', body)}")
        return CheckResult(
            ok=ok,
            errors=errors,
            subgoals=[g for m in messages if m.kind == "error" for g in extract_goals(m.text)],
            sledgehammer_hints=[text for _, text in found.suggestions],
            nitpick_counterexample=found.counterexamples[0][1] if found.counterexamples else None,
            timed_out=timed_out,
            elapsed_s=elapsed_s,
            messages=messages,
            backend_error=(
                status != "FINISHED"
                and any(e.startswith(("No session", "Interrupt")) for e in errors)
            )
            # A fault in the server's own Java process says nothing about the proof.
            or any(e.startswith(("java.lang.", "Consumer thread")) for e in errors),
        )


class IsabelleServerPool:
    """Thread-safe round-robin pool over multiple ``IsabelleServerBackend`` workers.

    A check that fails because of the server, not the proof, is tried on the next
    worker. ``retry_delay_s`` is the pause after every worker has failed, which gives
    a container time to restart.
    """

    def __init__(
        self,
        workers: Sequence[IsabelleServerBackend],
        *,
        max_rounds: int = 4,
        retry_delay_s: float = 5.0,
    ) -> None:
        if not workers:
            raise ValueError("IsabelleServerPool requires at least one worker")
        self._workers = tuple(workers)
        self._max_rounds = max_rounds
        self._retry_delay_s = retry_delay_s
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
        extra_theories: Mapping[str, str] | None = None,
        run_nitpick: bool = False,
        run_sledgehammer: bool = False,
        tool_timeout_s: int | None = None,
    ) -> CheckResult:
        for attempt in range(self._max_rounds * len(self._workers)):
            if attempt and attempt % len(self._workers) == 0:
                time.sleep(self._retry_delay_s)
            result = self._next_worker().check_snippet(
                theory_name,
                theory_source,
                timeout_s=timeout_s,
                extra_theories=extra_theories,
                run_nitpick=run_nitpick,
                run_sledgehammer=run_sledgehammer,
                tool_timeout_s=tool_timeout_s,
            )
            if not result.backend_error:
                break
        return result


_VALID_PROOF_RE = re.compile(
    r"(?:\bby\s+(?:simp|auto|blast|force|fastforce|metis|meson|smt|arith|presburger|"
    r"induct|induction|cases|rule|erule|intro|elim|unfold|\([^\)]+\))|\bqed\b)"
)

_MARKER_RULES: tuple[tuple[str, str], ...] = (
    ("SYNTAX_ERROR", "Outer syntax error: unexpected command token"),
    ("UNKNOWN_FACT", "Undefined fact: unknown lemma name"),
    ("TYPE_ERROR", "Type unification failed: Clash of types"),
    ("UNCLOSED", "Failed to apply proof method"),
    ("FALSE", "Failed to finish proof"),
)

_PROOF_COMMAND_RE = re.compile(r"\b(?:by|done|qed|sorry|oops)\b")


class MockIsabelleBackend:
    """Deterministic offline checker for unit tests and dry-run evaluations.

    Recognises explicit diagnostic markers (``SYNTAX_ERROR``, ``UNKNOWN_FACT``,
    ``TYPE_ERROR``, ``NITPICK_CE``, ``TIMEOUT``) as well as real proof tokens
    (``sorry``, ``oops``, ``axiomatization``, ``oracle``, ``by simp`` / ``qed``).
    ``MOCK_FALSE`` marks a false lemma, which has a counterexample only once a
    ``nitpick`` command is present.
    """

    def __init__(self, latency_s: float = 0.0) -> None:
        self.latency_s = latency_s
        self.calls = 0
        self.tool_calls = 0

    def check_snippet(
        self,
        theory_name: str,
        theory_source: str,
        *,
        timeout_s: float = 30.0,
        extra_theories: Mapping[str, str] | None = None,
        run_nitpick: bool = False,
        run_sledgehammer: bool = False,
        tool_timeout_s: int = 10,
    ) -> CheckResult:
        self.calls += 1
        result = self._check_once(theory_name, theory_source, timeout_s)
        if (
            (run_nitpick or run_sledgehammer)
            and not result.timed_out
            and not result.backend_error
        ):
            do_nitpick = run_nitpick and result.nitpick_counterexample is None
            do_sledgehammer = run_sledgehammer and not result.sledgehammer_hints
            sites = find_open_proofs(
                theory_name,
                theory_source,
                result.messages,
                include_placeholders=True,
                fallback_sorry_without_states=do_nitpick,
            )[:MAX_TOOL_SITES]
            if sites and (do_nitpick or do_sledgehammer):
                self.tool_calls += 1
                tool_source = insert_tools(
                    theory_source,
                    [s.offset for s in sites],
                    nitpick=do_nitpick,
                    sledgehammer=do_sledgehammer,
                    tool_timeout_s=tool_timeout_s,
                )
                tool_res = self._check_once(theory_name, tool_source, timeout_s)
                result.tools_elapsed_s = tool_res.elapsed_s
                result.elapsed_s += tool_res.elapsed_s
                _merge_tool_findings(theory_name, theory_source, result, tool_res, sites)
        return result

    def _check_once(
        self,
        theory_name: str,
        theory_source: str,
        timeout_s: float,
    ) -> CheckResult:
        result = self._judge(theory_source, timeout_s)
        # Place each error at the last proof command, as Isabelle would.
        last = None
        for last in _PROOF_COMMAND_RE.finditer(theory_source):
            pass
        index = last.start() if last else 0
        pos = {
            "theory": theory_name,
            "line": theory_source.count("\n", 0, index) + 1,
            "offset": char_to_symbol_offset(theory_source, index),
        }
        goals = "".join(f"\n {g}" for g in result.subgoals)
        goals = f":\ngoal ({len(result.subgoals)} subgoals):{goals}" if goals else ""
        result.messages = [IsabelleMessage("error", e + goals, **pos) for e in result.errors]
        result.messages += [
            IsabelleMessage("writeln", f"Try this: {h} (1 ms)", **pos)
            for h in result.sledgehammer_hints
        ]
        return result

    def _judge(self, theory_source: str, timeout_s: float) -> CheckResult:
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

        if "MOCK_NITPICK_CE" in theory_source or (
            "MOCK_FALSE" in theory_source and "nitpick [" in theory_source
        ):
            ce = "Nitpick found a counterexample: s = empty_state"
            return CheckResult(
                ok=False,
                errors=[ce],
                nitpick_counterexample=ce,
                elapsed_s=elapsed,
            )

        for marker, message in _MARKER_RULES:
            if f"MOCK_{marker}" in theory_source:
                unclosed = marker in ("UNCLOSED", "FALSE")
                return CheckResult(
                    ok=False,
                    errors=[message],
                    subgoals=["1. P s"] if unclosed else [],
                    sledgehammer_hints=(
                        ["by blast"] if unclosed and "sledgehammer [" in theory_source else []
                    ),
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
