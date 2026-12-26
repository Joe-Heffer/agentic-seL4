"""Orchestrator, SQLite telemetry store, audit gate and provenance emitter.

Coordinates an optional Sketcher pass followed by a parallel worker pool
(Best-of-N / strategy fan-out) gated by Isabelle checking and ``proofs/audit.py``
soundness checks, enforcing per-obligation attempt, cost and wall-clock budgets.
"""

from __future__ import annotations

import hashlib
import json
import re
import sqlite3
import sys
import tempfile
import threading
import time
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass, field, replace
from datetime import date
from pathlib import Path

from .failure_taxonomy import FailureCategory, classify_failure
from .isabelle_backend import CheckResult, IsabelleBackend, IsabelleUnavailable
from .llm_backend import LLMBackend, LLMCallError, LLMResponse
from .retrieval import PremiseIndex

TOOL_VERSION = "0.2.0"

# The session that holds the project's theories.
PROJECT_SESSION = "Agentic_seL4"

_PROOFS_DIR = Path(__file__).resolve().parent.parent
_ROOT = _PROOFS_DIR.parent
if str(_PROOFS_DIR) not in sys.path:
    sys.path.insert(0, str(_PROOFS_DIR))
if str(_ROOT) not in sys.path:
    sys.path.append(str(_ROOT))
import audit as proof_audit  # noqa: E402
from agentlog import AgentLog  # noqa: E402

DEFAULT_STRATEGIES: tuple[str, ...] = (
    "simp_auto",
    "blast_force",
    "induction",
    "sledgehammer_isar",
)

# How much of the theory before a statement to show in a prompt, counted from its end.
MAX_CONTEXT_CHARS = 8000

_TACTIC_TOKEN_RE = re.compile(
    r"\b(?:simp|auto|blast|force|fastforce|metis|meson|smt|arith|presburger|"
    r"induct|induction|cases|rule|erule|intro|elim|unfold|qed|have|obtain)\b"
)
_GOAL_BLOCK_RE = re.compile(r":?\s*\ngoal(?: \(\d+ subgoals?\))?:.*", re.DOTALL)
_LEADING_GOAL_NUM_RE = re.compile(r"^\s*\d+\.\s*")


@dataclass(frozen=True)
class Obligation:
    id: str
    name: str
    theory: str
    statement: str
    difficulty: str = "medium"
    theory_prefix: str = ""
    dynamic_policy: bool = False
    witness: str | None = None
    # The prefix comes from pinned, published sources, which may use ML and imports
    # that the audit forbids in this project. Only the statement and proof are audited.
    reviewed_prefix: bool = False
    # Facts to retrieve from for this obligation, in place of the run's own index.
    premises: PremiseIndex | None = field(default=None, compare=False, repr=False)


@dataclass(frozen=True)
class Budget:
    max_attempts: int = 8
    max_cost_usd: float = 0.50
    max_wall_s: float = 120.0
    check_timeout_s: float = 30.0
    tool_timeout_s: int = 10


@dataclass(frozen=True)
class OrchestratorConfig:
    name: str = "default"
    strategies: tuple[str, ...] = DEFAULT_STRATEGIES
    max_workers: int = 4
    use_retrieval: bool = True
    top_k_premises: int = 6
    use_sketcher: bool = True
    use_nitpick: bool = True
    use_sledgehammer: bool = True
    use_feedback: bool = True
    # Which of the run's models plays each role: "main" or "cheap".
    sketcher_model: str = "main"
    worker_model: str = "main"
    budget: Budget = field(default_factory=Budget)
    tool_version: str = TOOL_VERSION


@dataclass
class AttemptRecord:
    run_id: str
    obligation_id: str
    attempt_index: int
    role: str
    strategy: str
    model: str
    prompt_hash: str
    proof_text: str
    tactic_fingerprint: str
    ok: bool
    failure_category: str | None
    errors: list[str]
    nitpick_counterexample: str | None
    llm_elapsed_s: float
    check_elapsed_s: float
    prompt_tokens: int
    completion_tokens: int
    cost_usd: float
    used_retrieval: bool
    retrieved_premises: list[str]
    subgoals: list[str] = field(default_factory=list)
    sledgehammer_hints: list[str] = field(default_factory=list)


@dataclass
class ObligationResult:
    obligation_id: str
    name: str
    difficulty: str
    status: str  # "proved" | "needs_human"
    proof_text: str | None
    winning_model: str | None
    winning_strategy: str | None
    winning_prompt: str | None
    attempts: list[AttemptRecord]
    total_cost_usd: float
    total_wall_s: float
    sketch_valid: bool | None
    subgoals_total: int
    subgoals_closed: int
    escalation: dict | None = None


def tactic_fingerprint(proof_text: str) -> str:
    """Return a normalised fingerprint of the Isabelle tactics used in a proof."""
    tokens = _TACTIC_TOKEN_RE.findall(proof_text)
    if not tokens:
        return "none"
    return "+".join(dict.fromkeys(tokens))


def _prompt_hash(prompt: str) -> str:
    return hashlib.sha256(prompt.encode("utf-8")).hexdigest()[:16]


def _truncate(text: str, limit: int) -> str:
    if len(text) <= limit:
        return text
    return text[: max(0, limit - 3)].rstrip() + "..."


def format_retry_diagnostics(
    prior_attempts: Sequence[AttemptRecord],
    *,
    max_entries: int = 4,
) -> str | None:
    """Format recent failed attempts into deterministic retry-prompt diagnostics.

    The latest counterexample is kept even when newer attempts would push it out.
    """
    ordered = sorted((a for a in prior_attempts if not a.ok), key=lambda a: a.attempt_index)
    failed = ordered[-max_entries:]
    if not failed:
        return None
    refuted = [a for a in ordered if a.nitpick_counterexample]
    if refuted and refuted[-1] not in failed:
        failed[0] = refuted[-1]

    blocks: list[str] = []
    for a in failed:
        lines = [
            f"- Attempt {a.attempt_index} ({a.role}, strategy={a.strategy}, "
            f"failure={a.failure_category or 'unknown'}):"
        ]
        snippet = _truncate(" ".join(a.proof_text.strip().split()), 400)
        if snippet:
            lines.append(f"  Attempted proof: {snippet}")
        if a.errors:
            rendered_errors: list[str] = []
            # The counterexample has its own entry below.
            for err in [e for e in a.errors if e != a.nitpick_counterexample][:3]:
                cleaned = _GOAL_BLOCK_RE.sub("", err).strip() if a.subgoals else err.strip()
                cleaned = _truncate(cleaned or err.strip(), 300)
                if cleaned and cleaned not in rendered_errors:
                    rendered_errors.append(cleaned)
            if rendered_errors:
                lines.append("  Errors: " + " | ".join(rendered_errors))
        if a.subgoals:
            lines.append("  Remaining subgoals:")
            for idx, goal in enumerate(a.subgoals[:5], start=1):
                norm_goal = _truncate(_LEADING_GOAL_NUM_RE.sub("", goal).strip(), 300)
                lines.append(f"    {idx}. {norm_goal}")
        if a.nitpick_counterexample:
            lines.append(
                "  Nitpick counterexample: "
                + _truncate(a.nitpick_counterexample.strip(), 500)
            )
        if a.sledgehammer_hints:
            lines.append("  Sledgehammer hints:")
            for hint in a.sledgehammer_hints[:5]:
                lines.append(f"    - {hint}")
        blocks.append("\n".join(lines))
    return "\n\n".join(blocks)


def snippet_theory_name(obligation: Obligation) -> str:
    """Name of the theory that holds an attempt.

    Without a ``theory_prefix`` the attempt imports the obligation's theory, so it
    needs a name of its own.
    """
    if obligation.theory_prefix.strip():
        return obligation.theory
    return "Attempt_" + re.sub(r"\W", "_", obligation.id)


def assemble_theory(obligation: Obligation, proof_text: str) -> str:
    """Build a self-contained Isabelle theory snippet for verification & auditing."""
    prefix = obligation.theory_prefix.strip()
    if not prefix:
        prefix = (
            f"theory {snippet_theory_name(obligation)}\n"
            f"  imports {PROJECT_SESSION}.{obligation.theory}\nbegin"
        )
    body = proof_text.strip()
    return f"{prefix}\n\n{obligation.statement.strip()}\n  {body}\n\nend\n"


def _audited_source(obligation: Obligation, proof_text: str, theory_src: str) -> str:
    if not obligation.reviewed_prefix:
        return theory_src
    return assemble_theory(replace(obligation, theory_prefix=""), proof_text)


def _audit_theory_source(theory_name: str, theory_source: str) -> list[str]:
    """Run ``proofs/audit.py`` static checks on a candidate theory snippet."""
    errors: list[str] = []
    with tempfile.TemporaryDirectory(prefix="agentic_audit_") as tmp:
        thy_path = Path(tmp) / f"{theory_name}.thy"
        thy_path.write_text(theory_source, encoding="utf-8")
        sorries, axioms, _, ml_errors = proof_audit.scan_theory_full(
            thy_path, f"{theory_name}.thy", theories_root=Path(tmp)
        )
        for s in sorries:
            errors.append(f"audit: forbidden placeholder {s.token!r} at line {s.line}")
        for a in axioms:
            errors.append(f"audit: forbidden token {a.token!r} at line {a.line}")
        for err in ml_errors:
            errors.append(f"audit: {err}")
    return errors


def _toml_str(value: str) -> str:
    return json.dumps(value, ensure_ascii=False)


def write_provenance(
    path: Path,
    *,
    theorem: str,
    model: str,
    prompt: str,
    tool_version: str = TOOL_VERSION,
    recorded_date: date | None = None,
    cost_usd: float | None = None,
    human_minutes: float | None = None,
) -> Path:
    """Write a provenance TOML record validated by ``proofs/audit.py`` (AI5)."""
    d = recorded_date or date.today()
    lines = [
        f"theorem = {_toml_str(theorem)}",
        f"model = {_toml_str(model)}",
        f"prompt = {_toml_str(prompt)}",
        f"tool_version = {_toml_str(tool_version)}",
        f"date = {d.isoformat()}",
    ]
    if cost_usd is not None:
        lines.append(f"cost_usd = {cost_usd:.6f}")
    if human_minutes is not None:
        lines.append(f"human_minutes = {human_minutes:.2f}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


class RunStore:
    """Thread-safe SQLite store for runs, obligations, attempts and HITL logs."""

    def __init__(self, db_path: str | Path = ":memory:") -> None:
        self.db_path = str(db_path)
        if self.db_path != ":memory:":
            Path(self.db_path).parent.mkdir(parents=True, exist_ok=True)
        self._lock = threading.Lock()
        self._conn = sqlite3.connect(self.db_path, check_same_thread=False)
        self._init_schema()

    def _init_schema(self) -> None:
        with self._lock:
            self._conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS runs (
                    run_id TEXT PRIMARY KEY,
                    config_name TEXT NOT NULL,
                    config_json TEXT NOT NULL,
                    created_at REAL NOT NULL
                );
                CREATE TABLE IF NOT EXISTS obligations (
                    run_id TEXT NOT NULL,
                    obligation_id TEXT NOT NULL,
                    name TEXT NOT NULL,
                    difficulty TEXT NOT NULL,
                    status TEXT NOT NULL,
                    total_cost_usd REAL NOT NULL,
                    total_wall_s REAL NOT NULL,
                    winning_model TEXT,
                    winning_strategy TEXT,
                    sketch_valid INTEGER,
                    PRIMARY KEY (run_id, obligation_id)
                );
                CREATE TABLE IF NOT EXISTS attempts (
                    run_id TEXT NOT NULL,
                    obligation_id TEXT NOT NULL,
                    attempt_index INTEGER NOT NULL,
                    role TEXT NOT NULL,
                    strategy TEXT NOT NULL,
                    model TEXT NOT NULL,
                    prompt_hash TEXT NOT NULL,
                    tactic_fingerprint TEXT NOT NULL,
                    ok INTEGER NOT NULL,
                    failure_category TEXT,
                    errors_json TEXT NOT NULL,
                    nitpick_counterexample TEXT,
                    llm_elapsed_s REAL NOT NULL,
                    check_elapsed_s REAL NOT NULL,
                    prompt_tokens INTEGER NOT NULL,
                    completion_tokens INTEGER NOT NULL,
                    cost_usd REAL NOT NULL,
                    used_retrieval INTEGER NOT NULL,
                    retrieved_json TEXT NOT NULL,
                    proof_text TEXT NOT NULL,
                    subgoals_json TEXT NOT NULL DEFAULT '[]',
                    sledgehammer_hints_json TEXT NOT NULL DEFAULT '[]',
                    PRIMARY KEY (run_id, obligation_id, attempt_index)
                );
                CREATE TABLE IF NOT EXISTS human_interventions (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    run_id TEXT NOT NULL,
                    obligation_id TEXT NOT NULL,
                    intervention_type TEXT NOT NULL,
                    human_minutes REAL NOT NULL,
                    notes TEXT NOT NULL,
                    post_hint_closed INTEGER NOT NULL
                );
                """
            )
            cols = {
                row[1]
                for row in self._conn.execute("PRAGMA table_info(attempts)").fetchall()
            }
            for col in ("subgoals_json", "sledgehammer_hints_json"):
                if col not in cols:
                    self._conn.execute(
                        f"ALTER TABLE attempts ADD COLUMN {col} TEXT NOT NULL DEFAULT '[]'"
                    )
            self._conn.commit()

    def record_run(self, run_id: str, config: OrchestratorConfig) -> None:
        with self._lock:
            self._conn.execute(
                "INSERT OR REPLACE INTO runs (run_id, config_name, config_json, created_at) "
                "VALUES (?, ?, ?, ?)",
                (run_id, config.name, json.dumps(asdict(config)), time.time()),
            )
            self._conn.commit()

    def record_attempt(self, rec: AttemptRecord) -> None:
        with self._lock:
            self._conn.execute(
                "INSERT OR REPLACE INTO attempts ("
                "run_id, obligation_id, attempt_index, role, strategy, model, "
                "prompt_hash, tactic_fingerprint, ok, failure_category, errors_json, "
                "nitpick_counterexample, llm_elapsed_s, check_elapsed_s, prompt_tokens, "
                "completion_tokens, cost_usd, used_retrieval, retrieved_json, proof_text, "
                "subgoals_json, sledgehammer_hints_json"
                ") VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                (
                    rec.run_id,
                    rec.obligation_id,
                    rec.attempt_index,
                    rec.role,
                    rec.strategy,
                    rec.model,
                    rec.prompt_hash,
                    rec.tactic_fingerprint,
                    1 if rec.ok else 0,
                    rec.failure_category,
                    json.dumps(rec.errors),
                    rec.nitpick_counterexample,
                    rec.llm_elapsed_s,
                    rec.check_elapsed_s,
                    rec.prompt_tokens,
                    rec.completion_tokens,
                    rec.cost_usd,
                    1 if rec.used_retrieval else 0,
                    json.dumps(rec.retrieved_premises),
                    rec.proof_text,
                    json.dumps(rec.subgoals),
                    json.dumps(rec.sledgehammer_hints),
                ),
            )
            self._conn.commit()

    def record_obligation_result(self, run_id: str, res: ObligationResult) -> None:
        sketch_val = None if res.sketch_valid is None else (1 if res.sketch_valid else 0)
        with self._lock:
            self._conn.execute(
                "INSERT OR REPLACE INTO obligations VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                (
                    run_id,
                    res.obligation_id,
                    res.name,
                    res.difficulty,
                    res.status,
                    res.total_cost_usd,
                    res.total_wall_s,
                    res.winning_model,
                    res.winning_strategy,
                    sketch_val,
                ),
            )
            self._conn.commit()

    def record_human_intervention(
        self,
        run_id: str,
        obligation_id: str,
        *,
        intervention_type: str,
        human_minutes: float,
        notes: str = "",
        post_hint_closed: bool = False,
    ) -> None:
        with self._lock:
            self._conn.execute(
                "INSERT INTO human_interventions "
                "(run_id, obligation_id, intervention_type, human_minutes, notes, post_hint_closed) "
                "VALUES (?, ?, ?, ?, ?, ?)",
                (
                    run_id,
                    obligation_id,
                    intervention_type,
                    human_minutes,
                    notes,
                    1 if post_hint_closed else 0,
                ),
            )
            self._conn.commit()

    def export_attempts_jsonl(self, run_id: str, out_path: Path) -> int:
        with self._lock:
            cur = self._conn.execute(
                "SELECT run_id, obligation_id, attempt_index, role, strategy, model, "
                "prompt_hash, tactic_fingerprint, ok, failure_category, errors_json, "
                "nitpick_counterexample, llm_elapsed_s, check_elapsed_s, prompt_tokens, "
                "completion_tokens, cost_usd, used_retrieval, retrieved_json, "
                "subgoals_json, sledgehammer_hints_json, proof_text "
                "FROM attempts WHERE run_id = ? ORDER BY obligation_id, attempt_index",
                (run_id,),
            )
            rows = cur.fetchall()
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with open(out_path, "w", encoding="utf-8") as f:
            for r in rows:
                payload = {
                    "run_id": r[0],
                    "obligation_id": r[1],
                    "attempt_index": r[2],
                    "role": r[3],
                    "strategy": r[4],
                    "model": r[5],
                    "prompt_hash": r[6],
                    "tactic_fingerprint": r[7],
                    "ok": bool(r[8]),
                    "failure_category": r[9],
                    "errors": json.loads(r[10]),
                    "nitpick_counterexample": r[11],
                    "llm_elapsed_s": r[12],
                    "check_elapsed_s": r[13],
                    "prompt_tokens": r[14],
                    "completion_tokens": r[15],
                    "cost_usd": r[16],
                    "used_retrieval": bool(r[17]),
                    "retrieved_premises": json.loads(r[18]),
                    "subgoals": json.loads(r[19]),
                    "sledgehammer_hints": json.loads(r[20]),
                    "proof_text": r[21],
                }
                f.write(json.dumps(payload) + "\n")
        return len(rows)

    def close(self) -> None:
        with self._lock:
            self._conn.close()


class Orchestrator:
    """Deterministic proof orchestrator driving a parallel pool of workers."""

    def __init__(
        self,
        *,
        isabelle: IsabelleBackend,
        llm: LLMBackend,
        config: OrchestratorConfig,
        premises: PremiseIndex | None = None,
        store: RunStore | None = None,
        sketcher_llm: LLMBackend | None = None,
        log: AgentLog | None = None,
    ) -> None:
        self.isabelle = isabelle
        self.llm = llm
        self.sketcher_llm = sketcher_llm or llm
        self.config = config
        self.premises = premises
        self.store = store
        self.log = log

    def _emit(self, event: str, **fields: object) -> None:
        if self.log is not None:
            self.log.emit(event, **fields)

    def _build_prompt(
        self,
        obligation: Obligation,
        *,
        role: str,
        strategy: str,
        retrieved: list[str],
        sketch_hint: str | None = None,
        feedback: str | None = None,
    ) -> str:
        lines = [
            f"Obligation: {obligation.id} ({obligation.name})",
            f"Theory: {obligation.theory}",
            f"Role: {role}",
            f"Strategy: {strategy}",
        ]
        if context := obligation.theory_prefix.strip():
            if len(context) > MAX_CONTEXT_CHARS:
                context = "...\n" + context[-MAX_CONTEXT_CHARS:]
            lines.append(f"Theory text before the statement:\n{context}")
        lines.append(f"Statement:\n{obligation.statement}")
        if retrieved:
            lines.append("Relevant premises:\n" + "\n".join(f"- {p}" for p in retrieved))
        if sketch_hint:
            lines.append(f"Sketch context:\n{sketch_hint}")
        if feedback:
            lines.append(
                "Previous attempt diagnostics (use these errors, subgoals, counterexamples "
                "and Sledgehammer hints to repair the proof):\n" + feedback
            )
        return "\n\n".join(lines)

    def _run_attempt(
        self,
        *,
        run_id: str,
        obligation: Obligation,
        attempt_index: int,
        role: str,
        strategy: str,
        retrieved_lines: list[str],
        retrieved_names: list[str],
        sketch_hint: str | None,
        temperature: float,
        llm_backend: LLMBackend,
        allow_sketch_sorry: bool = False,
        feedback: str | None = None,
        run_nitpick: bool = False,
        run_sledgehammer: bool = False,
    ) -> tuple[AttemptRecord, str, bool]:
        """Run one LLM generation + Isabelle check + audit gate.

        Returns ``(record, prompt, nitpick_clean)``.
        """
        attempt = f"{run_id}/{obligation.id}/{attempt_index}"
        self._emit("attempt_started", attempt=attempt, role=role, strategy=strategy)
        resp: LLMResponse | None = None
        try:
            prompt = self._build_prompt(
                obligation,
                role=role,
                strategy=strategy,
                retrieved=retrieved_lines,
                sketch_hint=sketch_hint,
                feedback=feedback,
            )
            call_error: str | None = None
            try:
                resp = llm_backend.generate(
                    role=role,
                    strategy=strategy,
                    prompt=prompt,
                    temperature=temperature,
                    seed=attempt_index,
                )
            except LLMCallError as exc:
                resp, call_error = exc.response, str(exc)
            theory_name = snippet_theory_name(obligation)
            theory_src = assemble_theory(obligation, resp.text)
            check_kwargs: dict[str, object] = {
                "timeout_s": self.config.budget.check_timeout_s,
            }
            if run_nitpick or run_sledgehammer:
                check_kwargs["run_nitpick"] = run_nitpick
                check_kwargs["run_sledgehammer"] = run_sledgehammer
                check_kwargs["tool_timeout_s"] = self.config.budget.tool_timeout_s
            if call_error is not None:
                check = CheckResult(ok=False, errors=[call_error])
            else:
                check = self.isabelle.check_snippet(theory_name, theory_src, **check_kwargs)
                if check.backend_error:
                    raise IsabelleUnavailable("; ".join(check.errors))

            audit_errors: list[str] = []
            if check.ok:
                audit_errors = _audit_theory_source(
                    theory_name, _audited_source(obligation, resp.text, theory_src)
                )

            if allow_sketch_sorry:
                # A sketch is valid if Isabelle parses it and Nitpick finds no
                # counterexample; `sorry` placeholders are expected at sketch stage.
                nitpick_clean = check.nitpick_counterexample is None and not check.timed_out
                has_fatal = any(
                    cat != FailureCategory.AUDIT_FAILURE.value
                    for cat in (
                        [classify_failure(check.errors, nitpick_counterexample=check.nitpick_counterexample, timed_out=check.timed_out)]
                        if not check.ok
                        else []
                    )
                )
                sketch_ok = nitpick_clean and not has_fatal and call_error is None
                ok = check.ok and not audit_errors
                errors = list(check.errors) + list(audit_errors)
                category = None if ok else classify_failure(
                    check.errors,
                    nitpick_counterexample=check.nitpick_counterexample,
                    timed_out=check.timed_out,
                    audit_errors=audit_errors if audit_errors else None,
                )
            else:
                sketch_ok = False
                ok = check.ok and not audit_errors
                errors = list(check.errors) + list(audit_errors)
                category = None if ok else classify_failure(
                    check.errors,
                    nitpick_counterexample=check.nitpick_counterexample,
                    timed_out=check.timed_out,
                    audit_errors=audit_errors if audit_errors else None,
                )

            rec = AttemptRecord(
                run_id=run_id,
                obligation_id=obligation.id,
                attempt_index=attempt_index,
                role=role,
                strategy=strategy,
                model=resp.model,
                prompt_hash=_prompt_hash(prompt),
                proof_text=resp.text,
                tactic_fingerprint=tactic_fingerprint(resp.text),
                ok=ok,
                failure_category=category,
                errors=errors,
                nitpick_counterexample=check.nitpick_counterexample,
                llm_elapsed_s=resp.elapsed_s,
                check_elapsed_s=check.elapsed_s,
                prompt_tokens=resp.prompt_tokens,
                completion_tokens=resp.completion_tokens,
                cost_usd=resp.cost_usd,
                used_retrieval=bool(retrieved_names),
                retrieved_premises=retrieved_names,
                subgoals=list(check.subgoals),
                sledgehammer_hints=list(check.sledgehammer_hints),
            )
            if self.store is not None:
                self.store.record_attempt(rec)
        except BaseException as exc:
            # The model call may already have been paid for, so log its cost.
            self._emit(
                "attempt_finished",
                attempt=attempt,
                ok=False,
                failure="exception",
                error=f"{type(exc).__name__}: {exc}",
                cost_usd=resp.cost_usd if resp else None,
                tokens=resp.prompt_tokens + resp.completion_tokens if resp else None,
            )
            raise
        self._emit(
            "attempt_finished",
            attempt=attempt,
            ok=rec.ok,
            failure=rec.failure_category,
            error=rec.errors[0] if rec.errors else None,
            tools_error=check.tools_error,
            model=rec.model,
            cost_usd=rec.cost_usd,
            tokens=rec.prompt_tokens + rec.completion_tokens,
        )
        return rec, prompt, sketch_ok

    def prove(self, run_id: str, obligation: Obligation) -> ObligationResult:
        t0 = time.monotonic()
        budget = self.config.budget
        attempts: list[AttemptRecord] = []
        prior_failed: list[AttemptRecord] = []
        total_cost = 0.0
        next_idx = 0
        sketch_valid: bool | None = None
        sketch_hint: str | None = None
        subgoals_total = 1
        subgoals_closed = 0
        best_partial: str | None = None
        last_nitpick: str | None = None

        retrieved_lines: list[str] = []
        retrieved_names: list[str] = []
        premises = self.premises if obligation.premises is None else obligation.premises
        if self.config.use_retrieval and premises is not None:
            found = premises.search(obligation.statement, top_k=self.config.top_k_premises)
            retrieved_lines = [p.format_prompt_line() for p in found]
            retrieved_names = [p.name for p in found]

        winning_rec: AttemptRecord | None = None
        winning_prompt: str | None = None

        # Optional Sketcher stage: produce Isar skeleton and run Nitpick guard.
        if self.config.use_sketcher and budget.max_attempts >= 1:
            rec, prompt, sk_ok = self._run_attempt(
                run_id=run_id,
                obligation=obligation,
                attempt_index=next_idx,
                role="sketcher",
                strategy="sketch",
                retrieved_lines=retrieved_lines,
                retrieved_names=retrieved_names,
                sketch_hint=None,
                temperature=0.1,
                llm_backend=self.sketcher_llm,
                allow_sketch_sorry=True,
                run_nitpick=self.config.use_nitpick,
                run_sledgehammer=False,
            )
            next_idx += 1
            attempts.append(rec)
            total_cost += rec.cost_usd
            sketch_valid = sk_ok
            if rec.nitpick_counterexample:
                last_nitpick = rec.nitpick_counterexample
            if rec.ok:
                winning_rec = rec
                winning_prompt = prompt
                subgoals_closed = 1
            elif sk_ok:
                sketch_hint = rec.proof_text
                best_partial = rec.proof_text
                sorry_count = len(re.findall(r"\bsorry\b", rec.proof_text))
                subgoals_total = max(1, sorry_count)
            else:
                prior_failed.append(rec)

        # Parallel worker pool (Best-of-N / strategy fan-out)
        if winning_rec is None:
            remaining_attempts = max(0, budget.max_attempts - next_idx)
            strategies = self.config.strategies or DEFAULT_STRATEGIES
            plan: list[tuple[int, str, float]] = []
            for i in range(remaining_attempts):
                strat = strategies[i % len(strategies)]
                temp = min(0.8, 0.2 + 0.1 * (i // len(strategies)))
                plan.append((next_idx + i, strat, temp))

            # Execute in waves of max_workers so budget caps stop further LLM spend.
            wave_size = max(1, self.config.max_workers)
            for wave_start in range(0, len(plan), wave_size):
                if winning_rec is not None:
                    break
                if total_cost >= budget.max_cost_usd:
                    break
                if (time.monotonic() - t0) >= budget.max_wall_s:
                    break

                wave_feedback = (
                    format_retry_diagnostics(prior_failed)
                    if self.config.use_feedback
                    else None
                )
                wave = plan[wave_start : wave_start + wave_size]
                wave_failed: list[AttemptRecord] = []
                with ThreadPoolExecutor(max_workers=wave_size) as pool:
                    futures = {
                        pool.submit(
                            self._run_attempt,
                            run_id=run_id,
                            obligation=obligation,
                            attempt_index=idx,
                            role="worker",
                            strategy=strat,
                            retrieved_lines=retrieved_lines,
                            retrieved_names=retrieved_names,
                            sketch_hint=sketch_hint,
                            temperature=temp,
                            llm_backend=self.llm,
                            allow_sketch_sorry=False,
                            feedback=wave_feedback,
                            run_nitpick=False,
                            run_sledgehammer=self.config.use_sledgehammer,
                        ): idx
                        for idx, strat, temp in wave
                    }
                    for fut in as_completed(futures):
                        rec, prompt, _ = fut.result()
                        attempts.append(rec)
                        total_cost += rec.cost_usd
                        if not rec.ok:
                            wave_failed.append(rec)
                        if rec.nitpick_counterexample and last_nitpick is None:
                            last_nitpick = rec.nitpick_counterexample
                        if best_partial is None:
                            best_partial = rec.proof_text
                        if rec.ok and (
                            winning_rec is None
                            or rec.attempt_index < winning_rec.attempt_index
                        ):
                            winning_rec = rec
                            winning_prompt = prompt
                            subgoals_closed = subgoals_total
                if wave_failed:
                    prior_failed.extend(wave_failed)
                    prior_failed.sort(key=lambda r: r.attempt_index)

        attempts.sort(key=lambda r: r.attempt_index)
        wall_s = time.monotonic() - t0

        if winning_rec is not None:
            result = ObligationResult(
                obligation_id=obligation.id,
                name=obligation.name,
                difficulty=obligation.difficulty,
                status="proved",
                proof_text=winning_rec.proof_text,
                winning_model=winning_rec.model,
                winning_strategy=winning_rec.strategy,
                winning_prompt=winning_prompt,
                attempts=attempts,
                total_cost_usd=total_cost,
                total_wall_s=wall_s,
                sketch_valid=sketch_valid,
                subgoals_total=subgoals_total,
                subgoals_closed=subgoals_closed,
                escalation=None,
            )
        else:
            breakdown: dict[str, int] = {}
            all_hints: list[str] = []
            remaining_subgoals: list[str] = []
            for a in attempts:
                if a.failure_category:
                    breakdown[a.failure_category] = breakdown.get(a.failure_category, 0) + 1
                for hint in a.sledgehammer_hints:
                    if hint not in all_hints:
                        all_hints.append(hint)
                if a.subgoals:
                    remaining_subgoals = list(a.subgoals)
            escalation = {
                "obligation_id": obligation.id,
                "name": obligation.name,
                "statement": obligation.statement,
                "attempts": len(attempts),
                "total_cost_usd": round(total_cost, 6),
                "failure_breakdown": breakdown,
                "nitpick_counterexample": last_nitpick,
                "sledgehammer_hints": all_hints,
                "remaining_subgoals": remaining_subgoals,
                "best_partial_sketch": best_partial,
                "retrieved_premises": retrieved_names,
            }
            result = ObligationResult(
                obligation_id=obligation.id,
                name=obligation.name,
                difficulty=obligation.difficulty,
                status="needs_human",
                proof_text=None,
                winning_model=None,
                winning_strategy=None,
                winning_prompt=None,
                attempts=attempts,
                total_cost_usd=total_cost,
                total_wall_s=wall_s,
                sketch_valid=sketch_valid,
                subgoals_total=subgoals_total,
                subgoals_closed=0,
                escalation=escalation,
            )

        if self.store is not None:
            self.store.record_obligation_result(run_id, result)
        if result.status == "needs_human":
            self._emit(
                "needs_human",
                message=f"{obligation.name} not proved after {len(attempts)} attempt(s)",
                run_id=run_id,
                obligation=obligation.id,
            )
        return result
