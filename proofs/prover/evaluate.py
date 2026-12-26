"""Frozen benchmark runner and ablation evaluator for the proof orchestrator.

Measures headline metrics (AI1, AI4, AI6) plus diagnostic design signals:
unbiased ``pass@k``, failure taxonomy distribution, cost/time Pareto metrics,
tactic diversity, sketch validity and subgoal closure rate.
"""

from __future__ import annotations

import json
import math
import secrets
import subprocess
import time
import tomllib
from collections import Counter
from dataclasses import asdict
from datetime import date
from pathlib import Path

from . import holdout
from .failure_taxonomy import FAILURE_CATEGORIES
from .isabelle_backend import IsabelleBackend, IsabelleUnavailable, MockIsabelleBackend
from .llm_backend import BudgetExhausted, LLMBackend, LLMResponse, OpenAICompatibleBackend, ScriptedLLMBackend
from .orchestrator import (
    AgentLog,
    Budget,
    Obligation,
    ObligationResult,
    Orchestrator,
    OrchestratorConfig,
    RunStore,
)
from .retrieval import PremiseIndex

HELD_OUT = "held-out"
_PUBLISHED = {
    "after_cutoff": "after the cut-off",
    "not_after_cutoff": "on or before the cut-off",
    "cutoff_unknown": "cut-off not given",
}


def pass_at_k(n: int, c: int, k: int) -> float:
    """Unbiased estimator of ``pass@k`` (Chen et al., 2021)."""
    if k <= 0 or n <= 0:
        return 0.0
    if k > n:
        return 1.0 if c > 0 else 0.0
    if n - c < k:
        return 1.0
    return 1.0 - math.comb(n - c, k) / math.comb(n, k)


def load_suite(path: Path) -> tuple[dict, list[Obligation]]:
    """Load a frozen TOML benchmark suite into metadata and ``Obligation`` list.

    A held-out suite names its lemmas without quoting them, and is rebuilt from
    the downloaded sources.
    """
    with open(path, "rb") as f:
        raw = tomllib.load(f)
    meta = raw.get("suite", {})
    if meta.get("kind") == HELD_OUT:
        return meta, holdout.Suite(path).obligations()
    obligations = [
        Obligation(
            id=item["id"],
            name=item["name"],
            theory=item["theory"],
            statement=item["statement"],
            difficulty=item.get("difficulty", "medium"),
            theory_prefix=item.get("theory_prefix", ""),
            dynamic_policy=bool(item.get("dynamic_policy", False)),
            witness=item.get("witness"),
        )
        for item in raw.get("obligation", [])
    ]
    return meta, obligations


def _git_sha() -> str:
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "--short", "HEAD"],
            stderr=subprocess.DEVNULL,
            text=True,
        )
        return out.strip()
    except (OSError, subprocess.CalledProcessError):
        return "unknown"


def default_ablation_configs() -> list[OrchestratorConfig]:
    """Return a standard 3-way ablation comparing width, retrieval and sketching."""
    return [
        OrchestratorConfig(
            name="single_no_rag",
            strategies=("simp_auto",),
            max_workers=1,
            use_retrieval=False,
            use_sketcher=False,
            budget=Budget(max_attempts=1, max_cost_usd=0.50, max_wall_s=60.0),
        ),
        OrchestratorConfig(
            name="parallel_4_no_rag",
            strategies=("simp_auto", "blast_force", "induction", "sledgehammer_isar"),
            max_workers=4,
            use_retrieval=False,
            use_sketcher=False,
            budget=Budget(max_attempts=4, max_cost_usd=0.50, max_wall_s=60.0),
        ),
        OrchestratorConfig(
            name="sketcher_parallel_4_rag",
            strategies=("simp_auto", "blast_force", "induction", "sledgehammer_isar"),
            max_workers=4,
            use_retrieval=True,
            use_sketcher=True,
            budget=Budget(max_attempts=6, max_cost_usd=0.50, max_wall_s=60.0),
        ),
    ]


def factor_ablation_configs() -> list[OrchestratorConfig]:
    """Configurations that differ in one factor at a time, cheapest first.

    ``cheap_4`` against ``cheap_1`` shows the effect of width, ``cheap_4_rag`` against
    ``cheap_4`` that of retrieval, and ``cheap_sketch_4_rag`` against ``cheap_4_rag``
    that of a sketch. ``routed_sketch_4_rag`` replaces only the sketcher's model with
    the main one, and ``main_*`` use the main model throughout. A sketch is one more
    call, so every configuration has the same number of workers.
    """
    strategies = ("simp_auto", "blast_force", "induction", "sledgehammer_isar")

    def config(name: str, *, width: int = 4, rag: bool = False, sketcher: str | None = None, worker: str = "cheap"):
        return OrchestratorConfig(
            name=name,
            strategies=strategies[:width],
            max_workers=width,
            use_retrieval=rag,
            use_sketcher=sketcher is not None,
            sketcher_model=sketcher or worker,
            worker_model=worker,
            budget=Budget(max_attempts=width + (sketcher is not None), max_cost_usd=2.0, max_wall_s=900.0),
        )

    return [
        config("cheap_1", width=1),
        config("cheap_4"),
        config("cheap_4_rag", rag=True),
        config("cheap_sketch_4_rag", rag=True, sketcher="cheap"),
        config("routed_sketch_4_rag", rag=True, sketcher="main"),
        config("main_1", width=1, worker="main"),
        config("main_4_rag", rag=True, worker="main"),
        config("main_sketch_4_rag", rag=True, sketcher="main", worker="main"),
    ]


ABLATIONS = {"default": default_ablation_configs, "factors": factor_ablation_configs}


def build_mock_llm() -> ScriptedLLMBackend:
    """Deterministic scripted LLM simulating realistic RAG/strategy trade-offs."""

    def handler(role: str, strategy: str, prompt: str, temperature: float, seed: int | None) -> LLMResponse:
        has_rag = "Relevant premises:" in prompt
        is_easy = any(tok in prompt for tok in ("admits_none", "admits_empty", "descends_refl_ex"))
        is_medium = any(tok in prompt for tok in ("admits_mono", "descends_trans", "rights_mono_self"))
        is_hard = any(tok in prompt for tok in ("flow_admissible_taint", "badge_unique_refl", "taint_mono_compose"))

        if role == "sketcher":
            if is_hard and not has_rag:
                return LLMResponse(
                    text="proof - have false_step: False MOCK_NITPICK_CE sorry qed",
                    model="mock-sketcher",
                    prompt_tokens=200,
                    completion_tokens=40,
                    cost_usd=0.008,
                    elapsed_s=0.01,
                )
            return LLMResponse(
                text="proof - have step1: True sorry qed",
                model="mock-sketcher",
                prompt_tokens=220,
                completion_tokens=45,
                cost_usd=0.008,
                elapsed_s=0.01,
            )

        if is_easy:
            return LLMResponse(
                text="by (simp add: admits_def)",
                model="mock-worker",
                prompt_tokens=140,
                completion_tokens=12,
                cost_usd=0.002,
                elapsed_s=0.005,
            )

        if is_medium:
            if strategy in ("blast_force", "induction", "sledgehammer_isar"):
                return LLMResponse(
                    text=f"by (auto simp: {strategy})",
                    model="mock-worker",
                    prompt_tokens=180,
                    completion_tokens=22,
                    cost_usd=0.003,
                    elapsed_s=0.006,
                )
            return LLMResponse(
                text="MOCK_UNCLOSED by simp",
                model="mock-worker",
                prompt_tokens=160,
                completion_tokens=15,
                cost_usd=0.002,
                elapsed_s=0.005,
            )

        if is_hard:
            if has_rag and strategy == "sledgehammer_isar":
                return LLMResponse(
                    text="proof - show ?thesis by (auto intro: descends.intros simp: admits_def) qed",
                    model="mock-worker",
                    prompt_tokens=260,
                    completion_tokens=40,
                    cost_usd=0.004,
                    elapsed_s=0.008,
                )
            if not has_rag:
                return LLMResponse(
                    text="MOCK_UNKNOWN_FACT by (metis missing_lemma)",
                    model="mock-worker",
                    prompt_tokens=170,
                    completion_tokens=18,
                    cost_usd=0.002,
                    elapsed_s=0.005,
                )
            return LLMResponse(
                text="MOCK_UNCLOSED by blast",
                model="mock-worker",
                prompt_tokens=220,
                completion_tokens=20,
                cost_usd=0.003,
                elapsed_s=0.006,
            )

        return LLMResponse(
            text="by auto",
            model="mock-worker",
            prompt_tokens=150,
            completion_tokens=10,
            cost_usd=0.002,
            elapsed_s=0.005,
        )

    return ScriptedLLMBackend(handler, model="mock-worker")


def summarize_experiment(
    config: OrchestratorConfig,
    results: list[ObligationResult],
) -> dict:
    total = len(results)
    solved = sum(1 for r in results if r.status == "proved")
    all_attempts = [a for r in results for a in r.attempts]
    failed_attempts = [a for a in all_attempts if not a.ok and a.failure_category]
    failure_counts = Counter(a.failure_category for a in failed_attempts)
    failure_taxonomy = {
        cat: {
            "count": failure_counts.get(cat, 0),
            "pct": round(100.0 * failure_counts.get(cat, 0) / len(failed_attempts), 1)
            if failed_attempts
            else 0.0,
        }
        for cat in FAILURE_CATEGORIES
    }

    total_cost = sum(r.total_cost_usd for r in results)
    total_wall_s = sum(r.total_wall_s for r in results)
    llm_s = sum(a.llm_elapsed_s for a in all_attempts)
    check_s = sum(a.check_elapsed_s for a in all_attempts)

    unique_fps = {a.tactic_fingerprint for a in all_attempts}
    diversity = (len(unique_fps) / len(all_attempts)) if all_attempts else 0.0

    # pass@k computed from worker/sketcher attempts per obligation
    pass1_vals = [
        pass_at_k(len(r.attempts), sum(1 for a in r.attempts if a.ok), 1)
        for r in results
    ]
    pass4_vals = [
        pass_at_k(len(r.attempts), sum(1 for a in r.attempts if a.ok), 4)
        for r in results
    ]

    sketches = [r.sketch_valid for r in results if r.sketch_valid is not None]
    sketch_validity_rate = (
        round(sum(1 for s in sketches if s) / len(sketches), 3) if sketches else None
    )
    valid_sketch_results = [r for r in results if r.sketch_valid]
    subgoal_total = sum(r.subgoals_total for r in valid_sketch_results)
    subgoal_closed = sum(r.subgoals_closed for r in valid_sketch_results)
    subgoal_closure_rate = (
        round(subgoal_closed / subgoal_total, 3) if subgoal_total else None
    )

    by_difficulty: dict[str, dict] = {}
    for diff in ("easy", "medium", "hard"):
        subset = [r for r in results if r.difficulty == diff]
        if subset:
            s_ok = sum(1 for r in subset if r.status == "proved")
            by_difficulty[diff] = {
                "solved": s_ok,
                "total": len(subset),
                "solve_rate": round(s_ok / len(subset), 3),
            }

    return {
        "name": config.name,
        "config": asdict(config),
        "solved": solved,
        "total": total,
        "solve_rate": round(solved / total, 3) if total else 0.0,
        "pass_at_1": round(sum(pass1_vals) / len(pass1_vals), 3) if pass1_vals else 0.0,
        "pass_at_4": round(sum(pass4_vals) / len(pass4_vals), 3) if pass4_vals else 0.0,
        "attempts_total": len(all_attempts),
        "failed_attempts": len(failed_attempts),
        "failure_taxonomy": failure_taxonomy,
        "total_cost_usd": round(total_cost, 6),
        "cost_per_accepted_proof": round(total_cost / solved, 6) if solved else None,
        "timing_breakdown": {
            "llm_s": round(llm_s, 4),
            "check_s": round(check_s, 4),
            "total_wall_s": round(total_wall_s, 4),
        },
        "tactic_diversity": round(diversity, 3),
        "sketch_validity_rate": sketch_validity_rate,
        "subgoal_closure_rate": subgoal_closure_rate,
        "by_difficulty": by_difficulty,
        "escalations": [r.escalation for r in results if r.escalation is not None],
    }


def _pass_rates(results: list[ObligationResult]) -> dict:
    def mean(k: int) -> float:
        rates = [pass_at_k(len(r.attempts), sum(1 for a in r.attempts if a.ok), k) for r in results]
        return round(sum(rates) / len(rates), 3) if rates else 0.0

    solved = sum(1 for r in results if r.status == "proved")
    return {"solved": solved, "total": len(results), "pass_at_1": mean(1), "pass_at_4": mean(4)}


def run_ablation_suite(
    *,
    suite_path: Path,
    configs: list[OrchestratorConfig],
    isabelle: IsabelleBackend | None = None,
    llm: LLMBackend | None = None,
    cheap_llm: LLMBackend | None = None,
    premises: PremiseIndex | None = None,
    output_dir: Path | None = None,
    log: AgentLog | None = None,
    model_cutoff: date | None = None,
) -> dict:
    """Evaluate multiple ``OrchestratorConfig`` ablations on a frozen suite.

    ``llm`` is the main model and ``cheap_llm`` the one that configurations call
    "cheap". ``model_cutoff`` is the end of the models' training data, the later of
    the two. A held-out suite
    reports the lemmas published after it apart from the others.

    ``log`` receives the run's progress as it happens, for ``python3 -m agentlog``.
    """
    meta, obligations = load_suite(suite_path)
    isa = isabelle or MockIsabelleBackend()
    llm_backend = llm or build_mock_llm()
    if llm is None:
        cheap_llm = cheap_llm or llm_backend
    models = {"main": llm_backend, "cheap": cheap_llm}
    if any(models[role] is None for cfg in configs for role in (cfg.sketcher_model, cfg.worker_model)):
        raise ValueError("a configuration uses the cheap model, and none was given")

    store = (
        RunStore(output_dir / "runs.sqlite")
        if output_dir is not None
        else RunStore(":memory:")
    )
    experiments: list[dict] = []
    stopped: str | None = None
    # Unique per invocation, so a rerun into the same directory adds to the
    # run store and does not overwrite or mix with the earlier attempts.
    invocation = f"{time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())}-{secrets.token_hex(3)}"
    done, total = 0, len(configs) * len(obligations)
    if log is not None:
        log.emit("progress", done=done, total=total)
    public = holdout.Suite(suite_path).public_dates() if meta.get("kind") == HELD_OUT else None
    try:
        for cfg in configs:
            run_id = f"{meta.get('id', 'suite')}-{cfg.name}-{invocation}"
            store.record_run(run_id, cfg)
            orch = Orchestrator(
                isabelle=isa,
                llm=models[cfg.worker_model],
                sketcher_llm=models[cfg.sketcher_model],
                config=cfg,
                premises=premises,
                store=store,
                log=log,
            )
            results = []
            for ob in obligations:
                try:
                    results.append(orch.prove(run_id, ob))
                except (BudgetExhausted, IsabelleUnavailable) as exc:
                    # An error may quote the statement, and held-out summaries are published.
                    reason = str(exc) if public is None else type(exc).__name__
                    stopped = f"{cfg.name}/{ob.id}: {reason}"
                    break
                done += 1
                if log is not None:
                    log.emit("progress", done=done, total=total)
            if results:
                experiment = summarize_experiment(cfg, results)
                if public is not None:
                    experiment["held_out"] = holdout.summarise(results, public, model_cutoff, _pass_rates)
                    # Escalations quote the statement, and the summary of a held-out run is published.
                    experiment["escalations"] = [{"obligation_id": r.obligation_id} for r in results if r.escalation]
                experiments.append(experiment)
            if output_dir is not None:
                store.export_attempts_jsonl(run_id, output_dir / f"{cfg.name}.attempts.jsonl")
            if stopped is not None:
                break
    finally:
        store.close()

    summary = {
        "suite": meta,
        "suite_path": str(suite_path),
        "date": date.today().isoformat(),
        "git_sha": _git_sha(),
        "obligations_finished": done,
        "obligations_planned": total,
        "stopped": stopped,
        "experiments": experiments,
    }
    if isinstance(llm_backend, OpenAICompatibleBackend):
        summary["llm"] = llm_backend.describe()
        # Includes calls for an obligation that the limit cut short.
        spent = {id(m.spending): m.spent_usd for m in models.values() if isinstance(m, OpenAICompatibleBackend)}
        summary["run_cost_usd"] = round(sum(spent.values()), 6)
    if isinstance(cheap_llm, OpenAICompatibleBackend):
        summary["cheap_llm"] = cheap_llm.describe()
    if output_dir is not None:
        output_dir.mkdir(parents=True, exist_ok=True)
        (output_dir / "summary.json").write_text(
            json.dumps(summary, indent=2) + "\n", encoding="utf-8"
        )
    return summary


def format_markdown_report(summary: dict) -> str:
    """Render an ablation summary dict as a concise Markdown table."""
    suite_name = summary.get("suite", {}).get("name", "Benchmark suite")
    cheap = f" | Cheap model: `{summary['cheap_llm']['model']}`" if "cheap_llm" in summary else ""
    lines = [
        f"## Ablation report: {suite_name}",
        "",
        f"Date: {summary.get('date', 'unknown')} | Commit: `{summary.get('git_sha', 'unknown')}`",
        "",
        *(
            [f"Model: `{summary['llm']['model']}`{cheap} | Run cost: ${summary['run_cost_usd']:.4f}", ""]
            if "llm" in summary
            else []
        ),
        *(
            [
                f"**Stopped early** after {summary['obligations_finished']} of "
                f"{summary['obligations_planned']} obligations: {summary['stopped']}",
                "",
            ]
            if summary.get("stopped")
            else []
        ),
        "| Experiment | Solved | Solve rate | pass@1 | pass@4 | Cost (USD) | Cost/proof | Diversity | Sketch valid | Wall (s) |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for exp in summary.get("experiments", []):
        cost_pp = (
            f"${exp['cost_per_accepted_proof']:.4f}"
            if exp["cost_per_accepted_proof"] is not None
            else "n/a"
        )
        sk_val = (
            f"{exp['sketch_validity_rate'] * 100:.0f}%"
            if exp["sketch_validity_rate"] is not None
            else "n/a"
        )
        lines.append(
            f"| `{exp['name']}` | {exp['solved']}/{exp['total']} "
            f"| {exp['solve_rate'] * 100:.1f}% "
            f"| {exp['pass_at_1']:.3f} "
            f"| {exp['pass_at_4']:.3f} "
            f"| ${exp['total_cost_usd']:.4f} "
            f"| {cost_pp} "
            f"| {exp['tactic_diversity']:.3f} "
            f"| {sk_val} "
            f"| {exp['timing_breakdown']['total_wall_s']:.3f} |"
        )

    held_out = [(exp["name"], exp["held_out"]) for exp in summary.get("experiments", []) if "held_out" in exp]
    if held_out:
        cutoff = held_out[0][1]["model_cutoff"] or "not given"
        lines.extend(["", f"### Held-out lemmas (model cut-off: {cutoff})", ""])
        lines.append("| Experiment | Published | Form | Solved | pass@1 | pass@4 |")
        lines.append("| --- | --- | --- | --- | --- | --- |")
        for name, groups in held_out:
            for key, label in _PUBLISHED.items():
                for form, rates in groups.get(key, {}).items():
                    lines.append(
                        f"| `{name}` | {label} | {form} | {rates['solved']}/{rates['total']} "
                        f"| {rates['pass_at_1']:.3f} | {rates['pass_at_4']:.3f} |"
                    )

    lines.extend(["", "### Failure taxonomy (rejected attempts)", ""])
    lines.append("| Experiment | Syntax | Unknown fact | Type | Nitpick CE | Timeout/unclosed | Audit | Other |")
    lines.append("| --- | --- | --- | --- | --- | --- | --- | --- |")
    for exp in summary.get("experiments", []):
        ft = exp["failure_taxonomy"]
        lines.append(
            f"| `{exp['name']}` "
            f"| {ft['syntax_error']['count']} "
            f"| {ft['unknown_fact']['count']} "
            f"| {ft['type_error']['count']} "
            f"| {ft['nitpick_counterexample']['count']} "
            f"| {ft['timeout_or_unclosed']['count']} "
            f"| {ft['audit_failure']['count']} "
            f"| {ft['other']['count']} |"
        )
    return "\n".join(lines) + "\n"
