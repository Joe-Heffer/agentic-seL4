#!/usr/bin/env python3
"""Aggregate prover evaluation summaries into comparison Markdown and JSON.

Uses Python 3.11+ standard library only.
"""

from __future__ import annotations

import argparse
import json
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any


def _load_json_dict(path: Path, label: str) -> dict[str, Any]:
    if not path.is_file():
        raise ValueError(f"{label} not found: {path}")
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"invalid {label} {path}: {exc}") from exc
    if not isinstance(data, dict):
        raise ValueError(f"invalid {label} {path}: expected a JSON object")
    return data


def _extract_provenance(summary_path: Path, summary: dict[str, Any]) -> dict[str, Any]:
    manifest_path = summary_path.parent / "run_manifest.json"
    if not manifest_path.is_file():
        return {
            "manifest_path": None,
            "git_commit": summary.get("git_sha"),
            "git_dirty": None,
            "hostname": None,
            "isabelle_sif_sha256": None,
            "slurm_job_id": None,
        }
    manifest = _load_json_dict(manifest_path, "run manifest")
    sif = manifest.get("isabelle_sif")
    slurm = manifest.get("slurm")
    sif_sha = sif.get("sha256") if isinstance(sif, dict) else None
    job_id = slurm.get("SLURM_JOB_ID") if isinstance(slurm, dict) else None
    return {
        "manifest_path": str(manifest_path),
        "git_commit": manifest.get("git_commit") or summary.get("git_sha"),
        "git_dirty": manifest.get("git_dirty"),
        "hostname": manifest.get("hostname"),
        "isabelle_sif_sha256": sif_sha,
        "slurm_job_id": job_id,
    }


def _infer_keys(summary_path: Path, summary: dict[str, Any]) -> tuple[str, str]:
    suite_meta = summary.get("suite")
    fallback_suite = (
        str(suite_meta.get("id"))
        if isinstance(suite_meta, dict) and suite_meta.get("id")
        else "unknown"
    )
    model = summary_path.parent.name or "unknown"
    parent_suite = summary_path.parent.parent.name
    suite_key = parent_suite if parent_suite and parent_suite != "." else fallback_suite
    return suite_key, model


def _fmt_cost(value: Any) -> str:
    if isinstance(value, (int, float)):
        return f"${value:.4f}"
    return "n/a"


def _fmt_sha(sha: Any, dirty: Any) -> str:
    if not sha:
        return "n/a"
    short = str(sha)[:12]
    if dirty is True:
        return f"`{short}` (dirty)"
    return f"`{short}`"


def _fmt_sif_sha(sha: Any) -> str:
    if not sha:
        return "n/a"
    return f"`{str(sha)[:12]}`"


def _best_rank_key(row: dict[str, Any]) -> tuple[float, float, float]:
    solve_rate = float(row.get("solve_rate") or 0.0)
    pass_at_1 = float(row.get("pass_at_1") or 0.0)
    total_cost = float(row.get("total_cost_usd") or 0.0)
    return (solve_rate, pass_at_1, -total_cost)


def aggregate(summary_paths: list[Path]) -> dict[str, Any]:
    """Load and flatten one or more ``summary.json`` files."""
    runs: list[dict[str, Any]] = []
    rows: list[dict[str, Any]] = []

    for summary_path in summary_paths:
        summary = _load_json_dict(summary_path, "summary file")
        experiments = summary.get("experiments")
        if not isinstance(experiments, list):
            raise ValueError(
                f"invalid summary file {summary_path}: missing 'experiments' list"
            )

        suite_key, model = _infer_keys(summary_path, summary)
        provenance = _extract_provenance(summary_path, summary)

        runs.append(
            {
                "suite": suite_key,
                "model": model,
                "summary_path": str(summary_path),
                "suite_meta": summary.get("suite", {}),
                "date": summary.get("date"),
                "git_sha": summary.get("git_sha"),
                "provenance": provenance,
                "experiments": experiments,
            }
        )

        for exp in experiments:
            if not isinstance(exp, dict):
                raise ValueError(
                    f"invalid summary file {summary_path}: experiment entry is not an object"
                )
            timing = exp.get("timing_breakdown")
            wall_s = (
                float(timing.get("total_wall_s", 0.0))
                if isinstance(timing, dict)
                else 0.0
            )
            rows.append(
                {
                    "suite": suite_key,
                    "model": model,
                    "experiment": exp.get("name", "unknown"),
                    "solved": int(exp.get("solved", 0)),
                    "total": int(exp.get("total", 0)),
                    "solve_rate": float(exp.get("solve_rate", 0.0)),
                    "pass_at_1": float(exp.get("pass_at_1", 0.0)),
                    "pass_at_4": float(exp.get("pass_at_4", 0.0)),
                    "total_cost_usd": float(exp.get("total_cost_usd", 0.0)),
                    "cost_per_accepted_proof": exp.get("cost_per_accepted_proof"),
                    "tactic_diversity": float(exp.get("tactic_diversity", 0.0)),
                    "wall_s": wall_s,
                }
            )

    rows.sort(key=lambda r: (r["suite"], r["model"], r["experiment"]))
    runs.sort(key=lambda r: (r["suite"], r["model"]))

    return {
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "runs": runs,
        "rows": rows,
    }


def render_markdown(data: dict[str, Any]) -> str:
    """Render aggregated evaluation metrics and provenance as Markdown."""
    lines = [
        "# Prover evaluation comparison",
        "",
        f"Generated (UTC): `{data['generated_utc']}`",
        "",
        "## All experiments",
        "",
        "| Suite | Model | Experiment | Solved | Solve rate | pass@1 | pass@4 | Cost (USD) | Cost/proof | Diversity | Wall (s) |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]

    for row in data["rows"]:
        lines.append(
            f"| `{row['suite']}` "
            f"| `{row['model']}` "
            f"| `{row['experiment']}` "
            f"| {row['solved']}/{row['total']} "
            f"| {row['solve_rate'] * 100:.1f}% "
            f"| {row['pass_at_1']:.3f} "
            f"| {row['pass_at_4']:.3f} "
            f"| {_fmt_cost(row['total_cost_usd'])} "
            f"| {_fmt_cost(row['cost_per_accepted_proof'])} "
            f"| {row['tactic_diversity']:.3f} "
            f"| {row['wall_s']:.3f} |"
        )

    lines.extend(
        [
            "",
            "## Best experiment per suite and model",
            "",
            "Ranked by solve rate, then `pass@1`, then lowest total cost.",
            "",
            "| Suite | Model | Experiment | Solved | Solve rate | pass@1 | Cost (USD) |",
            "| --- | --- | --- | --- | --- | --- | --- |",
        ]
    )

    best_by_pair: dict[tuple[str, str], dict[str, Any]] = {}
    for row in data["rows"]:
        key = (row["suite"], row["model"])
        current = best_by_pair.get(key)
        if current is None or _best_rank_key(row) > _best_rank_key(current):
            best_by_pair[key] = row

    for key in sorted(best_by_pair):
        row = best_by_pair[key]
        lines.append(
            f"| `{row['suite']}` "
            f"| `{row['model']}` "
            f"| `{row['experiment']}` "
            f"| {row['solved']}/{row['total']} "
            f"| {row['solve_rate'] * 100:.1f}% "
            f"| {row['pass_at_1']:.3f} "
            f"| {_fmt_cost(row['total_cost_usd'])} |"
        )

    lines.extend(
        [
            "",
            "## Provenance",
            "",
            "| Suite | Model | Git commit | Slurm job | Host | Isabelle SIF SHA-256 |",
            "| --- | --- | --- | --- | --- | --- |",
        ]
    )

    for run in data["runs"]:
        prov = run["provenance"]
        slurm_job = f"`{prov['slurm_job_id']}`" if prov.get("slurm_job_id") else "local"
        host = f"`{prov['hostname']}`" if prov.get("hostname") else "n/a"
        lines.append(
            f"| `{run['suite']}` "
            f"| `{run['model']}` "
            f"| {_fmt_sha(prov.get('git_commit'), prov.get('git_dirty'))} "
            f"| {slurm_job} "
            f"| {host} "
            f"| {_fmt_sif_sha(prov.get('isabelle_sif_sha256'))} |"
        )

    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Aggregate prover evaluation summary.json files into comparison tables."
    )
    parser.add_argument(
        "--output-md",
        required=True,
        help="path to write the Markdown comparison report",
    )
    parser.add_argument(
        "--output-json",
        required=True,
        help="path to write the JSON comparison report",
    )
    parser.add_argument(
        "summaries",
        nargs="+",
        help="one or more summary.json files produced by proofs.prover eval",
    )
    args = parser.parse_args(argv)

    summary_paths = [Path(p) for p in args.summaries]
    try:
        data = aggregate(summary_paths)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    md_path = Path(args.output_md)
    json_path = Path(args.output_json)
    md_path.parent.mkdir(parents=True, exist_ok=True)
    json_path.parent.mkdir(parents=True, exist_ok=True)

    json_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    md_path.write_text(render_markdown(data), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
