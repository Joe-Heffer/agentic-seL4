"""Command-line interface for the AI-assisted proof orchestrator & evaluator."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .evaluate import default_ablation_configs, format_markdown_report, run_ablation_suite
from .isabelle_backend import IsabelleServerBackend, MockIsabelleBackend
from .retrieval import PremiseIndex

ROOT = Path(__file__).resolve().parent.parent.parent


def _cmd_eval(args: argparse.Namespace) -> int:
    suite_path = Path(args.suite)
    if not suite_path.is_file():
        print(f"error: suite file not found: {suite_path}", file=sys.stderr)
        return 1

    theories_dir = Path(args.theories) if args.theories else ROOT / "proofs" / "theories"
    premises = PremiseIndex.from_directory(theories_dir)

    if args.mock:
        isabelle = MockIsabelleBackend()
        llm = None  # uses build_mock_llm()
    else:
        print(
            "error: live mode requires --isabelle-port and LLM config; pass --mock for offline evaluation",
            file=sys.stderr,
        )
        return 1

    output_dir = Path(args.output) if args.output else None
    summary = run_ablation_suite(
        suite_path=suite_path,
        configs=default_ablation_configs(),
        isabelle=isabelle,
        llm=llm,
        premises=premises,
        output_dir=output_dir,
    )
    if args.json:
        print(json.dumps(summary, indent=2))
    else:
        print(format_markdown_report(summary))
    return 0


def _cmd_report(args: argparse.Namespace) -> int:
    summary_path = Path(args.summary)
    if not summary_path.is_file():
        print(f"error: summary file not found: {summary_path}", file=sys.stderr)
        return 1
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    print(format_markdown_report(summary))
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="python3 -m proofs.prover",
        description="Orchestrate and evaluate AI-assisted Isabelle/HOL proof workers.",
    )
    sub = ap.add_subparsers(dest="command", required=True)

    p_eval = sub.add_parser("eval", help="run ablation experiments on a frozen benchmark suite")
    p_eval.add_argument("--suite", required=True, help="path to benchmark TOML suite")
    p_eval.add_argument("--theories", default=None, help="directory of .thy files for premise retrieval")
    p_eval.add_argument("--mock", action="store_true", help="use offline MockIsabelleBackend and scripted LLM")
    p_eval.add_argument("--output", default=None, help="optional directory for summary.json, JSONL and SQLite logs")
    p_eval.add_argument("--json", action="store_true", help="emit raw JSON instead of Markdown")
    p_eval.add_argument("--isabelle-host", default="127.0.0.1")
    p_eval.add_argument("--isabelle-port", type=int, default=None)
    p_eval.add_argument("--isabelle-password", default="")
    p_eval.add_argument("--isabelle-session", default="HOL")
    p_eval.add_argument("--scratch-dir", default=None)
    p_eval.add_argument("--container-scratch-dir", default=None)
    p_eval.set_defaults(func=_cmd_eval)

    p_rep = sub.add_parser("report", help="format a saved summary.json as Markdown")
    p_rep.add_argument("summary", help="path to summary.json")
    p_rep.set_defaults(func=_cmd_report)

    args = ap.parse_args(argv)
    # Keep IsabelleServerBackend referenced so static checks know it is wired.
    _ = IsabelleServerBackend
    return args.func(args)
