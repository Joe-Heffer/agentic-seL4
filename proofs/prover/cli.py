"""Command-line interface for the AI-assisted proof orchestrator & evaluator."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .evaluate import default_ablation_configs, format_markdown_report, run_ablation_suite
from .isabelle_backend import IsabelleServerBackend, IsabelleServerPool, MockIsabelleBackend
from .llm_backend import OpenAICompatibleBackend
from .retrieval import PremiseIndex

ROOT = Path(__file__).resolve().parent.parent.parent


def _build_live_isabelle(args: argparse.Namespace) -> IsabelleServerBackend | IsabelleServerPool:
    session_dirs = tuple(args.isabelle_session_dir or ())
    workers: list[IsabelleServerBackend] = []

    if args.isabelle_info_dir:
        info_dir = Path(args.isabelle_info_dir)
        if not info_dir.is_dir():
            raise ValueError(f"Isabelle info directory not found: {info_dir}")
        info_files = sorted(info_dir.glob("*.json"))
        if not info_files:
            raise ValueError(f"No worker *.json files found in: {info_dir}")
        for info_file in info_files:
            try:
                data = json.loads(info_file.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError) as exc:
                raise ValueError(f"Invalid worker info file {info_file}: {exc}") from exc
            if not isinstance(data, dict) or "port" not in data:
                raise ValueError(f"Worker info file {info_file} missing 'port'")
            raw_host = str(data.get("host") or "").strip()
            host = "127.0.0.1" if not raw_host or raw_host == "0.0.0.0" else raw_host
            password = str(data.get("password") or "")
            workers.append(
                IsabelleServerBackend(
                    host=host,
                    port=int(data["port"]),
                    password=password,
                    session=args.isabelle_session,
                    session_dirs=session_dirs,
                    scratch_dir=args.scratch_dir,
                    container_scratch_dir=args.container_scratch_dir,
                )
            )
    elif args.isabelle_port:
        for port in args.isabelle_port:
            workers.append(
                IsabelleServerBackend(
                    host=args.isabelle_host,
                    port=int(port),
                    password=args.isabelle_password,
                    session=args.isabelle_session,
                    session_dirs=session_dirs,
                    scratch_dir=args.scratch_dir,
                    container_scratch_dir=args.container_scratch_dir,
                )
            )
    else:
        raise ValueError("live mode requires --isabelle-info-dir or --isabelle-port")

    if len(workers) == 1:
        return workers[0]
    return IsabelleServerPool(workers)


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
        if not args.isabelle_info_dir and not args.isabelle_port:
            print(
                "error: live mode requires --isabelle-info-dir or --isabelle-port (or pass --mock)",
                file=sys.stderr,
            )
            return 1
        if not args.llm_model:
            print(
                "error: live mode requires --llm-model (or pass --mock)",
                file=sys.stderr,
            )
            return 1
        try:
            isabelle = _build_live_isabelle(args)
        except ValueError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 1
        llm = OpenAICompatibleBackend(
            model=args.llm_model,
            base_url=args.llm_base_url,
            api_key_env=args.llm_api_key_env or None,
            input_cost_per_1m=args.llm_input_cost,
            output_cost_per_1m=args.llm_output_cost,
            timeout_s=args.llm_timeout,
        )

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
    p_eval.add_argument("--isabelle-info-dir", default=None, help="directory of worker JSON info files written by entrypoint.sh")
    p_eval.add_argument("--isabelle-session-dir", action="append", default=None, help="session directory passed to isabelle server (repeatable)")
    p_eval.add_argument("--isabelle-host", default="127.0.0.1")
    p_eval.add_argument("--isabelle-port", type=int, action="append", default=None, help="isabelle server port (repeatable for a pool)")
    p_eval.add_argument("--isabelle-password", default="")
    p_eval.add_argument("--isabelle-session", default="HOL")
    p_eval.add_argument("--scratch-dir", default=None)
    p_eval.add_argument("--container-scratch-dir", default=None)
    p_eval.add_argument("--llm-base-url", default="https://api.openai.com/v1", help="OpenAI-compatible API base URL")
    p_eval.add_argument("--llm-model", default=None, help="model name (required in live mode)")
    p_eval.add_argument("--llm-api-key-env", default="OPENAI_API_KEY", help="env var holding API key (pass '' for unauthenticated local servers)")
    p_eval.add_argument("--llm-input-cost", type=float, default=0.0, help="input token cost per 1M tokens (USD)")
    p_eval.add_argument("--llm-output-cost", type=float, default=0.0, help="output token cost per 1M tokens (USD)")
    p_eval.add_argument("--llm-timeout", type=float, default=120.0, help="HTTP timeout per LLM request in seconds")
    p_eval.set_defaults(func=_cmd_eval)

    p_rep = sub.add_parser("report", help="format a saved summary.json as Markdown")
    p_rep.add_argument("summary", help="path to summary.json")
    p_rep.set_defaults(func=_cmd_report)

    args = ap.parse_args(argv)
    return args.func(args)
