"""Command-line interface for the AI-assisted proof orchestrator & evaluator."""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from dataclasses import asdict, replace
from datetime import date
from pathlib import Path

from .check import SKELETON_DIR, THEORIES_DIR, SnippetError, check_proof, format_report, load_snippet
from .evaluate import ABLATIONS, HELD_OUT, format_markdown_report, load_suite, run_ablation_suite
from .holdout import SUITE, Suite, write_session
from .isabelle_backend import IsabelleServerBackend, IsabelleServerPool, MockIsabelleBackend
from .library import DEFAULT_IMPORTS, PROJECT_SESSION, LibraryError, evaluate_queries, load_library
from .llm_backend import OpenAICompatibleBackend, Spending
from .orchestrator import AgentLog
from .retrieval import PremiseIndex
from .server import STATE_DIR, CheckServer, ServerError, stop_servers
from .watch import (
    SESSION_PREFIX,
    broken_import,
    find_stuck,
    make_plan,
    make_server,
    snapshot,
    source_files,
    wait_for_change,
)

ROOT = Path(__file__).resolve().parent.parent.parent


def _build_live_isabelle(args: argparse.Namespace) -> IsabelleServerPool:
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

    return IsabelleServerPool(workers)


def _cmd_eval(args: argparse.Namespace) -> int:
    suite_path = Path(args.suite)
    if not suite_path.is_file():
        print(f"error: suite file not found: {suite_path}", file=sys.stderr)
        return 1

    try:
        meta, _ = load_suite(suite_path)
    except LibraryError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    if meta.get("kind") == HELD_OUT and not args.mock and args.model_cutoff is None:
        print("error: a live run on a held-out suite needs --model-cutoff", file=sys.stderr)
        return 1

    configs = ABLATIONS[args.ablation]()
    if args.configs:
        by_name = {cfg.name: cfg for cfg in configs}
        if unknown := [name for name in args.configs.split(",") if name not in by_name]:
            print(f"error: unknown configuration {', '.join(unknown)}; choose from {', '.join(by_name)}", file=sys.stderr)
            return 1
        configs = [by_name[name] for name in args.configs.split(",")]
    needs_cheap = any("cheap" in (cfg.sketcher_model, cfg.worker_model) for cfg in configs)
    if needs_cheap and not args.mock and not args.cheap_model:
        print("error: these configurations need --cheap-model", file=sys.stderr)
        return 1

    theories_dir = Path(args.theories) if args.theories else ROOT / "proofs" / "theories"
    premises = PremiseIndex.from_directory(theories_dir)

    if args.mock:
        isabelle = MockIsabelleBackend()
        llm = cheap_llm = None  # uses build_mock_llm()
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
        try:
            extra_body = json.loads(args.llm_extra_body)
            if not isinstance(extra_body, dict):
                raise ValueError("--llm-extra-body must be a JSON object")
            shared = {
                "base_url": args.llm_base_url,
                "api_key_env": args.llm_api_key_env or None,
                "timeout_s": args.llm_timeout,
                "max_tokens": args.llm_max_tokens,
                "send_sampling": not args.llm_no_sampling,
                "extra_body": extra_body,
                "spending": Spending(args.max_run_cost),
            }
            llm = OpenAICompatibleBackend(
                model=args.llm_model,
                input_cost_per_1m=args.llm_input_cost,
                output_cost_per_1m=args.llm_output_cost,
                **shared,
            )
            cheap_llm = None
            if needs_cheap:
                cheap_llm = OpenAICompatibleBackend(
                    model=args.cheap_model,
                    input_cost_per_1m=args.cheap_input_cost,
                    output_cost_per_1m=args.cheap_output_cost,
                    **shared,
                )
        except ValueError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 1

    configs = [
        replace(
            cfg,
            use_nitpick=not args.no_nitpick,
            use_sledgehammer=not args.no_sledgehammer,
            use_feedback=not args.no_feedback,
            budget=replace(
                cfg.budget,
                tool_timeout_s=args.tool_timeout,
                check_timeout_s=args.check_timeout or cfg.budget.check_timeout_s,
                max_wall_s=args.obligation_timeout or cfg.budget.max_wall_s,
            ),
        )
        for cfg in configs
    ]
    output_dir = Path(args.output) if args.output else None
    with AgentLog.start(
        kind="prover",
        task=f"eval {suite_path}" + (f" -> {output_dir}" if output_dir else ""),
        model="mock" if args.mock else args.llm_model,
        pid=os.getpid(),
    ) as log:
        print(f"agent log: {log.agent_id}", file=sys.stderr)
        summary = run_ablation_suite(
            suite_path=suite_path,
            configs=configs,
            isabelle=isabelle,
            llm=llm,
            cheap_llm=cheap_llm,
            premises=premises,
            output_dir=output_dir,
            log=log,
            model_cutoff=args.model_cutoff,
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


def _external_server(args: argparse.Namespace) -> dict | None:
    """The single server named by the connection options, or None to manage one."""
    if not args.isabelle_info_dir and not args.isabelle_port:
        return None
    worker = _build_live_isabelle(args)
    if isinstance(worker, IsabelleServerPool):
        raise ValueError("check uses one server; name a single port or worker")
    return {"host": worker.host, "port": worker.port, "password": worker.password}


def _cmd_check(args: argparse.Namespace) -> int:
    t0 = time.monotonic()
    source_dir = None
    label = "<stdin>"
    try:
        if args.file == "-":
            text = sys.stdin.read()
        else:
            path = Path(args.file)
            source_dir, label = path.resolve().parent, args.file
            text = path.read_text(encoding="utf-8")
        snippet = load_snippet(
            text,
            source_dir=source_dir,
            imports=args.imports or ("Agentic_Invariants",),
            qualified_project_imports=bool(args.isabelle_session_dir),
        )
        server = None
        if args.mock:
            backend = MockIsabelleBackend()
        else:
            server = CheckServer(
                session=args.isabelle_session,
                session_dirs=args.isabelle_session_dir or (),
                start_timeout_s=args.start_timeout,
                external=_external_server(args),
                scratch_dir=args.scratch_dir,
                container_scratch_dir=args.container_scratch_dir,
            )
            backend = server.connect()
    except (OSError, UnicodeDecodeError, ValueError, SnippetError, ServerError) as exc:
        if args.json:
            print(json.dumps({"ok": False, "status": "error", "message": str(exc)}, indent=2))
        else:
            print(f"error: {exc}", file=sys.stderr)
        return 2

    start_s = time.monotonic() - t0
    try:
        report = check_proof(
            backend,
            snippet,
            timeout_s=args.timeout,
            nitpick=args.nitpick,
            sledgehammer=args.sledgehammer,
            tool_timeout_s=args.tool_timeout,
        )
    finally:
        if server is not None:
            server.save(backend)
    report.start_s = start_s
    report.total_s += start_s
    if server is not None:
        report.server_started = server.server_started
        report.session_started = server.session_started
    print(json.dumps(report.to_dict(), indent=2) if args.json else format_report(report, label))
    return report.exit_code


def _watch_once(args: argparse.Namespace, path: Path) -> tuple[int, dict]:
    """Check the theory once. Returns the exit status and the state of the files read."""
    t0 = time.monotonic()
    before = snapshot([path])
    plan = server = None
    try:
        plan = make_plan(path, STATE_DIR / "watch")
        before = snapshot(source_files(path, plan))
        server = make_server(plan, start_timeout_s=args.start_timeout)
        server.stop_other_sessions(SESSION_PREFIX)
        print(f"checking {plan.snippet.theory} on {len(plan.imports)} saved import(s)", file=sys.stderr)
        backend = server.connect()
    except (OSError, UnicodeDecodeError, ValueError, ServerError) as exc:
        cause = None
        if server is not None and "Session build failed" in str(exc):
            cause = broken_import(server.isabelle_command(), plan)
        message = str(cause or exc)
        if args.json:
            print(json.dumps({"ok": False, "status": "error", "message": message}, indent=2), flush=True)
        else:
            print(f"error: {message}", file=sys.stderr)
        return 2, before

    start_s = time.monotonic() - t0

    def stuck_commands() -> list[tuple[int, str]]:
        return find_stuck(
            server.isabelle_command(), plan, limit_s=args.command_timeout, deadline_s=args.timeout
        )

    try:
        report = check_proof(
            backend,
            plan.snippet,
            timeout_s=args.timeout,
            nitpick=args.nitpick,
            sledgehammer=args.sledgehammer,
            tool_timeout_s=args.tool_timeout,
            stall_s=args.command_timeout,
            find_stuck=stuck_commands,
        )
    finally:
        server.save(backend)
    report.start_s = start_s
    report.total_s += start_s
    report.server_started = server.server_started
    report.session_started = server.session_started
    if plan.unproved:
        report.notes.append(f"imports with an unfinished proof: {', '.join(plan.unproved)}")
    if args.json:
        print(json.dumps(report.to_dict(), indent=2), flush=True)
    else:
        print(format_report(report, str(path)), flush=True)
    return report.exit_code, before


def _cmd_watch(args: argparse.Namespace) -> int:
    path = Path(args.theory)
    if not path.suffix and not path.is_file():
        found = [d / f"{path.name}.thy" for d in (THEORIES_DIR, SKELETON_DIR)]
        path = next((p for p in found if p.is_file()), path)
    if not path.is_file():
        message = f"no theory {args.theory!r}"
        if args.json:
            print(json.dumps({"ok": False, "status": "error", "message": message}, indent=2), flush=True)
        else:
            print(f"error: {message}", file=sys.stderr)
        return 2
    status = 0
    try:
        while True:
            status, before = _watch_once(args, path)
            if args.once:
                return status
            print("waiting for a change (Ctrl-C to stop)", file=sys.stderr)
            wait_for_change(before)
    except KeyboardInterrupt:
        return status


def _cmd_stop_server(args: argparse.Namespace) -> int:
    stopped = stop_servers()
    print(f"stopped: {', '.join(stopped)}" if stopped else "no server was running")
    return 0


def _missing_message(missing: tuple[str, ...]) -> str:
    names = " ".join(missing)
    return f"sources not downloaded: {names} (run scripts/fetch-proof-sources.sh {names})"


def _cmd_search(args: argparse.Namespace) -> int:
    try:
        library = load_library(rebuild=args.rebuild)
        check = library.availability(args.session, args.imports or DEFAULT_IMPORTS)
    except (OSError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    if library.missing:
        print(f"warning: {_missing_message(library.missing)}", file=sys.stderr)
    keep = (lambda p: check(p).status == "imported") if args.available else None
    found = library.index.search(args.query, top_k=args.top, keep=keep)
    if args.json:
        rows = [{**asdict(p), "availability": asdict(check(p))} for p in found]
        print(json.dumps(rows, indent=2))
    else:
        for p in found:
            where = f", in locale {p.locale}" if p.locale else ""
            print(f"{p.name}  ({p.kind}{where})  {p.file}:{p.line}")
            print(f"    {check(p).describe()}")
            statement = " ".join(p.statement.split())
            print(f"    {statement[:397] + '...' if len(statement) > 400 else statement}")
        if not found:
            print("no matching facts")
    return 0 if found else 1


def _cmd_search_eval(args: argparse.Namespace) -> int:
    try:
        library = load_library()
        result = evaluate_queries(library, Path(args.suite), top_k=args.top)
    except (OSError, KeyError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps(result, indent=2))
        return 0
    for row in result["queries"]:
        rank = "skipped" if row["skipped"] else (row["rank"] or ">100")
        print(f"{row['id']:<8} {rank!s:>7}  {row['name']}")
    share = f" ({result['hits'] / result['asked']:.0%})" if result["asked"] else ""
    print(f"found in the top {result['top_k']}: {result['hits']} of {result['asked']}{share}")
    if result["skipped"]:
        print(f"{result['skipped']} skipped; {_missing_message(library.missing)}")
    return 0


def _cmd_holdout(args: argparse.Namespace) -> int:
    try:
        suite = Suite(Path(args.suite))
        errors = suite.register_errors()
        if not args.register_only and not errors:
            errors += [error for item in suite.items() for error in suite.item_errors(item)]
            errors += suite.baseline_errors(map(Path, args.baseline or ()))
            if args.write and not errors:
                written = write_session(suite, Path(args.write))
                print(f"wrote {written} theories and a ROOT to {args.write}")
    except (OSError, KeyError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    for error in errors:
        print(error)
    if errors:
        return 1
    print(f"ok: {len(suite.entries)} held-out lemmas")
    if not args.register_only and not args.baseline:
        print("not checked against older sources: pass --baseline <directory>")
    return 0


def _positive(kind):
    def parse(value: str):
        number = kind(value)
        if number <= 0:
            raise argparse.ArgumentTypeError("must be greater than zero")
        return number

    return parse


def _add_isabelle_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--isabelle-info-dir", default=None, help="directory of worker JSON info files written by entrypoint.sh")
    parser.add_argument("--isabelle-session-dir", action="append", default=None, help="session directory passed to isabelle server (repeatable)")
    parser.add_argument("--isabelle-host", default="127.0.0.1")
    parser.add_argument("--isabelle-port", type=int, action="append", default=None, help="isabelle server port (repeatable for a pool)")
    parser.add_argument("--isabelle-password", default="")
    parser.add_argument("--isabelle-session", default="HOL")
    parser.add_argument("--scratch-dir", default=None)
    parser.add_argument("--container-scratch-dir", default=None)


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
    _add_isabelle_arguments(p_eval)
    p_eval.add_argument("--llm-base-url", default="https://api.openai.com/v1", help="OpenAI-compatible API base URL")
    p_eval.add_argument("--llm-model", default=None, help="model name (required in live mode)")
    p_eval.add_argument("--llm-api-key-env", default="OPENAI_API_KEY", help="env var holding API key (pass '' for unauthenticated local servers)")
    p_eval.add_argument("--llm-input-cost", type=float, default=0.0, help="input token cost per 1M tokens (USD)")
    p_eval.add_argument("--llm-output-cost", type=float, default=0.0, help="output token cost per 1M tokens (USD)")
    p_eval.add_argument("--llm-timeout", type=float, default=120.0, help="HTTP timeout per LLM request in seconds")
    p_eval.add_argument("--llm-max-tokens", type=_positive(int), default=None, help="most tokens a reply may use, reasoning included")
    p_eval.add_argument("--llm-no-sampling", action="store_true", help="leave temperature and seed out of requests, for models that reject them")
    p_eval.add_argument("--llm-extra-body", default="{}", help="JSON object merged into each request, such as provider routing")
    p_eval.add_argument("--ablation", choices=sorted(ABLATIONS), default="default", help="set of configurations to compare (default: default)")
    p_eval.add_argument("--configs", default=None, metavar="NAME,...", help="run only these configurations of the set, in this order")
    p_eval.add_argument("--cheap-model", default=None, help="second model, for configurations that route work to a cheap model; shares the other --llm options")
    p_eval.add_argument("--cheap-input-cost", type=float, default=0.0, help="its input token cost per 1M tokens (USD)")
    p_eval.add_argument("--cheap-output-cost", type=float, default=0.0, help="its output token cost per 1M tokens (USD)")
    p_eval.add_argument("--check-timeout", type=_positive(float), default=None, help="time limit for each Isabelle check in seconds (default: 30)")
    p_eval.add_argument("--obligation-timeout", type=_positive(float), default=None, help="start no more attempts on an obligation after this many seconds (default: set by the configuration)")
    p_eval.add_argument("--max-run-cost", type=_positive(float), default=None, help="stop the run before it can spend more than this (USD); needs both prices and --llm-max-tokens")
    p_eval.add_argument("--tool-timeout", type=_positive(int), default=10, help="time limit for each Nitpick or Sledgehammer call in seconds (default: 10)")
    p_eval.add_argument("--no-nitpick", action="store_true", help="disable automatic Nitpick checks on Sketcher claims")
    p_eval.add_argument("--no-sledgehammer", action="store_true", help="disable automatic Sledgehammer hints on unclosed subgoals")
    p_eval.add_argument("--no-feedback", action="store_true", help="disable feeding prior attempt diagnostics into retry prompts")
    p_eval.add_argument("--model-cutoff", type=date.fromisoformat, default=None, metavar="YYYY-MM-DD", help="end of the model's training data, as its provider states it (required for a live run on a held-out suite)")
    p_eval.set_defaults(func=_cmd_eval)

    p_rep = sub.add_parser("report", help="format a saved summary.json as Markdown")
    p_rep.add_argument("summary", help="path to summary.json")
    p_rep.set_defaults(func=_cmd_report)

    p_check = sub.add_parser(
        "check",
        help="check one proof snippet and report errors, remaining goals and tool results",
        description="Exit status: 0 checked, 1 rejected, 2 usage or server error, 3 timed out.",
    )
    p_check.add_argument("file", help="theory file or fragment to check, or - for standard input")
    p_check.add_argument("--json", action="store_true", help="emit the report as JSON")
    p_check.add_argument("--nitpick", action="store_true", help="search for a counterexample to each open goal")
    p_check.add_argument("--sledgehammer", action="store_true", help="search for a proof of each open goal")
    p_check.add_argument("--timeout", type=_positive(float), default=60.0, help="time limit for the check in seconds (default: 60)")
    p_check.add_argument("--tool-timeout", type=_positive(int), default=30, help="time limit for each tool on each goal in seconds (default: 30)")
    p_check.add_argument("--start-timeout", type=_positive(float), default=300.0, help="time limit for starting the server and session in seconds (default: 300)")
    p_check.add_argument("--imports", action="append", default=None, help="theory imported by a fragment without a header (repeatable; default: Agentic_Invariants)")
    p_check.add_argument("--mock", action="store_true", help="use the offline MockIsabelleBackend")
    _add_isabelle_arguments(p_check)
    p_check.set_defaults(func=_cmd_check)

    p_watch = sub.add_parser(
        "watch",
        help="check a theory each time it changes, keeping its imports in saved heaps",
        description="Exit status, for the last check: 0 checked, 1 rejected, 2 usage or server error, 3 stuck.",
    )
    p_watch.add_argument("theory", help="theory file, or the name of a theory in proofs/theories or its skeleton")
    p_watch.add_argument("--once", action="store_true", help="check once and exit")
    p_watch.add_argument("--command-timeout", type=_positive(float), default=10.0, help="stop when no command has finished for this many seconds (default: 10)")
    p_watch.add_argument("--timeout", type=_positive(float), default=300.0, help="seconds allowed for a whole check (default: 300)")
    p_watch.add_argument("--start-timeout", type=_positive(float), default=1800.0, help="seconds allowed for building the imports (default: 1800)")
    p_watch.add_argument("--nitpick", action="store_true", help="look for counterexamples to open goals")
    p_watch.add_argument("--sledgehammer", action="store_true", help="look for proofs of open goals")
    p_watch.add_argument("--tool-timeout", type=_positive(int), default=30, help="seconds for each tool on each goal (default: 30)")
    p_watch.add_argument("--json", action="store_true", help="emit each report as JSON")
    p_watch.set_defaults(func=_cmd_watch)

    p_stop = sub.add_parser("stop-server", help="stop the Isabelle server started by check or watch")
    p_stop.set_defaults(func=_cmd_stop_server)

    p_search = sub.add_parser(
        "search",
        help="search the project, l4v and the AFP for facts",
        description="Exit status: 0 facts found, 1 none found, 2 usage or source error.",
    )
    p_search.add_argument("query", help="words, constants or a statement to search for")
    p_search.add_argument("-k", "--top", type=_positive(int), default=8, help="number of results (default: 8)")
    p_search.add_argument("--session", default=PROJECT_SESSION, help=f"session the proof is in (default: {PROJECT_SESSION})")
    p_search.add_argument("--imports", action="append", default=None, help="theory the proof imports (repeatable; default: Agentic_Invariants)")
    p_search.add_argument("--available", action="store_true", help="show only facts the proof can already use")
    p_search.add_argument("--rebuild", action="store_true", help="rebuild the saved index")
    p_search.add_argument("--json", action="store_true", help="emit the results as JSON")
    p_search.set_defaults(func=_cmd_search)

    p_seval = sub.add_parser("search-eval", help="measure search on known-item queries")
    p_seval.add_argument("--suite", default=str(ROOT / "benchmarks" / "retrieval" / "known_items.toml"))
    p_seval.add_argument("-k", "--top", type=_positive(int), default=8)
    p_seval.add_argument("--json", action="store_true")
    p_seval.set_defaults(func=_cmd_search_eval)

    p_hold = sub.add_parser("holdout", help="check the held-out benchmark for contamination")
    p_hold.add_argument("--suite", default=str(SUITE))
    p_hold.add_argument("--register-only", action="store_true", help="run only the checks that need no sources")
    p_hold.add_argument("--baseline", action="append", metavar="DIR", help="older sources in which no held-out lemma may appear (repeatable)")
    p_hold.add_argument("--write", metavar="DIR", help="write every lemma with its authors' proof, for isabelle build")
    p_hold.set_defaults(func=_cmd_holdout)

    args = ap.parse_args(argv)
    return args.func(args)
