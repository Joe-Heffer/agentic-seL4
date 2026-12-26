"""Unit tests for the AI-assisted proof orchestrator and evaluator."""

from __future__ import annotations

import contextlib
import http.server
import io
import json
import os
import socket
import sqlite3
import sys
import tempfile
import threading
import unittest
from datetime import date
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "proofs"))
sys.path.append(str(ROOT))

import audit  # noqa: E402
from agentlog import AgentLog, load_status  # noqa: E402
from prover import (  # noqa: E402
    Budget,
    FailureCategory,
    IsabelleServerBackend,
    IsabelleServerPool,
    LLMResponse,
    MockIsabelleBackend,
    Obligation,
    OpenAICompatibleBackend,
    Orchestrator,
    OrchestratorConfig,
    PremiseIndex,
    RunStore,
    ScriptedLLMBackend,
    assemble_theory,
    classify_failure,
    default_ablation_configs,
    format_markdown_report,
    format_retry_diagnostics,
    pass_at_k,
    run_ablation_suite,
    write_provenance,
)
from prover.isabelle_backend import CheckResult, _merge_tool_findings  # noqa: E402
from prover.isabelle_tools import (  # noqa: E402
    IsabelleMessage,
    OpenProof,
    char_to_symbol_offset,
    find_open_proofs,
)
from prover.evaluate import factor_ablation_configs  # noqa: E402
from prover.llm_backend import BudgetExhausted, LLMCallError, Spending  # noqa: E402
from prover.orchestrator import AttemptRecord  # noqa: E402


def setUpModule():
    # Commands under test must not write to the developer's own agent log.
    tmp = tempfile.TemporaryDirectory()
    unittest.addModuleCleanup(tmp.cleanup)
    unittest.enterModuleContext(mock.patch.dict(os.environ, {"AGENTLOG_DIR": tmp.name}))


class FailureTaxonomyTests(unittest.TestCase):
    def test_classifies_all_diagnostic_buckets(self):
        self.assertEqual(
            classify_failure(["Outer syntax error: unexpected end of input"]),
            FailureCategory.SYNTAX_ERROR.value,
        )
        self.assertEqual(
            classify_failure(["Undefined fact: foo_lemma"]),
            FailureCategory.UNKNOWN_FACT.value,
        )
        self.assertEqual(
            classify_failure(["Type unification failed: Clash of types"]),
            FailureCategory.TYPE_ERROR.value,
        )
        self.assertEqual(
            classify_failure([], nitpick_counterexample="Nitpick found a counterexample"),
            FailureCategory.NITPICK_COUNTEREXAMPLE.value,
        )
        self.assertEqual(
            classify_failure(["Failed to apply proof method"]),
            FailureCategory.TIMEOUT_OR_UNCLOSED.value,
        )
        self.assertEqual(
            classify_failure([], timed_out=True),
            FailureCategory.TIMEOUT_OR_UNCLOSED.value,
        )
        self.assertEqual(
            classify_failure([], audit_errors=["audit: forbidden token 'axiomatization'"]),
            FailureCategory.AUDIT_FAILURE.value,
        )
        self.assertEqual(
            classify_failure(["Something completely unexpected"]),
            FailureCategory.OTHER.value,
        )


class RetrievalTests(unittest.TestCase):
    def test_indexes_real_repository_theories(self):
        idx = PremiseIndex.from_directory(ROOT / "proofs" / "theories")
        self.assertGreaterEqual(len(idx.premises), 8)

        admits_hits = [p.name for p in idx.search("admits obj lbl", top_k=3)]
        self.assertIn("admits", admits_hits)

        descends_hits = [p.name for p in idx.search("descends s cid orig", top_k=3)]
        self.assertIn("descends", descends_hits)

        flow_hits = [p.name for p in idx.search("inv_flow_admissible o_clearance p_taint", top_k=5)]
        self.assertIn("inv_flow_admissible", flow_hits)


class OrchestratorTests(unittest.TestCase):
    def test_parallel_best_of_n_and_sqlite_store(self):
        ob = Obligation(
            id="T-01",
            name="test_lemma",
            theory="Agentic_Model",
            statement='lemma test_lemma: "admits obj {}"',
            difficulty="easy",
        )

        def handler(role: str, strategy: str, prompt: str, temperature: float, seed: int | None) -> LLMResponse:
            if strategy == "induction":
                return LLMResponse(text="by (auto simp: admits_def)", model="m-win", cost_usd=0.01, elapsed_s=0.002)
            return LLMResponse(text="MOCK_UNCLOSED by simp", model="m-lose", cost_usd=0.005, elapsed_s=0.001)

        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "runs.sqlite"
            jsonl = Path(tmp) / "attempts.jsonl"
            store = RunStore(db)
            cfg = OrchestratorConfig(
                name="parallel-test",
                strategies=("simp_auto", "blast_force", "induction", "sledgehammer_isar"),
                max_workers=4,
                use_sketcher=False,
                budget=Budget(max_attempts=4, max_cost_usd=1.0),
            )
            store.record_run("r1", cfg)
            orch = Orchestrator(
                isabelle=MockIsabelleBackend(),
                llm=ScriptedLLMBackend(handler),
                config=cfg,
                store=store,
            )
            res = orch.prove("r1", ob)
            self.assertEqual(res.status, "proved")
            self.assertEqual(res.winning_strategy, "induction")
            self.assertEqual(res.winning_model, "m-win")
            self.assertEqual(len(res.attempts), 4)

            exported = store.export_attempts_jsonl("r1", jsonl)
            self.assertEqual(exported, 4)
            rows = [json.loads(line) for line in jsonl.read_text(encoding="utf-8").splitlines()]
            self.assertEqual(sum(1 for r in rows if r["ok"]), 1)
            store.close()

    def test_budget_caps_stop_execution(self):
        ob = Obligation(id="T-02", name="hard", theory="T", statement='lemma hard: "True"')
        calls = {"n": 0}

        def handler(role: str, strategy: str, prompt: str, temperature: float, seed: int | None) -> LLMResponse:
            calls["n"] += 1
            return LLMResponse(text="MOCK_UNCLOSED by simp", model="m", cost_usd=0.20)

        cfg = OrchestratorConfig(
            name="budget-cap",
            strategies=("simp_auto",),
            max_workers=1,
            use_sketcher=False,
            budget=Budget(max_attempts=10, max_cost_usd=0.35),
        )
        orch = Orchestrator(isabelle=MockIsabelleBackend(), llm=ScriptedLLMBackend(handler), config=cfg)
        res = orch.prove("rb", ob)
        self.assertEqual(res.status, "needs_human")
        self.assertEqual(calls["n"], 2)  # 0.20 + 0.20 >= 0.35 stops wave 3
        self.assertIsNotNone(res.escalation)
        self.assertEqual(res.escalation["failure_breakdown"], {"timeout_or_unclosed": 2})

    def test_audit_gate_rejects_sorry_and_axioms(self):
        ob = Obligation(id="T-03", name="cheat", theory="T", statement='lemma cheat: "True"')

        def handler(role: str, strategy: str, prompt: str, temperature: float, seed: int | None) -> LLMResponse:
            if strategy == "simp_auto":
                return LLMResponse(text="by simp sorry", model="m", cost_usd=0.01)
            return LLMResponse(text="axiomatization bad :: nat by simp", model="m", cost_usd=0.01)

        cfg = OrchestratorConfig(
            name="audit-test",
            strategies=("simp_auto", "blast_force"),
            max_workers=2,
            use_sketcher=False,
            budget=Budget(max_attempts=2, max_cost_usd=1.0),
        )
        orch = Orchestrator(isabelle=MockIsabelleBackend(), llm=ScriptedLLMBackend(handler), config=cfg)
        res = orch.prove("ra", ob)
        self.assertEqual(res.status, "needs_human")
        self.assertTrue(all(a.failure_category == FailureCategory.AUDIT_FAILURE.value for a in res.attempts))

    def test_write_provenance_passes_audit_validator(self):
        with tempfile.TemporaryDirectory() as tmp:
            prov_path = Path(tmp) / "thm-01.toml"
            write_provenance(
                prov_path,
                theorem="admits_none",
                model="mock-worker",
                prompt='Prove "admits_none"\nusing admits_def',
                recorded_date=date(2026, 12, 20),
                cost_usd=0.0123,
                human_minutes=2.5,
            )
            data, errs = audit.validate_provenance_file(prov_path, "thm-01.toml")
            self.assertEqual(errs, [])
            self.assertIsNotNone(data)
            self.assertEqual(data["theorem"], "admits_none")
            self.assertEqual(data["date"], date(2026, 12, 20))


class EvaluationTests(unittest.TestCase):
    def test_pass_at_k_math(self):
        self.assertAlmostEqual(pass_at_k(4, 0, 1), 0.0)
        self.assertAlmostEqual(pass_at_k(4, 4, 1), 1.0)
        self.assertAlmostEqual(pass_at_k(4, 1, 1), 0.25)
        self.assertAlmostEqual(pass_at_k(4, 1, 4), 1.0)
        self.assertAlmostEqual(pass_at_k(4, 2, 2), 1.0 - (1 / 6))

    def test_ablation_suite_end_to_end(self):
        suite_path = ROOT / "benchmarks" / "proving" / "dev_suite.toml"
        premises = PremiseIndex.from_directory(ROOT / "proofs" / "theories")
        configs = default_ablation_configs()
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "out"
            summary = run_ablation_suite(
                suite_path=suite_path,
                configs=configs,
                premises=premises,
                output_dir=out_dir,
            )
            self.assertEqual(len(summary["experiments"]), 3)
            by_name = {e["name"]: e for e in summary["experiments"]}
            self.assertGreater(
                by_name["parallel_4_no_rag"]["solved"],
                by_name["single_no_rag"]["solved"],
            )
            self.assertGreater(
                by_name["sketcher_parallel_4_rag"]["solved"],
                by_name["parallel_4_no_rag"]["solved"],
            )
            self.assertEqual(by_name["sketcher_parallel_4_rag"]["solved"], 9)
            self.assertTrue((out_dir / "summary.json").is_file())
            self.assertTrue((out_dir / "runs.sqlite").is_file())
            self.assertTrue((out_dir / "sketcher_parallel_4_rag.attempts.jsonl").is_file())

            md = format_markdown_report(summary)
            self.assertIn("Ablation report:", md)
            self.assertIn("sketcher_parallel_4_rag", md)
            self.assertIn("Failure taxonomy", md)

    def test_rerun_keeps_the_earlier_attempts(self):
        suite_path = ROOT / "benchmarks" / "proving" / "dev_suite.toml"
        with tempfile.TemporaryDirectory() as tmp:
            for _ in range(2):
                run_ablation_suite(
                    suite_path=suite_path,
                    configs=default_ablation_configs()[:1],
                    output_dir=Path(tmp),
                )
            conn = sqlite3.connect(Path(tmp) / "runs.sqlite")
            self.addCleanup(conn.close)
            self.assertEqual(conn.execute("SELECT count(*) FROM runs").fetchone(), (2,))
            self.assertEqual(conn.execute("SELECT count(*) FROM attempts").fetchone(), (18,))


class AgentLogTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def test_log_totals_match_the_summary(self):
        log = AgentLog.start(kind="prover", task="t", directory=self.dir)
        summary = run_ablation_suite(
            suite_path=ROOT / "benchmarks" / "proving" / "dev_suite.toml",
            configs=default_ablation_configs(),
            log=log,
        )
        status = load_status(self.dir, log.agent_id)
        experiments = summary["experiments"]
        self.assertEqual((status.done, status.total), (27, 27))
        self.assertEqual(status.attempts, sum(e["attempts_total"] for e in experiments))
        self.assertAlmostEqual(status.cost_usd, sum(e["total_cost_usd"] for e in experiments), places=5)
        self.assertEqual(status.needs_human, sum(len(e["escalations"]) for e in experiments))
        self.assertEqual(status.in_flight, [])

    def test_crashed_attempt_is_logged_with_its_cost(self):
        class BrokenIsabelle:
            def check_snippet(self, *args, **kwargs):
                raise ConnectionError("server went away")

        log = AgentLog.start(kind="prover", task="t", directory=self.dir)
        llm = ScriptedLLMBackend(
            lambda *args: LLMResponse(text="by auto", model="m", prompt_tokens=7, cost_usd=0.5)
        )
        orch = Orchestrator(
            isabelle=BrokenIsabelle(),
            llm=llm,
            config=OrchestratorConfig(use_sketcher=False, max_workers=1),
            log=log,
        )
        with self.assertRaises(ConnectionError):
            orch.prove("r", Obligation(id="o", name="n", theory="T", statement="lemma n: True"))
        status = load_status(self.dir, log.agent_id)
        self.assertEqual(status.failures, {"exception": 1})
        self.assertEqual((status.cost_usd, status.tokens), (0.5, 7))


class IsabelleServerBackendTests(unittest.TestCase):
    def _start_fake_server(self, seen_commands: list[tuple[str, dict]]):
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))
        srv.listen(8)
        host, port = srv.getsockname()
        stop_evt = threading.Event()
        lock = threading.Lock()

        def handle_conn(conn: socket.socket) -> None:
            with conn:
                rfile = conn.makefile("rb")
                pw = rfile.readline().decode("utf-8").strip()
                if pw != "secret":
                    conn.sendall(b'ERROR {"message":"bad password"}\n')
                    return
                conn.sendall(b'OK {"isabelle_id":"fake"}\n')
                while True:
                    line = rfile.readline()
                    if not line:
                        break
                    cmd, _, rest = line.decode("utf-8").strip().partition(" ")
                    args = json.loads(rest) if rest else {}
                    with lock:
                        seen_commands.append((cmd, args))
                    if cmd == "session_start":
                        conn.sendall(b'OK {"task":"t1"}\n')
                        conn.sendall(b'NOTE {"task":"t1","message":"building session"}\n')
                        conn.sendall(b'FINISHED {"task":"t1","session_id":"sid-1"}\n')
                    elif cmd == "use_theories":
                        conn.sendall(b'OK {"task":"t2"}\n')
                        conn.sendall(b'NOTE {"task":"t2","message":"checking theory"}\n')
                        conn.sendall(
                            b'FINISHED {"task":"t2","ok":true,"errors":[],"nodes":[{"messages":[]}]}\n'
                        )
                    elif cmd == "session_stop":
                        conn.sendall(b'OK {"task":"t3"}\n')
                        conn.sendall(b'FINISHED {"task":"t3","ok":true}\n')
                        break

        def serve() -> None:
            srv.settimeout(0.1)
            while not stop_evt.is_set():
                try:
                    conn, _ = srv.accept()
                except TimeoutError:
                    continue
                except OSError:
                    break
                t = threading.Thread(target=handle_conn, args=(conn,), daemon=True)
                t.start()

        thread = threading.Thread(target=serve, daemon=True)
        thread.start()
        return srv, host, port, stop_evt, thread

    def test_async_protocol_scratch_mapping_and_session_stop(self):
        seen: list[tuple[str, dict]] = []
        srv, host, port, stop_evt, thread = self._start_fake_server(seen)
        try:
            with tempfile.TemporaryDirectory() as tmp:
                backend = IsabelleServerBackend(
                    host=host,
                    port=port,
                    password="secret",
                    session="Agentic_seL4",
                    session_dirs=("/opt/agentic-sel4/theories",),
                    options=("quick_and_dirty=false",),
                    scratch_dir=tmp,
                    container_scratch_dir="/scratch",
                )
                res = backend.check_snippet("Scratch", "theory Scratch imports Main begin\nend\n")
                self.assertTrue(res.ok, res.errors)
        finally:
            stop_evt.set()
            srv.close()
            thread.join(timeout=2)

        cmds = [c for c, _ in seen]
        self.assertEqual(cmds, ["session_start", "use_theories", "session_stop"])
        start_args = seen[0][1]
        self.assertEqual(start_args["session"], "Agentic_seL4")
        self.assertEqual(start_args["dirs"], ["/opt/agentic-sel4/theories"])
        self.assertEqual(start_args["options"], ["quick_and_dirty=false"])
        use_args = seen[1][1]
        self.assertTrue(use_args["master_dir"].startswith("/scratch/agentic_isa_"))
        self.assertEqual(seen[2][1]["session_id"], "sid-1")

    def test_server_pool_round_robin_parallel(self):
        seen1: list[tuple[str, dict]] = []
        seen2: list[tuple[str, dict]] = []
        srv1, h1, p1, stop1, t1 = self._start_fake_server(seen1)
        srv2, h2, p2, stop2, t2 = self._start_fake_server(seen2)
        try:
            pool = IsabelleServerPool(
                [
                    IsabelleServerBackend(host=h1, port=p1, password="secret"),
                    IsabelleServerBackend(host=h2, port=p2, password="secret"),
                ]
            )
            results = []
            threads = []
            res_lock = threading.Lock()

            def worker(idx: int) -> None:
                r = pool.check_snippet(f"T{idx}", "theory T imports Main begin\nend\n")
                with res_lock:
                    results.append(r)

            for i in range(4):
                th = threading.Thread(target=worker, args=(i,))
                threads.append(th)
                th.start()
            for th in threads:
                th.join(timeout=5)

            self.assertEqual(len(results), 4)
            self.assertTrue(all(r.ok for r in results))
            self.assertEqual(sum(1 for c, _ in seen1 if c == "use_theories"), 2)
            self.assertEqual(sum(1 for c, _ in seen2 if c == "use_theories"), 2)
        finally:
            stop1.set()
            stop2.set()
            srv1.close()
            srv2.close()
            t1.join(timeout=2)
            t2.join(timeout=2)


class LiveCLITests(unittest.TestCase):
    def _start_fake_llm(self, seen_auth: list[str | None]):
        class Handler(http.server.BaseHTTPRequestHandler):
            def do_POST(self):
                length = int(self.headers.get("Content-Length", "0"))
                _ = self.rfile.read(length)
                seen_auth.append(self.headers.get("Authorization"))
                body = json.dumps(
                    {
                        "model": "local-prover",
                        "choices": [{"message": {"content": "by simp"}}],
                        "usage": {"prompt_tokens": 12, "completion_tokens": 4},
                    }
                ).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, format, *args):  # noqa: A002
                return

        httpd = http.server.HTTPServer(("127.0.0.1", 0), Handler)
        host, port = httpd.server_address
        thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        thread.start()
        return httpd, f"http://{host}:{port}/v1", thread

    def test_unauthenticated_openai_compatible_backend(self):
        seen_auth: list[str | None] = []
        httpd, base_url, thread = self._start_fake_llm(seen_auth)
        try:
            backend = OpenAICompatibleBackend(
                model="local-prover",
                base_url=base_url,
                api_key_env=None,
            )
            resp = backend.generate(role="worker", strategy="simp_auto", prompt="prove trivial")
            self.assertEqual(resp.text, "by simp")
            self.assertEqual(resp.model, "local-prover")
            self.assertEqual(seen_auth, [None])
        finally:
            httpd.shutdown()
            httpd.server_close()
            thread.join(timeout=2)

    def test_cli_live_mode_with_info_dir_and_local_llm(self):
        from prover import cli

        isa_helper = IsabelleServerBackendTests()
        seen1: list[tuple[str, dict]] = []
        seen2: list[tuple[str, dict]] = []
        seen_auth: list[str | None] = []
        srv1, _h1, p1, stop1, t1 = isa_helper._start_fake_server(seen1)
        srv2, _h2, p2, stop2, t2 = isa_helper._start_fake_server(seen2)
        httpd, base_url, http_thread = self._start_fake_llm(seen_auth)
        try:
            with tempfile.TemporaryDirectory() as tmp:
                tmp_path = Path(tmp)
                info_dir = tmp_path / "info"
                info_dir.mkdir()
                (info_dir / "worker-0.json").write_text(
                    json.dumps({"name": "w0", "host": "0.0.0.0", "port": p1, "password": "secret"}),
                    encoding="utf-8",
                )
                (info_dir / "worker-1.json").write_text(
                    json.dumps({"name": "w1", "host": "127.0.0.1", "port": p2, "password": "secret"}),
                    encoding="utf-8",
                )
                suite = tmp_path / "mini.toml"
                suite.write_text(
                    '[suite]\nname = "mini"\n\n'
                    '[[obligation]]\n'
                    'id = "M-01"\n'
                    'name = "trivial_ok"\n'
                    'theory = "Agentic_Model"\n'
                    'statement = \'lemma trivial_ok: "True"\'\n',
                    encoding="utf-8",
                )
                out_dir = tmp_path / "out"
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = cli.main(
                        [
                            "eval",
                            "--suite",
                            str(suite),
                            "--isabelle-info-dir",
                            str(info_dir),
                            "--isabelle-session",
                            "Agentic_seL4",
                            "--llm-base-url",
                            base_url,
                            "--llm-model",
                            "local-prover",
                            "--llm-api-key-env",
                            "",
                            "--output",
                            str(out_dir),
                            "--json",
                        ]
                    )
                self.assertEqual(rc, 0)
                summary = json.loads((out_dir / "summary.json").read_text(encoding="utf-8"))
                self.assertEqual(len(summary["experiments"]), 3)
                self.assertTrue(all(a is None for a in seen_auth))
                total_checks = sum(1 for c, _ in seen1 if c == "use_theories") + sum(
                    1 for c, _ in seen2 if c == "use_theories"
                )
                self.assertGreaterEqual(total_checks, 2)
                self.assertGreaterEqual(sum(1 for c, _ in seen1 if c == "use_theories"), 1)
                self.assertGreaterEqual(sum(1 for c, _ in seen2 if c == "use_theories"), 1)
        finally:
            stop1.set()
            stop2.set()
            srv1.close()
            srv2.close()
            t1.join(timeout=2)
            t2.join(timeout=2)
            httpd.shutdown()
            httpd.server_close()
            http_thread.join(timeout=2)

    def test_cli_live_mode_missing_args_returns_error(self):
        from prover import cli

        with tempfile.TemporaryDirectory() as tmp:
            suite = Path(tmp) / "s.toml"
            suite.write_text('[suite]\nname = "s"\n', encoding="utf-8")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc1 = cli.main(["eval", "--suite", str(suite)])
            self.assertEqual(rc1, 1)
            self.assertIn("error:", err.getvalue())

            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                rc2 = cli.main(["eval", "--suite", str(suite), "--isabelle-port", "9999"])
            self.assertEqual(rc2, 1)
            self.assertIn("--llm-model", err2.getvalue())


class LiveModelClientTests(unittest.TestCase):
    """The client's handling of replies, failures and the run's spending limit."""

    def _serve(self, replies: list[tuple[int, dict]]):
        """Answer each request with the next reply, repeating the last one."""
        seen: list[dict] = []
        lock = threading.Lock()

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_POST(self):
                payload = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
                with lock:
                    status, reply = replies[min(len(seen), len(replies) - 1)]
                    seen.append(payload)
                body = json.dumps(reply).encode("utf-8")
                self.send_response(status)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, format, *args):  # noqa: A002
                return

        httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(thread.join, 2)
        self.addCleanup(httpd.server_close)
        self.addCleanup(httpd.shutdown)
        return f"http://127.0.0.1:{httpd.server_address[1]}/v1", seen

    @staticmethod
    def _reply(text: str | None = "by simp", finish: str = "stop", **usage) -> dict:
        return {
            "model": "m",
            "choices": [{"message": {"content": text}, "finish_reason": finish}],
            "usage": {"prompt_tokens": 100, "completion_tokens": 1000, **usage},
        }

    def _backend(self, url: str, **kwargs) -> OpenAICompatibleBackend:
        settings = {"input_cost_per_1m": 4.0, "output_cost_per_1m": 20.0, "max_tokens": 1000}
        return OpenAICompatibleBackend(
            model="m", base_url=url, api_key_env=None, **{**settings, **kwargs}
        )

    @staticmethod
    def _ask(backend: OpenAICompatibleBackend):
        return backend.generate(role="worker", strategy="s", prompt="p", temperature=0.3, seed=1)

    def test_sampling_parameters_can_be_left_out(self):
        url, seen = self._serve([(200, self._reply())])
        self._ask(self._backend(url))
        self._ask(self._backend(url, send_sampling=False, extra_body={"provider": {"order": ["x"]}}))
        self.assertEqual((seen[0]["temperature"], seen[0]["seed"]), (0.3, 1))
        self.assertNotIn("temperature", seen[1])
        self.assertNotIn("seed", seen[1])
        self.assertEqual(seen[1]["provider"], {"order": ["x"]})
        self.assertEqual(seen[1]["max_tokens"], 1000)

    def test_markdown_fences_are_removed(self):
        url, _ = self._serve([(200, self._reply("Here it is:\n```isabelle\nby simp\n```\nDone."))])
        self.assertEqual(self._ask(self._backend(url)).text, "by simp")

    def test_the_cost_charged_by_the_provider_is_used_when_higher(self):
        url, _ = self._serve([(200, self._reply()), (200, self._reply(cost=0.5))])
        backend = self._backend(url)
        self.assertAlmostEqual(self._ask(backend).cost_usd, 0.0204)
        self.assertAlmostEqual(self._ask(backend).cost_usd, 0.5)
        self.assertAlmostEqual(backend.spent_usd, 0.5204)

    def test_empty_and_truncated_replies_are_failures_that_still_cost(self):
        url, _ = self._serve([(200, self._reply(None)), (200, self._reply("by (si", "length"))])
        backend = self._backend(url)
        for _ in range(2):
            with self.assertRaises(LLMCallError) as caught:
                self._ask(backend)
            self.assertAlmostEqual(caught.exception.response.cost_usd, 0.0204)
        self.assertAlmostEqual(backend.spent_usd, 0.0408)

    def test_busy_provider_is_retried_and_a_rejected_request_ends_the_run(self):
        url, seen = self._serve([(429, {}), (200, self._reply()), (401, {})])
        backend = self._backend(url)
        with mock.patch("prover.llm_backend.time.sleep"):
            self.assertEqual(self._ask(backend).text, "by simp")
            self.assertEqual(len(seen), 2)
            with self.assertRaises(RuntimeError) as caught:
                self._ask(backend)
        self.assertNotIsInstance(caught.exception, LLMCallError)

    def test_a_call_that_may_have_been_billed_is_charged_in_full(self):
        backend = self._backend("http://127.0.0.1:9/v1")
        with self.assertRaises(LLMCallError):
            self._ask(backend)
        self.assertGreater(backend.spent_usd, 0.02)

    def test_parallel_calls_cannot_pass_the_spending_limit(self):
        url, seen = self._serve([(200, self._reply())])
        backend = self._backend(url, max_cost_usd=0.07)
        stopped = []

        def call() -> None:
            try:
                self._ask(backend)
            except BudgetExhausted:
                stopped.append(1)

        threads = [threading.Thread(target=call) for _ in range(12)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(timeout=10)
        self.assertGreaterEqual(len(seen), 1)
        self.assertEqual(len(seen) + len(stopped), 12)
        self.assertLessEqual(backend.spent_usd, 0.07)

    def test_two_models_share_one_spending_limit(self):
        url, seen = self._serve([(200, self._reply())])
        spending = Spending(0.05)
        main, cheap = self._backend(url, spending=spending), self._backend(url, spending=spending)
        self._ask(main)
        self._ask(cheap)
        with self.assertRaises(BudgetExhausted):
            self._ask(main)
        self.assertEqual(len(seen), 2)
        self.assertAlmostEqual(spending.spent_usd, 0.0408)

    def test_factor_configurations_send_each_role_to_its_model(self):
        def model(name: str) -> ScriptedLLMBackend:
            return ScriptedLLMBackend(lambda *a: LLMResponse(text="MOCK_UNCLOSED by simp", model=name))

        with tempfile.TemporaryDirectory() as tmp:
            run_ablation_suite(
                suite_path=ROOT / "benchmarks" / "proving" / "dev_suite.toml",
                configs=factor_ablation_configs(), llm=model("big"), cheap_llm=model("small"), output_dir=Path(tmp),
            )
            seen = {}
            for path in Path(tmp).glob("*.attempts.jsonl"):
                rows = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]
                self.assertEqual({r["role"] for r in rows if r["attempt_index"] > 0} - {"worker"}, set())
                seen[path.name.split(".")[0]] = {(r["role"], r["model"]) for r in rows}
        self.assertEqual(seen["cheap_4_rag"], {("worker", "small")})
        self.assertEqual(seen["cheap_sketch_4_rag"], {("sketcher", "small"), ("worker", "small")})
        self.assertEqual(seen["routed_sketch_4_rag"], {("sketcher", "big"), ("worker", "small")})
        self.assertEqual(seen["main_sketch_4_rag"], {("sketcher", "big"), ("worker", "big")})

    def test_a_missing_cheap_model_is_an_error(self):
        with self.assertRaisesRegex(ValueError, "cheap model"):
            run_ablation_suite(
                suite_path=ROOT / "benchmarks" / "proving" / "dev_suite.toml",
                configs=factor_ablation_configs()[:1], llm=ScriptedLLMBackend(lambda *a: LLMResponse(text="", model="m")),
            )

    def test_a_spending_limit_needs_prices_and_max_tokens(self):
        for missing in ({"input_cost_per_1m": 0.0}, {"output_cost_per_1m": 0.0}, {"max_tokens": None}):
            with self.assertRaises(ValueError):
                self._backend("http://unused", max_cost_usd=1.0, **missing)

    def test_the_limit_stops_a_suite_and_keeps_its_results(self):
        url, _ = self._serve([(200, self._reply())])
        backend = self._backend(url, max_cost_usd=0.07)
        with tempfile.TemporaryDirectory() as tmp:
            summary = run_ablation_suite(
                suite_path=ROOT / "benchmarks" / "proving" / "dev_suite.toml", configs=default_ablation_configs(),
                isabelle=MockIsabelleBackend(), llm=backend, output_dir=Path(tmp),
            )
            saved = json.loads((Path(tmp) / "summary.json").read_text(encoding="utf-8"))
            trace = (Path(tmp) / "single_no_rag.attempts.jsonl").read_text(encoding="utf-8")
        self.assertIn("spending limit", saved["stopped"])
        self.assertLess(saved["obligations_finished"], saved["obligations_planned"])
        self.assertGreater(saved["obligations_finished"], 0)
        self.assertLessEqual(saved["run_cost_usd"], 0.07)
        self.assertEqual(saved["llm"]["model"], "m")
        self.assertEqual(json.loads(trace.splitlines()[0])["proof_text"], "by simp")
        self.assertIn("Stopped early", format_markdown_report(summary))

    def test_a_failed_call_is_a_failed_attempt(self):
        url, _ = self._serve([(200, self._reply(None))])
        isabelle = MockIsabelleBackend()
        orch = Orchestrator(
            isabelle=isabelle, llm=self._backend(url), config=default_ablation_configs()[0],
        )
        res = orch.prove("r", Obligation(id="X-1", name="x", theory="T", statement='lemma x: "True"'))
        self.assertEqual(res.status, "needs_human")
        self.assertIn("no complete reply", res.attempts[0].errors[0])
        self.assertAlmostEqual(res.total_cost_usd, 0.0204)
        self.assertEqual(isabelle.calls, 0)

    def test_a_server_fault_is_retried_elsewhere_and_never_counts_as_a_failed_proof(self):
        fault = IsabelleServerBackend._parse_use_theories(
            "FAILED",
            {"kind": "error", "message": "java.lang.IllegalStateException: Timer already cancelled."},
            0.0,
        )
        self.assertTrue(fault.backend_error)
        broken = mock.Mock(check_snippet=mock.Mock(return_value=fault))
        healthy = mock.Mock(check_snippet=mock.Mock(return_value=CheckResult(ok=True)))
        self.assertTrue(IsabelleServerPool([broken, healthy]).check_snippet("T", "").ok)

        url, _ = self._serve([(200, self._reply())])
        with tempfile.TemporaryDirectory() as tmp:
            summary = run_ablation_suite(
                suite_path=ROOT / "benchmarks" / "proving" / "dev_suite.toml",
                configs=default_ablation_configs(),
                isabelle=IsabelleServerPool([broken], max_rounds=2, retry_delay_s=0),
                llm=self._backend(url),
                output_dir=Path(tmp),
            )
        self.assertIn("Timer already cancelled", summary["stopped"])
        self.assertEqual(summary["experiments"], [])

    def test_an_attempt_imports_the_theory_of_its_obligation(self):
        ob = Obligation(id="DEV-01", name="x", theory="Agentic_Model", statement='lemma x: "True"')
        source = assemble_theory(ob, "by simp")
        self.assertIn("theory Attempt_DEV_01\n  imports Agentic_seL4.Agentic_Model\nbegin", source)


class FeedbackLoopBackendTests(unittest.TestCase):
    def _start_scripted_server(
        self,
        seen_commands: list[tuple[str, dict]],
        seen_sources: list[str],
        use_theories_handler,
    ):
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))
        srv.listen(8)
        host, port = srv.getsockname()
        stop_evt = threading.Event()
        lock = threading.Lock()
        sessions: set[str] = set()

        def handle_conn(conn: socket.socket) -> None:
            with conn:
                rfile = conn.makefile("rb")
                pw = rfile.readline().decode("utf-8").strip()
                if pw != "secret":
                    conn.sendall(b'ERROR {"message":"bad password"}\n')
                    return
                conn.sendall(b'OK {"isabelle_id":"fake"}\n')
                while True:
                    line = rfile.readline()
                    if not line:
                        break
                    cmd, _, rest = line.decode("utf-8").strip().partition(" ")
                    args = json.loads(rest) if rest else {}
                    with lock:
                        seen_commands.append((cmd, args))
                    if cmd == "cancel":
                        conn.sendall(b'OK {}\n')
                    elif cmd == "purge_theories":
                        conn.sendall(b'OK {"task":"tp"}\n')
                        conn.sendall(b'FINISHED {"task":"tp","ok":true}\n')
                    elif cmd == "session_start":
                        sid = f"sid-{len(sessions) + 1}"
                        sessions.add(sid)
                        conn.sendall(b'OK {"task":"ts"}\n')
                        conn.sendall(
                            json.dumps({"task": "ts", "session_id": sid}).join(
                                ["FINISHED ", "\n"]
                            ).encode("utf-8")
                        )
                    elif cmd == "use_theories":
                        thy = args["theories"][0]
                        src_path = Path(args["master_dir"]) / f"{thy}.thy"
                        src = src_path.read_text(encoding="utf-8") if src_path.is_file() else ""
                        with lock:
                            seen_sources.append(src)
                            call_idx = len(seen_sources)
                        conn.sendall(b'OK {"task":"tu"}\n')
                        reply = use_theories_handler(call_idx, args, src)
                        if reply is None:
                            # Simulate a hung Pass 2 until timeout/close.
                            continue
                        reply["task"] = "tu"
                        conn.sendall(("FINISHED " + json.dumps(reply) + "\n").encode("utf-8"))
                    elif cmd == "session_stop":
                        sessions.discard(args.get("session_id", ""))
                        conn.sendall(b'OK {"task":"tx"}\n')
                        conn.sendall(b'FINISHED {"task":"tx","ok":true}\n')
                        break

        def serve() -> None:
            srv.settimeout(0.1)
            while not stop_evt.is_set():
                try:
                    conn, _ = srv.accept()
                except TimeoutError:
                    continue
                except OSError:
                    break
                threading.Thread(target=handle_conn, args=(conn,), daemon=True).start()

        thread = threading.Thread(target=serve, daemon=True)
        thread.start()
        return srv, host, port, stop_evt, thread

    @staticmethod
    def _msg(kind: str, text: str, line: int, offset: int, theory: str = "T") -> dict:
        return {
            "kind": kind,
            "message": text,
            "pos": {"line": line, "offset": offset, "file": f"/tmp/{theory}.thy"},
        }

    def test_default_options_enable_show_states(self):
        backend = IsabelleServerBackend()
        self.assertIn("quick_and_dirty=false", backend.options)
        self.assertIn("show_states=true", backend.options)

    def test_sketcher_nitpick_counterexample_in_same_session(self):
        source = (
            "theory T imports Main begin\n"
            'lemma claim: "P x"\n'
            "  sorry\n"
            "end\n"
        )
        sorry_off = char_to_symbol_offset(source, source.index("sorry"))
        claim_off = char_to_symbol_offset(source, source.index("lemma claim"))

        def handler(call_idx: int, args: dict, src: str):
            if call_idx == 1:
                msgs = [
                    self._msg("state", "proof (prove)\ngoal (1 subgoal):\n 1. P x", 2, claim_off),
                ]
                return {"ok": True, "errors": [], "nodes": [{"messages": msgs}]}
            self.assertIn("nitpick [timeout = 7]", src)
            self.assertIn("/_tools", args["master_dir"])
            msgs = [
                self._msg("writeln", "Nitpick found a counterexample:\n  x = 0", 3, sorry_off),
            ]
            return {"ok": True, "errors": [], "nodes": [{"messages": msgs}]}

        seen_cmds: list[tuple[str, dict]] = []
        seen_srcs: list[str] = []
        srv, host, port, stop_evt, thread = self._start_scripted_server(
            seen_cmds, seen_srcs, handler
        )
        try:
            backend = IsabelleServerBackend(host=host, port=port, password="secret")
            res = backend.check_snippet("T", source, run_nitpick=True, tool_timeout_s=7)
        finally:
            stop_evt.set()
            srv.close()
            thread.join(timeout=2)

        cmds = [c for c, _ in seen_cmds]
        self.assertEqual(
            cmds,
            ["session_start", "use_theories", "purge_theories", "use_theories", "session_stop"],
        )
        self.assertFalse(res.ok)
        self.assertIn("Nitpick found a counterexample", res.nitpick_counterexample or "")
        self.assertEqual(res.subgoals, ["P x"])
        self.assertGreaterEqual(res.tools_elapsed_s, 0.0)

    def test_sketcher_nitpick_clean_keeps_ok(self):
        source = 'theory T imports Main begin\nlemma claim: "P x"\n  sorry\nend\n'
        claim_off = char_to_symbol_offset(source, source.index("lemma claim"))

        def handler(call_idx: int, _args: dict, src: str):
            if call_idx == 1:
                msgs = [self._msg("state", "goal (1 subgoal):\n 1. P x", 2, claim_off)]
                return {"ok": True, "errors": [], "nodes": [{"messages": msgs}]}
            self.assertIn("nitpick [timeout = 5]", src)
            msgs = [self._msg("writeln", "Nitpick found no counterexample", 3, 50)]
            return {"ok": True, "errors": [], "nodes": [{"messages": msgs}]}

        seen_cmds: list[tuple[str, dict]] = []
        seen_srcs: list[str] = []
        srv, host, port, stop_evt, thread = self._start_scripted_server(
            seen_cmds, seen_srcs, handler
        )
        try:
            backend = IsabelleServerBackend(host=host, port=port, password="secret")
            res = backend.check_snippet("T", source, run_nitpick=True, tool_timeout_s=5)
        finally:
            stop_evt.set()
            srv.close()
            thread.join(timeout=2)

        self.assertTrue(res.ok)
        self.assertIsNone(res.nitpick_counterexample)
        self.assertIsNone(res.tools_error)
        self.assertEqual(len(seen_srcs), 2)

    def test_worker_sledgehammer_hints_and_unproved_filter(self):
        source = (
            "theory T imports Main begin\n"
            'lemma one: "P"\n'
            "  by (rule nope)\n"
            'lemma two: "Q"\n'
            "  by blast\n"
            "end\n"
        )
        one_off = char_to_symbol_offset(source, source.index("lemma one"))
        by1_off = char_to_symbol_offset(source, source.index("by (rule"))
        two_off = char_to_symbol_offset(source, source.index("lemma two"))
        by2_off = char_to_symbol_offset(source, source.index("by blast"))

        def handler(call_idx: int, args: dict, src: str):
            if call_idx == 1:
                err1 = self._msg("error", 'Undefined fact: "nope"', 3, by1_off)
                err2 = self._msg(
                    "error",
                    "Failed to apply initial proof method:\ngoal (1 subgoal):\n 1. Q",
                    5,
                    by2_off,
                )
                msgs = [
                    self._msg("state", "goal (1 subgoal):\n 1. P", 2, one_off),
                    err1,
                    self._msg("state", "goal (1 subgoal):\n 1. Q", 4, two_off),
                    err2,
                ]
                return {"ok": False, "errors": [err1, err2], "nodes": [{"messages": msgs}]}
            self.assertEqual(src.count("sledgehammer [timeout = 6] by"), 2)
            self.assertIn("/_tools", args["master_dir"])
            msgs = [
                self._msg("writeln", "metis: Try this: by (metis one) (5 ms)", 5, by2_off),
                self._msg(
                    "writeln", "metis: Try this: by (metis admits_def) (12 ms)", 5, by2_off
                ),
            ]
            return {"ok": True, "errors": [], "nodes": [{"messages": msgs}]}

        seen_cmds: list[tuple[str, dict]] = []
        seen_srcs: list[str] = []
        srv, host, port, stop_evt, thread = self._start_scripted_server(
            seen_cmds, seen_srcs, handler
        )
        try:
            backend = IsabelleServerBackend(host=host, port=port, password="secret")
            res = backend.check_snippet("T", source, run_sledgehammer=True, tool_timeout_s=6)
        finally:
            stop_evt.set()
            srv.close()
            thread.join(timeout=2)

        self.assertFalse(res.ok)
        self.assertEqual(res.sledgehammer_hints, ["by (metis admits_def)"])
        self.assertEqual(res.subgoals, ["Q", "P"])
        self.assertEqual(sum(1 for c, _ in seen_cmds if c == "session_start"), 1)

    def test_syntax_error_without_open_goal_skips_pass_two(self):
        source = "theory T imports Main begin\nlemma bad\nend\n"

        def handler(_call_idx: int, _args: dict, _src: str):
            err = self._msg("error", "Outer syntax error", 2, 30)
            return {"ok": False, "errors": [err], "nodes": [{"messages": [err]}]}

        seen_cmds: list[tuple[str, dict]] = []
        seen_srcs: list[str] = []
        srv, host, port, stop_evt, thread = self._start_scripted_server(
            seen_cmds, seen_srcs, handler
        )
        try:
            backend = IsabelleServerBackend(host=host, port=port, password="secret")
            res = backend.check_snippet(
                "T", source, run_nitpick=True, run_sledgehammer=True, tool_timeout_s=5
            )
        finally:
            stop_evt.set()
            srv.close()
            thread.join(timeout=2)

        self.assertEqual(sum(1 for c, _ in seen_cmds if c == "use_theories"), 1)
        self.assertFalse(res.ok)

    def test_pass_two_timeout_preserves_pass_one_results(self):
        source = 'theory T imports Main begin\nlemma g: "Q"\n  by simp\nend\n'
        by_off = char_to_symbol_offset(source, source.index("by simp"))

        def handler(call_idx: int, _args: dict, _src: str):
            if call_idx == 1:
                err = self._msg(
                    "error",
                    "Failed to apply proof method:\ngoal (1 subgoal):\n 1. Q",
                    3,
                    by_off,
                )
                return {"ok": False, "errors": [err], "nodes": [{"messages": [err]}]}
            return None  # hang Pass 2

        seen_cmds: list[tuple[str, dict]] = []
        seen_srcs: list[str] = []
        srv, host, port, stop_evt, thread = self._start_scripted_server(
            seen_cmds, seen_srcs, handler
        )
        try:
            backend = IsabelleServerBackend(host=host, port=port, password="secret")
            res = backend.check_snippet(
                "T",
                source,
                timeout_s=0.3,
                run_sledgehammer=True,
                tool_timeout_s=0,
            )
        finally:
            stop_evt.set()
            srv.close()
            thread.join(timeout=2)

        self.assertFalse(res.ok)
        self.assertFalse(res.timed_out)
        self.assertEqual(res.subgoals, ["Q"])
        self.assertIn("Failed to apply proof method", res.errors[0])
        self.assertIn("time limit passed", res.tools_error or "")
        self.assertIn("session_stop", [c for c, _ in seen_cmds])

    def test_keep_session_with_tools_purges_and_keeps_alive(self):
        source = 'theory T imports Main begin\nlemma g: "Q"\n  by simp\nend\n'
        by_off = char_to_symbol_offset(source, source.index("by simp"))

        def handler(call_idx: int, _args: dict, _src: str):
            if call_idx == 1:
                err = self._msg(
                    "error",
                    "Failed to apply proof method:\ngoal (1 subgoal):\n 1. Q",
                    3,
                    by_off,
                )
                return {"ok": False, "errors": [err], "nodes": [{"messages": [err]}]}
            msgs = [self._msg("writeln", "Try this: by auto (2 ms)", 3, by_off)]
            return {"ok": True, "errors": [], "nodes": [{"messages": msgs}]}

        seen_cmds: list[tuple[str, dict]] = []
        seen_srcs: list[str] = []
        srv, host, port, stop_evt, thread = self._start_scripted_server(
            seen_cmds, seen_srcs, handler
        )
        try:
            backend = IsabelleServerBackend(
                host=host, port=port, password="secret", keep_session=True
            )
            res = backend.check_snippet("T", source, run_sledgehammer=True, tool_timeout_s=5)
            self.assertIsNotNone(backend.session_id)
        finally:
            stop_evt.set()
            srv.close()
            thread.join(timeout=2)

        cmds = [c for c, _ in seen_cmds]
        self.assertEqual(
            cmds,
            ["session_start", "use_theories", "purge_theories", "use_theories", "purge_theories"],
        )
        self.assertEqual(res.sledgehammer_hints, ["by auto"])

    def test_pool_forwards_tool_kwargs(self):
        worker = mock.Mock(spec=IsabelleServerBackend)
        worker.check_snippet.return_value = CheckResult(ok=True)
        pool = IsabelleServerPool([worker])
        pool.check_snippet(
            "T",
            "theory T imports Main begin end",
            timeout_s=15.0,
            run_nitpick=True,
            run_sledgehammer=True,
            tool_timeout_s=9,
        )
        worker.check_snippet.assert_called_once_with(
            "T",
            "theory T imports Main begin end",
            timeout_s=15.0,
            extra_theories=None,
            run_nitpick=True,
            run_sledgehammer=True,
            tool_timeout_s=9,
        )

    def test_findings_name_the_goal_and_cover_each_open_proof(self):
        source = "theory T imports Main begin\nlemma a: P\n  sorry\nlemma b: Q\n  sorry\nend\n"
        base = CheckResult(ok=True)
        messages = [
            IsabelleMessage("writeln", f"Try this: by {m} (1 ms)", "T", line)
            for line, m in ((3, "simp"), (3, "auto"), (3, "force"), (5, "blast"))
        ]
        messages.append(IsabelleMessage("writeln", "Nitpick found a counterexample: x", "T", 5))
        sites = [OpenProof(1, 3, ["P"]), OpenProof(2, 5, ["Q"])]
        _merge_tool_findings("T", source, base, CheckResult(ok=True, messages=messages), sites)
        self.assertEqual(base.sledgehammer_hints, ["by simp", "by blast", "by auto", "by force"])
        self.assertEqual(
            base.nitpick_counterexample, "Goal: Q\nNitpick found a counterexample: x"
        )
        self.assertFalse(base.ok)

    def test_goals_of_an_earlier_lemma_are_not_reported(self):
        source = "theory T imports Main begin\nlemma a: P\n  sorry\nlemma b: oops_typo\nend\n"
        first = char_to_symbol_offset(source, source.index("lemma a"))
        error = char_to_symbol_offset(source, source.index("oops_typo"))
        messages = [
            IsabelleMessage("state", "goal (1 subgoal):\n 1. P", "T", 2, first),
            IsabelleMessage("error", "Undefined constant", "T", 4, error),
        ]
        sites = find_open_proofs("T", source, messages)
        self.assertEqual([(site.line, site.goals) for site in sites], [(3, ["P"])])

    def test_mock_backend_two_pass_tools(self):
        isa = MockIsabelleBackend()
        ce = isa.check_snippet(
            "T",
            'theory T imports Main begin\nlemma f: "P" (* MOCK_FALSE *)\n  sorry\nend\n',
            run_nitpick=True,
        )
        self.assertFalse(ce.ok)
        self.assertIn("Nitpick found a counterexample", ce.nitpick_counterexample or "")
        self.assertEqual(isa.tool_calls, 1)

        sh = isa.check_snippet(
            "T",
            'theory T imports Main begin\nlemma u: "P s" (* MOCK_UNCLOSED *)\n  by simp\nend\n',
            run_sledgehammer=True,
        )
        self.assertFalse(sh.ok)
        self.assertEqual(sh.sledgehammer_hints, ["by blast"])
        self.assertEqual(isa.tool_calls, 2)

        syn = isa.check_snippet(
            "T",
            "theory T imports Main begin\nlemma bad (* MOCK_SYNTAX_ERROR *)\nend\n",
            run_sledgehammer=True,
        )
        self.assertFalse(syn.ok)
        self.assertEqual(isa.tool_calls, 2)


class FeedbackLoopOrchestratorTests(unittest.TestCase):
    def test_sketcher_nitpick_refutation_feeds_wave_one(self):
        ob = Obligation(id="F-01", name="claim", theory="T", statement='lemma claim: "P s"')
        seen_prompts: list[str] = []

        def handler(role: str, strategy: str, prompt: str, temperature: float, seed: int | None) -> LLMResponse:
            seen_prompts.append(prompt)
            if role == "sketcher":
                return LLMResponse(text="(* MOCK_FALSE *) sorry", model="sk", cost_usd=0.01)
            if "Nitpick counterexample:" in prompt:
                return LLMResponse(text="by auto", model="wk", cost_usd=0.01)
            return LLMResponse(text="MOCK_UNCLOSED by simp", model="wk", cost_usd=0.01)

        cfg = OrchestratorConfig(
            name="nitpick-feedback",
            strategies=("simp_auto",),
            max_workers=1,
            use_sketcher=True,
            use_nitpick=True,
            use_feedback=True,
            budget=Budget(max_attempts=2, max_cost_usd=1.0),
        )
        res = Orchestrator(
            isabelle=MockIsabelleBackend(),
            llm=ScriptedLLMBackend(handler),
            config=cfg,
        ).prove("r-np", ob)
        self.assertEqual(res.status, "proved")
        self.assertFalse(res.sketch_valid)
        self.assertIn("Nitpick counterexample:", seen_prompts[1])
        self.assertIn("Nitpick found a counterexample", res.attempts[0].nitpick_counterexample or "")

    def test_worker_sledgehammer_hints_feed_wave_two_and_persist(self):
        ob = Obligation(id="F-02", name="u", theory="T", statement='lemma u: "P s"')
        seen_prompts: list[str] = []

        def handler(role: str, strategy: str, prompt: str, temperature: float, seed: int | None) -> LLMResponse:
            seen_prompts.append(prompt)
            if "Sledgehammer hints:" in prompt and "by blast" in prompt:
                return LLMResponse(text="by blast", model="wk-2", cost_usd=0.01)
            return LLMResponse(text="MOCK_UNCLOSED by simp", model="wk-1", cost_usd=0.01)

        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "runs.sqlite"
            jsonl = Path(tmp) / "attempts.jsonl"
            store = RunStore(db)
            cfg = OrchestratorConfig(
                name="sh-feedback",
                strategies=("simp_auto",),
                max_workers=1,
                use_sketcher=False,
                use_sledgehammer=True,
                use_feedback=True,
                budget=Budget(max_attempts=2, max_cost_usd=1.0),
            )
            store.record_run("r-sh", cfg)
            res = Orchestrator(
                isabelle=MockIsabelleBackend(),
                llm=ScriptedLLMBackend(handler),
                config=cfg,
                store=store,
            ).prove("r-sh", ob)
            store.export_attempts_jsonl("r-sh", jsonl)
            store.close()

            self.assertEqual(res.status, "proved")
            self.assertEqual(res.winning_model, "wk-2")
            self.assertEqual(res.attempts[0].sledgehammer_hints, ["by blast"])
            self.assertTrue(res.attempts[0].subgoals)
            self.assertIn("Remaining subgoals:", seen_prompts[1])
            self.assertIn("1. P s", seen_prompts[1])
            self.assertNotIn("1. 1. P s", seen_prompts[1])
            self.assertIn("- by blast", seen_prompts[1])

            rows = [json.loads(line) for line in jsonl.read_text(encoding="utf-8").splitlines()]
            self.assertEqual(rows[0]["sledgehammer_hints"], ["by blast"])
            self.assertEqual(rows[0]["subgoals"], ["1. P s"])

    def test_disable_flags_turn_off_tools_and_feedback(self):
        ob = Obligation(id="F-03", name="d", theory="T", statement='lemma d: "P s"')
        seen_prompts: list[str] = []

        def handler(role: str, strategy: str, prompt: str, temperature: float, seed: int | None) -> LLMResponse:
            seen_prompts.append(prompt)
            if role == "sketcher":
                return LLMResponse(text="(* MOCK_FALSE *) sorry", model="sk", cost_usd=0.01)
            return LLMResponse(text="MOCK_UNCLOSED by simp", model="wk", cost_usd=0.01)

        isa = MockIsabelleBackend()
        cfg = OrchestratorConfig(
            name="disabled",
            strategies=("simp_auto",),
            max_workers=1,
            use_sketcher=True,
            use_nitpick=False,
            use_sledgehammer=False,
            use_feedback=False,
            budget=Budget(max_attempts=3, max_cost_usd=1.0),
        )
        res = Orchestrator(
            isabelle=isa,
            llm=ScriptedLLMBackend(handler),
            config=cfg,
        ).prove("r-off", ob)
        self.assertEqual(isa.tool_calls, 0)
        self.assertIsNone(res.attempts[0].nitpick_counterexample)
        self.assertIsNone(res.escalation["nitpick_counterexample"])
        self.assertTrue(all("Previous attempt diagnostics" not in p for p in seen_prompts))
        self.assertEqual(res.status, "needs_human")
        self.assertEqual(res.escalation["sledgehammer_hints"], [])
        self.assertEqual(res.escalation["remaining_subgoals"], ["1. P s"])

    def test_escalation_includes_sledgehammer_hints_and_subgoals(self):
        ob = Obligation(id="F-04", name="esc", theory="T", statement='lemma esc: "P s"')
        cfg = OrchestratorConfig(
            name="esc-test",
            strategies=("simp_auto",),
            max_workers=1,
            use_sketcher=False,
            budget=Budget(max_attempts=2, max_cost_usd=1.0),
        )
        res = Orchestrator(
            isabelle=MockIsabelleBackend(),
            llm=ScriptedLLMBackend(lambda *a: LLMResponse(text="MOCK_UNCLOSED by simp", model="m")),
            config=cfg,
        ).prove("r-esc", ob)
        self.assertEqual(res.status, "needs_human")
        self.assertEqual(res.escalation["sledgehammer_hints"], ["by blast"])
        self.assertEqual(res.escalation["remaining_subgoals"], ["1. P s"])

    def test_runstore_migrates_old_attempts_schema(self):
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "legacy.sqlite"
            conn = sqlite3.connect(db)
            conn.executescript(
                """
                CREATE TABLE attempts (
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
                    PRIMARY KEY (run_id, obligation_id, attempt_index)
                );
                """
            )
            conn.commit()
            conn.close()

            store = RunStore(db)
            try:
                cols = {
                    row[1]
                    for row in store._conn.execute("PRAGMA table_info(attempts)").fetchall()
                }
                self.assertIn("subgoals_json", cols)
                self.assertIn("sledgehammer_hints_json", cols)
                jsonl = Path(tmp) / "out.jsonl"
                self.assertEqual(store.export_attempts_jsonl("r", jsonl), 0)
            finally:
                store.close()

    def test_format_retry_diagnostics_empty_for_passing(self):
        self.assertIsNone(format_retry_diagnostics([]))

    def test_format_retry_diagnostics_keeps_the_counterexample(self):
        def attempt(index: int, errors: list[str], ce: str | None = None) -> AttemptRecord:
            return AttemptRecord(
                "r", "o", index, "worker", "s", "m", "h", f"proof{index}", "none", False,
                "other", errors, ce, 0.0, 0.0, 0, 0, 0.0, False, [],
            )  # fmt: skip

        ce = "Nitpick found a counterexample: x"
        records = [attempt(0, [ce], ce)] + [attempt(i, ["bad"]) for i in range(1, 7)]
        text = format_retry_diagnostics(records) or ""
        self.assertEqual(text.count(ce), 1)  # not repeated among the errors
        self.assertEqual(text.count("- Attempt "), 4)
        for shown in ("proof0", "proof4", "proof5", "proof6"):
            self.assertIn(shown, text)

    def test_cli_eval_feedback_flags(self):
        from prover import cli

        suite_path = ROOT / "benchmarks" / "proving" / "dev_suite.toml"
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "out"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli.main(
                    [
                        "eval",
                        "--suite",
                        str(suite_path),
                        "--mock",
                        "--tool-timeout",
                        "5",
                        "--no-nitpick",
                        "--no-sledgehammer",
                        "--no-feedback",
                        "--output",
                        str(out_dir),
                        "--json",
                    ]
                )
            self.assertEqual(rc, 0)
            summary = json.loads((out_dir / "summary.json").read_text(encoding="utf-8"))
            for exp in summary["experiments"]:
                cfg = exp["config"]
                self.assertFalse(cfg["use_nitpick"])
                self.assertFalse(cfg["use_sledgehammer"])
                self.assertFalse(cfg["use_feedback"])
                self.assertEqual(cfg["budget"]["tool_timeout_s"], 5)


if __name__ == "__main__":
    unittest.main()
