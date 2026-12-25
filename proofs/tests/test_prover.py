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
    classify_failure,
    default_ablation_configs,
    format_markdown_report,
    pass_at_k,
    run_ablation_suite,
    write_provenance,
)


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


if __name__ == "__main__":
    unittest.main()
