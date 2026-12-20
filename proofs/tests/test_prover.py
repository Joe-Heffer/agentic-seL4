"""Unit tests for the AI-assisted proof orchestrator and evaluator."""

from __future__ import annotations

import json
import os
import sys
import tempfile
import unittest
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

import audit  # noqa: E402
from prover import (  # noqa: E402
    Budget,
    FailureCategory,
    LLMResponse,
    MockIsabelleBackend,
    Obligation,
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


if __name__ == "__main__":
    unittest.main()
