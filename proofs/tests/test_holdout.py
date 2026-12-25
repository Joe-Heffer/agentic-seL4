"""Tests for the held-out benchmark, on made-up sources."""

from __future__ import annotations

import contextlib
import io
import sys
import tempfile
import unittest
from datetime import date
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

from prover import cli, evaluate, holdout, orchestrator  # noqa: E402
from prover.extraction import extract_premises  # noqa: E402
from prover.isabelle_backend import CheckResult, MockIsabelleBackend  # noqa: E402

COMMIT = "a" * 40
THEORY = r"""(* lemma target: "commented out" *)
theory Topic
imports Base "HOL-Library.Word"
begin

text \<open>The next lemma is \<open>target\<close>.\<close>

definition size_of :: "nat \<Rightarrow> nat" where
  "size_of n = n + 1"

lemma early: "size_of x = x + 1"
  by (simp add: Topic.size_of_def)

lemma target[simp]:
  "\<lbrakk> P x; x \<in> S \<rbrakk> \<Longrightarrow> size_of x = x + 1"
  apply (simp add: early)
  apply (rule size_of_def)
  done

lemma later: "uses target" by simp

context fixes y begin
lemma inside: "y = y" by simp
end

end
"""


class HoldoutTestCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        lib = f"src/l4v-{COMMIT}"
        self.write(f"{lib}/ROOTS", "lib\n")
        self.write(f"{lib}/lib/ROOT", "session Lib = HOL +\n  theories\n    Topic\n")
        self.write(f"{lib}/lib/Base.thy", 'theory Base imports Main begin\nlemma base: "base fact" by simp\nend\n')
        self.write(f"{lib}/lib/Topic.thy", THEORY)
        self.write("holdout.toml", '[[holdout]]\nsession = "Lib"\ntheory = "Topic"\nname = "target"\n')
        self.write_suite()

    def write(self, name: str, text: str) -> Path:
        path = self.tmp / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def write_suite(self, name="target", public="2026-11-01", digest=None, variables="['P', 'x', 'S']"):
        if digest is None:
            digest = holdout.sha256(holdout.squash(holdout.cut_theory(THEORY, name).statement))
        self.write(
            "suite.toml",
            f"""
[suite]
id = "test"
kind = "held-out"
name = "Test"
session = "Lib"
[source.l4v]
commit = "{COMMIT}"
arch = "ARM"
baseline_date = 2026-08-29
[[obligation]]
id = "HO-01"
source = "l4v"
session = "Lib"
theory = "Topic"
name = "{name}"
difficulty = "medium"
public = {public}
commit = "{COMMIT}"
statement_sha256 = "{digest}"
variables = {variables}
""",
        )

    def suite(self) -> holdout.Suite:
        return holdout.Suite(self.tmp / "suite.toml", self.tmp / "src")

    def register_errors(self, *files: Path) -> list[str]:
        return self.suite().register_errors(self.tmp / "holdout.toml", files)


class RebuildTest(HoldoutTestCase):
    def test_theory_stops_before_the_lemma(self):
        original, renamed = self.suite().obligations()
        self.assertEqual((original.id, renamed.id), ("HO-01", "HO-01-R"))
        source = orchestrator.assemble_theory(original, "by auto")
        self.assertTrue(source.startswith('theory Holdout_HO_01\n  imports "Lib.Base" "HOL-Library.Word"\nbegin'))
        self.assertIn("Holdout_HO_01.size_of_def", source)
        self.assertNotIn("The next lemma", source)
        for hidden in ("later", "apply (rule", "commented"):
            self.assertNotIn(hidden, source)

    def test_renamed_form_keeps_no_name_of_the_theory(self):
        _, renamed = self.suite().obligations()
        text = orchestrator.assemble_theory(renamed, "by auto")
        self.assertTrue({"target", "early", "size_of", "Topic", "P", "S"}.isdisjoint(holdout.words(renamed.statement)))
        self.assertTrue({"target", "early", "size_of", "size_of_def", "Topic"}.isdisjoint(holdout.words(text)))
        self.assertRegex(text, r"const_a_def")
        self.assertIn("HOL-Library.Word", text)

    def test_retrieval_covers_only_what_the_theory_can_see(self):
        for obligation in self.suite().obligations():
            names = {p.name for p in obligation.premises.premises}
            self.assertIn("base", names)
            self.assertTrue(names.isdisjoint({"target", "later"}))

    def test_lemma_in_a_context_is_refused(self):
        with self.assertRaisesRegex(holdout.HoldoutError, "inside a locale"):
            holdout.cut_theory(THEORY, "inside")

    def test_unknown_lemma_and_variable_are_errors(self):
        with self.assertRaisesRegex(holdout.HoldoutError, "no lemma called"):
            holdout.cut_theory(THEORY, "absent")
        self.write_suite(variables="['z']")
        with self.assertRaisesRegex(holdout.HoldoutError, "not a variable"):
            self.suite().obligations()

    def test_missing_sources_name_the_command_to_run(self):
        with self.assertRaisesRegex(holdout.HoldoutError, "fetch-proof-sources.sh holdout"):
            holdout.Suite(self.tmp / "suite.toml", self.tmp / "nowhere").obligations()

    def test_written_session_has_the_authors_proof(self):
        self.assertEqual(holdout.write_session(self.suite(), self.tmp / "out"), 2)
        self.assertIn("apply (simp add: early)", (self.tmp / "out/Holdout_HO_01.thy").read_text())
        self.assertIn("Holdout_HO_01_R", (self.tmp / "out/ROOT").read_text())


class RenameTest(unittest.TestCase):
    def test_symbols_type_variables_and_parts_of_words_are_left_alone(self):
        text = r"\<forall>A\<in>in. A \<in> f A' 'A fA f_def f.simps \<A> \<A>_f"
        self.assertEqual(
            holdout.rename(text, {"A": "v1", "in": "v2", "f": "c3", r"\<A>_f": "c4"}),
            r"\<forall>v1\<in>v2. v1 \<in> c3 A' 'A fA c3_def c3.simps \<A> c4",
        )

    def test_shape_ignores_variable_names_and_spacing_only(self):
        same = holdout.shape('lemma a: "P x \\<Longrightarrow> f_x  x"')
        self.assertEqual(same, holdout.shape('theorem b[simp]: "Q y\\<Longrightarrow> f_x y"'))
        self.assertNotEqual(same, holdout.shape('lemma a: "P x \\<Longrightarrow> f_x y"'))
        self.assertNotEqual(same, holdout.shape('lemma a: "P x \\<Longrightarrow> g_x x"'))


    def test_new_names_do_not_end_in_a_digit(self):
        self.assertEqual([holdout._letters(n) for n in (0, 25, 26, 701, 702)], ["a", "z", "aa", "zz", "aaa"])

    def test_name_with_an_earlier_meaning_is_kept(self):
        prefix = """theory T imports Main begin
lemma one: "x = x" by (rule refl)
lemma refl: "y = y" by simp
lemma two: "z = z" by (rule refl)
definition show where "show = 1"
"""
        found = [p.name for p in holdout.replaceable(prefix, ["show"])]
        self.assertEqual(found, ["one", "two"])


class ContaminationTest(HoldoutTestCase):
    def test_register_accepts_a_valid_suite(self):
        self.assertEqual(self.register_errors(), [])

    def test_register_finds_what_is_wrong(self):
        self.write_suite(public="2026-08-29")
        self.assertIn("is not after the baseline", self.register_errors()[0])
        self.write_suite()
        self.write("holdout.toml", "")
        self.assertIn("is not in holdout.toml", self.register_errors()[0])

    def test_mention_in_a_file_that_prompts_use_is_found(self):
        mention = self.write("Mine.thy", 'lemma mine: "x" by (rule target)')
        self.write("Other.thy", "targets")
        self.assertIn("target is mentioned in", self.register_errors(mention, self.tmp / "Other.thy")[0])
        self.assertEqual(self.register_errors(self.tmp / "Other.thy"), [])

    def test_changed_statement_is_refused(self):
        self.write_suite(digest="0" * 64)
        with self.assertRaisesRegex(holdout.HoldoutError, "statement differs"):
            self.suite().obligations()

    def test_copy_that_the_proof_can_see_is_refused(self):
        copy = r'lemma copy: "\<lbrakk> Q y; y \<in> T \<rbrakk> \<Longrightarrow> size_of y = y + 1" by simp'
        self.write(f"src/l4v-{COMMIT}/lib/Base.thy", f"theory Base imports Main begin\n{copy}\nend\n")
        with self.assertRaisesRegex(holdout.HoldoutError, "Lib.Base.copy states the same thing"):
            self.suite().obligations()

    def test_baseline_is_searched_by_statement_and_by_name(self):
        old = self.write("old/Old.thy", "theory Old imports Main begin\nend\n")
        self.assertEqual(self.suite().baseline_errors([self.tmp / "old"]), [])
        old.write_text(THEORY.replace("target", "older").replace("P x", "Q x"), encoding="utf-8")
        self.assertRegex(self.suite().baseline_errors([self.tmp / "old"])[0], "older .* states the same thing")
        self.write("old2/Topic.thy", THEORY.replace("P x; ", ""))
        self.assertRegex(self.suite().baseline_errors([self.tmp / "old2"])[0], "same name and theory")
        with self.assertRaises(holdout.HoldoutError):
            self.suite().baseline_errors([self.tmp / "empty"])


class EvaluationTest(HoldoutTestCase):
    def run_suite(self, cutoff):
        with mock.patch.object(holdout, "SOURCES_DIR", self.tmp / "src"):
            real = holdout.Suite
            with mock.patch.object(holdout, "Suite", lambda path: real(path, self.tmp / "src")):
                return evaluate.run_ablation_suite(
                    suite_path=self.tmp / "suite.toml",
                    configs=evaluate.default_ablation_configs()[:1],
                    isabelle=MockIsabelleBackend(),
                    model_cutoff=cutoff,
                )

    def test_results_are_split_by_date_and_form(self):
        for cutoff, group in (
            (date(2026, 10, 31), "after_cutoff"),
            (date(2026, 11, 1), "not_after_cutoff"),
            (None, "cutoff_unknown"),
        ):
            with self.subTest(group=group):
                summary = self.run_suite(cutoff)
                held_out = summary["experiments"][0]["held_out"]
                self.assertEqual(set(held_out), {"model_cutoff", group})
                self.assertEqual({k: v["total"] for k, v in held_out[group].items()}, {"original": 1, "renamed": 1})
                self.assertIn("### Held-out lemmas", evaluate.format_markdown_report(summary))

    def test_summary_lists_unsolved_lemmas_without_quoting_them(self):
        rejected = CheckResult(ok=False, errors=["Failed to finish proof"])
        with mock.patch.object(MockIsabelleBackend, "check_snippet", return_value=rejected):
            experiment = self.run_suite(None)["experiments"][0]
        self.assertEqual(experiment["escalations"], [{"obligation_id": "HO-01"}, {"obligation_id": "HO-01-R"}])
        self.assertNotIn("size_of", str(experiment))

    def test_prompt_shows_the_theory_and_the_audit_reads_only_the_proof(self):
        obligation = self.suite().obligations()[0]
        orch = orchestrator.Orchestrator(
            isabelle=MockIsabelleBackend(), llm=evaluate.build_mock_llm(), config=evaluate.default_ablation_configs()[0]
        )
        prompt = orch._build_prompt(obligation, role="worker", strategy="s", retrieved=[])
        self.assertIn("definition size_of", prompt)

        def audit(proof: str) -> list[str]:
            source = orchestrator.assemble_theory(obligation, proof)
            return orchestrator._audit_theory_source("T", orchestrator._audited_source(obligation, proof, source))

        self.assertEqual(audit("by auto"), [])
        self.assertTrue(audit("sorry"))
        self.assertTrue(audit("by (tactic \\<open>x\\<close>)"))

    def test_live_run_needs_the_cutoff(self):
        err = io.StringIO()
        real = holdout.Suite
        with mock.patch.object(holdout, "Suite", lambda path: real(path, self.tmp / "src")), contextlib.redirect_stderr(err):
            status = cli.main(["eval", "--suite", str(self.tmp / "suite.toml"), "--llm-model", "m"])
        self.assertEqual(status, 1)
        self.assertIn("--model-cutoff", err.getvalue())


class CommittedSuiteTest(unittest.TestCase):
    """The checks on the real benchmark that need no sources."""

    def test_register_is_clean(self):
        suite = holdout.Suite()
        self.assertEqual(suite.register_errors(), [])
        self.assertEqual({e["source"] for e in suite.entries}, {"l4v", "afp"})

    def test_register_does_not_quote_a_statement(self):
        text = holdout.SUITE.read_text(encoding="utf-8")
        self.assertNotRegex(text, r"\\<Longrightarrow>|\\<lbrakk>|\blemma \w+:")


class ExtractionTest(unittest.TestCase):
    def test_and_inside_an_attribute_does_not_start_a_fact(self):
        found = extract_premises("T", "theory T begin\nlemmas a = b[where P=P and Q=Q] and c = d\nend\n", "T.thy")
        self.assertEqual([p.name for p in found], ["a", "c"])


if __name__ == "__main__":
    unittest.main()
