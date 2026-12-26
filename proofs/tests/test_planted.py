"""Unit tests for the planted-error runner. Run with: make test"""

from __future__ import annotations

import contextlib
import io
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import planted  # noqa: E402

sys.path.insert(0, str(planted.ROOT / "scripts"))

import ci_plan  # noqa: E402

THEORY = '''theory T imports Main begin
definition d :: nat where "d \\<equiv> 1"
lemma d_one: "d = 1"
  by (simp add: d_def)
lemma other: "True"
  by simp
end
'''
ROOT_FILE = "session Agentic_seL4 = HOL +\n  options [timeout = 300]\n  theories\n    T\n"
DATA = {
    "theory": [
        {"id": "two", "description": "d is 2", "file": "T.thy", "find": "equiv> 1", "replace": "equiv> 2",
         "caught_by": "d_one"}
    ]
}  # fmt: skip


def _error(line: int) -> str:
    return (
        "Planted_two FAILED (see also ...)\n"
        f'*** Failed to finish proof (line {line} of "/planted/two/T.thy"):\n'
        f'*** At command "by" (line {line} of "/planted/two/T.thy")\n'
    )


class PlantedTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        source = Path(tmp.name) / "source"
        source.mkdir()
        (source / "T.thy").write_text(THEORY, encoding="utf-8")
        (source / "ROOT").write_text(ROOT_FILE, encoding="utf-8")
        self.dir = Path(tmp.name) / "out"
        planted.prepare(self.dir, DATA, source)

    def judge(self, log: str) -> list[str]:
        with contextlib.redirect_stdout(io.StringIO()):
            return planted.judge(self.dir, log, DATA)

    def test_register_matches_the_sources(self):
        data = planted.load()
        with tempfile.TemporaryDirectory() as tmp:
            planted.prepare(Path(tmp) / "out", data)

    def test_prepare_changes_only_the_planted_copy(self):
        self.assertEqual((self.dir / "baseline" / "T.thy").read_text(encoding="utf-8"), THEORY)
        self.assertIn("equiv> 2", (self.dir / "two" / "T.thy").read_text(encoding="utf-8"))
        self.assertIn("session Planted_two", (self.dir / "two" / "ROOT").read_text(encoding="utf-8"))

    def test_a_copy_builds_only_up_to_the_theory_that_catches_the_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            planted.prepare(Path(tmp) / "out", planted.load())
            listed = {
                name: (Path(tmp) / "out" / name / "ROOT").read_text(encoding="utf-8").split("  theories\n")[1].split()
                for name in (
                    "baseline",
                    "taint_without_cutoff",
                    "revoke_leaves_copies",
                    "extra_assumption",
                    "unquoted_hypothesis",
                    "ml_in_print_translation",
                )
            }
        self.assertGreater(len(listed["baseline"]), 1)
        self.assertEqual(listed["taint_without_cutoff"], ["Agentic_Dynamic_Flow"])
        self.assertEqual(listed["revoke_leaves_copies"], ["Agentic_Actions"])
        self.assertEqual(listed["extra_assumption"], ["Agentic_Checks"])
        self.assertEqual(listed["unquoted_hypothesis"], ["Agentic_Checks"])
        self.assertEqual(listed["ml_in_print_translation"], ["Agentic_Checks"])

    def test_shards_cover_every_error_once(self):
        data = planted.load()
        built = sorted(e["id"] for kind in ("theory", "audit") for e in data[kind])
        parts = [planted.shard(data, f"{i}/3") for i in (1, 2, 3)]
        self.assertEqual(sorted(e["id"] for p in parts for kind in p.values() for e in kind), built)

    def test_bad_shards_are_rejected(self):
        for spec in ("0/3", "4/3", "1", "a/b", "1/0", "2/2"):
            with self.subTest(spec=spec), self.assertRaises(planted.PlantError):
                planted.shard(DATA, spec)

    def test_workflow_runs_every_shard(self):
        workflow = (planted.ROOT / ".github" / "workflows" / "isabelle.yml").read_text(encoding="utf-8")
        count = int(re.search(r"isabelle\.sh planted \$\{\{ matrix\.shard \}\}/(\d+)", workflow)[1])
        listed = re.search(r"shard: \[([\d, ]+)\]", workflow)[1]
        self.assertEqual([int(i) for i in listed.split(",")], list(range(1, count + 1)))

    def test_text_to_replace_must_be_unique(self):
        for find in ("absent", "lemma"):
            with self.assertRaises(planted.PlantError):
                planted.plant(THEORY, {"id": "x", "find": find, "replace": ""})

    def test_caught(self):
        self.assertEqual(self.judge("Finished Planted_baseline (0:00:01)\n" + _error(4)), [])

    def test_not_caught(self):
        problems = self.judge("Finished Planted_baseline (0:00:01)\nFinished Planted_two (0:00:01)\n")
        self.assertIn("NOT CAUGHT", problems[0])

    def test_audit_errors_must_be_accepted_by_isabelle_and_caught_by_the_audit(self):
        ok = "Finished Planted_baseline (0:00:01)\n"
        data = {"audit": [{"id": "ml", "description": "", "file": "Agentic_Model.thy", "find": "\nend", "replace": ""}]}
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(planted.judge(self.dir, ok + "Finished Planted_ml (0:00:01)\n", data), [])
            self.assertIn("did not accept", planted.judge(self.dir, ok + "Planted_ml FAILED\n", data)[0])
            entry = data["audit"][0] | {"caught_by": "'ML_val' is not on the list"}
            entry["replace"] = "\nML_val \\<open>1\\<close>\nend"
            self.assertEqual(planted.check_audit({"audit": [entry]}), [])
            self.assertIn("expected an error", planted.check_audit({"audit": [entry | {"caught_by": "x"}]})[0])
            self.assertIn("NOT CAUGHT", planted.check_audit({"audit": [entry | {"replace": "\n\nend"}]})[0])
            axiom_entry = data["audit"][0] | {
                "replace": "\naxiomatization x :: nat\nend",
                "caught_by": "forbidden token 'axiomatization'",
            }
            self.assertEqual(planted.check_audit({"audit": [axiom_entry]}), [])

    def test_broken_baseline_fails(self):
        self.assertIn("unchanged theories", self.judge(_error(4))[0])

    def test_wrong_lemma_definition_or_no_result(self):
        ok = "Finished Planted_baseline (0:00:01)\n"
        self.assertIn("expected d_one", self.judge(ok + _error(6))[0])
        self.assertIn("other than a proof", self.judge(ok + _error(2))[0])
        self.assertIn("no result", self.judge(ok)[0])
        self.assertIn("failures were none", self.judge(ok + "Planted_two FAILED\n*** Timeout\n")[0])

    def test_ml_checks_count_only_if_no_lemma_failed(self):
        checks = "theory Agentic_Checks imports T begin\nlemma c: True by simp\nML \\<open> check () \\<close>\nend\n"
        (self.dir / "two" / "Agentic_Checks.thy").write_text(checks, encoding="utf-8")
        failure = _error(3).replace("T.thy", "Agentic_Checks.thy")
        found = planted.failed_lemmas(self.dir, "two", failure)
        self.assertEqual(found, ({"check_statement"}, []))
        self.assertEqual(planted.failed_lemmas(self.dir, "two", failure + _error(4)), ({"d_one"}, []))

    def test_error_in_non_lemma_command_is_not_blamed_on_previous_lemma(self):
        src = THEORY.replace("end\n", "ML \\<open> fail \\<close>\nend\n")
        (self.dir / "two" / "T.thy").write_text(src, encoding="utf-8")
        self.assertEqual(planted.failed_lemmas(self.dir, "two", _error(7)), (set(), ["T.thy:7"]))

    def test_error_before_first_command_does_not_crash(self):
        (self.dir / "two" / "T.thy").write_text("(* bad header *)\n" + THEORY, encoding="utf-8")
        self.assertEqual(planted.failed_lemmas(self.dir, "two", _error(1)), (set(), ["T.thy:1"]))

    def test_an_edit_can_name_its_own_file(self):
        first = {"find": "a", "replace": "b"}
        second = {"file": "U.thy", "find": "c", "replace": "d"}
        entry = {"id": "x", "file": "T.thy", "edit": [first, second]}
        self.assertEqual(planted.edits_by_file(entry), {"T.thy": [first], "U.thy": [second]})

    def test_plant_applies_multiple_edits_from_entry(self):
        entry = {"id": "multi", "edit": [{"find": "equiv> 1", "replace": "equiv> 2"}, {"find": "d = 1", "replace": "d = 2"}]}
        changed = planted.plant(THEORY, entry)
        self.assertIn("equiv> 2", changed)
        self.assertIn("d = 2", changed)

    def test_ci_runs_when_the_code_it_uses_changes(self):
        used = {
            Path(m.__file__).resolve().relative_to(planted.ROOT).as_posix()
            for m in list(sys.modules.values())
            if getattr(m, "__file__", None)
            and Path(m.__file__).resolve().is_relative_to(planted.ROOT / "proofs")
            and "tests" not in Path(m.__file__).parts
        } - {"proofs/lint.py"}  # loaded by its own tests; lint.yml runs it, not the Isabelle jobs
        self.assertIn("proofs/prover/extraction.py", used)
        theories = {p.relative_to(planted.ROOT).as_posix() for p in planted.THEORIES.glob("*.thy")}
        needs = {
            "isabelle": {*used, "proofs/statements.py", "proofs/statements/thm-12.txt"},
            "planted": {"proofs/planted.py", "proofs/audit.py", "proofs/prover/extraction.py"}
            | {"proofs/planted_errors.toml", "proofs/theories/ROOT", "scripts/isabelle.sh"}
            | theories,
        }
        for part, paths in needs.items():
            for path in sorted(paths):
                with self.subTest(part=part, path=path):
                    self.assertTrue(ci_plan.plan([path])[part])


if __name__ == "__main__":
    unittest.main()
