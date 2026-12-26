"""Tests of ci_plan.py: python3 -m unittest discover -s scripts -p "test_*.py"."""

from __future__ import annotations

import json
import re
import subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import ci_plan  # noqa: E402

WORKFLOWS = ci_plan.ROOT / ".github" / "workflows"


def wanted(*files: str, proven: bool = False) -> set[str]:
    return {name for name, on in ci_plan.plan(list(files), proven).items() if on}


class PlanTests(unittest.TestCase):
    def test_parts_for_a_change(self):
        for path, parts in {
            "proofs/theories/Agentic_Model.thy": {"isabelle", "planted", "refinement"},
            "proofs/theories/skeleton/X.thy": {"isabelle"},
            "evaluation/scenarios/x.toml": {"isabelle", "sel4"},
            "sandbox/model/agentic_model/monitor.py": {"isabelle"},
            "project/plan.toml": {"isabelle"},
            "sandbox/monitor/src/core.c": {"refinement", "sel4"},
            "sandbox/monitor/src/platform_sel4.c": {"sel4"},
            "proofs/refinement/proof/Agentic_C_Cleanup.thy": {"refinement"},
            "proofs/refinement/README.md": {"docs"},
            "sandbox/tests/test_core.py": set(),
            "sandbox/README.md": {"docs"},
            "docs/references.bib": {"docs", "citations"},
            "proofs/theories/skeleton/README.md": {"docs"},
            ".github/workflows/lint.yml": set(),
        }.items():
            with self.subTest(path=path):
                self.assertEqual(wanted(path), parts | {"lint"})

    def test_parts_add_up_over_files(self):
        self.assertEqual(wanted("sandbox/README.md", "sandbox/monitor/src/core.c"), {"lint", "docs", "refinement", "sel4"})

    def test_everything_when_the_plan_or_an_unknown_file_list_changes(self):
        self.assertTrue(all(ci_plan.plan(None).values()))
        self.assertTrue(all(ci_plan.plan(None, proven=True).values()))
        for path in ci_plan.EVERYTHING:
            self.assertTrue((ci_plan.ROOT / path).is_file(), path)
            self.assertEqual(wanted(path), set(ci_plan.PATTERNS))

    def test_a_proven_push_only_refreshes_the_heap(self):
        self.assertEqual(wanted("sandbox/monitor/src/core.c", proven=True), set())
        self.assertEqual(wanted("proofs/theories/Agentic_Model.thy", proven=True), {"isabelle"})

    def test_every_c_file_that_the_proofs_read_runs_them(self):
        folder = ci_plan.ROOT / "proofs" / "refinement"
        theory = (folder / "Agentic_C_Monitor.thy").read_text(encoding="utf-8")
        files = re.findall(r'^(?:include|install)_C_file "([^"]+)"', theory, re.MULTILINE)
        self.assertIn("../../sandbox/monitor/src/core.c", files)
        for name in files:
            path = (folder / name).resolve().relative_to(ci_plan.ROOT).as_posix()
            self.assertIn("refinement", wanted(path), path)

    def test_planted_errors_never_run_without_isabelle(self):
        tracked = subprocess.run(
            ["git", "ls-files"], cwd=ci_plan.ROOT, capture_output=True, text=True, check=True
        ).stdout.splitlines()
        for path in tracked:
            parts = wanted(path)
            self.assertFalse("planted" in parts and "isabelle" not in parts, path)

    def test_an_unusable_base_runs_everything(self):
        with mock.patch("sys.stderr"):
            self.assertIsNone(ci_plan.changed("0" * 40))


class ProvenTests(unittest.TestCase):
    def proven(self, before="parent", tree="same", conclusions=("success",), merge_sha="head"):
        pulls = [{"merge_commit_sha": merge_sha, "merged_at": "x", "head": {"sha": "tested"}}]
        runs = {"check_runs": [{"conclusion": c, "app": {"slug": "github-actions"}} for c in conclusions]}
        answers = {
            ("git", "rev-parse", "HEAD"): "head",
            ("git", "rev-parse", "HEAD^1"): "parent",
            ("gh", "api", "repos/o/r/commits/head/pulls"): json.dumps(pulls),
            ("git", "fetch", "--quiet", "origin", "tested"): "",
            ("git", "rev-parse", "tested^{tree}"): tree,
            ("git", "rev-parse", "HEAD^{tree}"): "same",
            ("gh", "api", "repos/o/r/commits/tested/check-runs?check_name=ci-ok"): json.dumps(runs),
        }
        with mock.patch.object(ci_plan, "_run", lambda *args: answers[args]):
            return ci_plan.is_proven("o/r", before)

    def test_same_files_that_passed(self):
        self.assertTrue(self.proven())

    def test_anything_else_is_not_proven(self):
        for change in (
            {"before": "older"},
            {"tree": "different"},
            {"conclusions": ()},
            {"conclusions": ("failure",)},
            {"conclusions": (None,)},
            {"merge_sha": "other"},
        ):
            with self.subTest(change):
                self.assertFalse(self.proven(**change))

    def test_an_api_error_is_not_proven(self):
        error = subprocess.CalledProcessError(1, "gh")
        with mock.patch.object(ci_plan, "_run", side_effect=error), mock.patch("sys.stderr"):
            self.assertFalse(ci_plan.is_proven("o/r", "parent"))


class WorkflowTests(unittest.TestCase):
    ci = (WORKFLOWS / "ci.yml").read_text(encoding="utf-8")

    def test_the_gate_waits_for_every_job(self):
        jobs = re.findall(r"^  ([\w-]+):$", self.ci.split("\njobs:\n")[1], re.MULTILINE)
        needs = re.search(rf"^  {ci_plan.GATE}:\n(?:    .*\n)*?    needs: \[(.*)\]$", self.ci, re.MULTILINE)[1]
        self.assertEqual(set(needs.split(", ")), set(jobs) - {ci_plan.GATE})

    def test_every_part_is_used(self):
        used = set(re.findall(r"needs\.plan\.outputs\.(\w+)", self.ci))
        self.assertEqual(used, set(ci_plan.PATTERNS))
        self.assertEqual(set(re.findall(r"steps\.plan\.outputs\.(\w+)", self.ci)), used)


if __name__ == "__main__":
    unittest.main()
