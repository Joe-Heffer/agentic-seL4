"""Unit tests for the planted-error runner. Run with: make test"""

from __future__ import annotations

import contextlib
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import planted  # noqa: E402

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

    def test_text_to_replace_must_be_unique(self):
        for find in ("absent", "lemma"):
            with self.assertRaises(planted.PlantError):
                planted.plant(THEORY, {"id": "x", "find": find, "replace": ""})

    def test_caught(self):
        self.assertEqual(self.judge("Finished Planted_baseline (0:00:01)\n" + _error(4)), [])

    def test_not_caught(self):
        problems = self.judge("Finished Planted_baseline (0:00:01)\nFinished Planted_two (0:00:01)\n")
        self.assertIn("NOT CAUGHT", problems[0])

    def test_broken_baseline_fails(self):
        self.assertIn("unchanged theories", self.judge(_error(4))[0])

    def test_wrong_lemma_definition_or_no_result(self):
        ok = "Finished Planted_baseline (0:00:01)\n"
        self.assertIn("expected d_one", self.judge(ok + _error(6))[0])
        self.assertIn("other than a proof", self.judge(ok + _error(2))[0])
        self.assertIn("no result", self.judge(ok)[0])
        self.assertIn("failures were none", self.judge(ok + "Planted_two FAILED\n*** Timeout\n")[0])


if __name__ == "__main__":
    unittest.main()
