"""Tests for the proof style check."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

import lint  # noqa: E402


class LintTests(unittest.TestCase):
    def lint(self, body: str) -> list[str]:
        return lint.lint_text("T.thy", f"theory T imports Main begin\n{body}\nend\n")

    def test_accepts_ordinary_proofs(self):
        self.assertEqual(self.lint('(* back *)\nlemma a [simp]: "back = x"\n  by (case_tac y) auto'), [])
        self.assertEqual(self.lint("nitpick [expect = none]"), [])

    def test_only_names_that_isabelle_generates_are_reported(self):
        for name in ("x", "xs", "zs", "sa", "pa", "dma", "pda", "extra"):
            with self.subTest(name):
                self.assertEqual(self.lint(f"  apply (case_tac {name})"), [])
        for name in ("xa", "xb", "yc", "xaa"):
            with self.subTest(name):
                self.assertEqual(len(self.lint(f"  apply (case_tac {name})")), 1)

    def test_reports_each_rule(self):
        for body in (
            "  back",
            "  sledgehammer",
            "  nitpick",
            "  quickcheck [size = 3]",
            "  apply (case_tac xa)",
            'lemma [simp]: "True"',
        ):
            with self.subTest(body):
                found = self.lint(body)
                self.assertEqual(len(found), 1)
                self.assertTrue(found[0].startswith("T.thy:2: "))

    def test_unused_lemmas(self):
        theories = {"T.thy": 'theory T imports Main begin\nlemma a: "True" by simp\nlemma b: "True" by (rule a)\n'
                             'lemma c [simp]: "True" by simp\nlemma d: "True" by simp\nend\n'}
        self.assertEqual(lint.unused_lemmas(theories, {"d"}), ["T.thy:3: lemma 'b' is not used"])


if __name__ == "__main__":
    unittest.main()
