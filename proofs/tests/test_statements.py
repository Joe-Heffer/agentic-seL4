"""Tests for the approved-statement check and the proof style lint."""

from __future__ import annotations

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))

from proofs import lint, statements  # noqa: E402

BASE = r"""theory Base
  imports Main
begin

datatype colour = Red | Green nat   \<comment> \<open>a comment\<close>

record item =
  i_colour :: colour
  i_name   :: string

definition good :: "item \<Rightarrow> bool" where
  "good i \<equiv> i_colour i = Red"

definition unrelated :: nat where
  "unrelated \<equiv> 1"

end
"""

TOP = r"""theory Top
  imports Base
begin

(* the main result *)
theorem main:
  assumes "good i" "i_name i = ''a  b''"
  shows "i_colour i \<noteq> Green n"
  using assms by (simp add: good_def)

lemma witness: "good \<lparr>i_colour = Red, i_name = ''x''\<rparr>"
  by (simp add: good_def)

end
"""

PLAN = """[[theorem]]
id = "THM-1"
name = "main"
theory = "Top"
witness = "witness"
status = "proved"
"""


class StatementTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "proofs" / "theories").mkdir(parents=True)
        (self.root / "project").mkdir()
        (self.root / "project" / "plan.toml").write_text(PLAN, encoding="utf-8")
        self.write(BASE, TOP)
        self.assertEqual(self.run_check("--update")[0], 0)

    def write(self, base: str = BASE, top: str = TOP) -> None:
        for name, text in (("Base", base), ("Top", top)):
            (self.root / "proofs" / "theories" / f"{name}.thy").write_text(text, encoding="utf-8")

    def run_check(self, *args: str) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = statements.main(list(args), self.root)
        return code, out.getvalue()

    def change(self, old: str, new: str) -> tuple[int, str]:
        self.assertIn(old, BASE + TOP)
        self.write(BASE.replace(old, new), TOP.replace(old, new))
        return self.run_check()

    def test_unchanged(self):
        self.assertEqual(self.run_check()[0], 0)

    def test_proof_comment_layout_and_keyword_changes_pass(self):
        self.assertEqual(self.change("using assms by (simp add: good_def)", "using assms\n  unfolding good_def by auto")[0], 0)
        self.assertEqual(self.change("(* the main result *)", "(* reworded *)")[0], 0)
        self.assertEqual(self.change(r"\<open>a comment\<close>", r"\<open>other \<open>x\<close>\<close>")[0], 0)
        self.assertEqual(self.change('  assumes "good i" ', '  assumes\n      "good i"\n    ')[0], 0)
        self.assertEqual(self.change("theorem main", "lemma main")[0], 0)

    def test_weakened_theorem_is_reported(self):
        code, out = self.change('assumes "good i"', 'assumes "False" "good i"')
        self.assertEqual(code, 1)
        self.assertIn("THM-1: Top.main: changed", out)

    def test_changed_witness_is_reported(self):
        code, out = self.change('witness: "good', 'witness: "True \\<or> good')
        self.assertEqual(code, 1)
        self.assertIn("THM-1 witness", out)

    def test_changed_definition_is_reported(self):
        code, out = self.change("i_colour i = Red", "False")
        self.assertEqual(code, 1)
        self.assertIn("Base.good: changed", out)

    def test_type_reached_through_a_constructor_or_field_is_reported(self):
        self.assertIn("Base.colour: changed", self.change("Green nat", "Green int")[1])
        self.assertIn("Base.item: changed", self.change("  i_name   :: string", "  i_name   :: string\n  i_x :: nat")[1])

    def test_white_space_inside_a_string_literal_counts(self):
        self.assertEqual(self.change("''a  b''", "''a b''")[0], 1)

    def test_unrelated_definition_is_ignored(self):
        self.assertEqual(self.change(r"unrelated \<equiv> 1", r"unrelated \<equiv> 2")[0], 0)

    def test_new_definition_that_shadows_a_name_is_reported(self):
        code, out = self.change("theorem main", 'definition good where "good i \\<equiv> False"\n\ntheorem main')
        self.assertEqual(code, 1)
        self.assertIn("Top.good: not approved yet", out)

    def test_moving_a_theorem_into_a_locale_is_reported(self):
        self.write(top=TOP.replace("(* the main result *)", 'locale l = assumes no: "False"\nbegin')
                   .replace("lemma witness", "end\n\nlemma witness"))
        code, out = self.run_check()
        self.assertEqual(code, 1)
        self.assertIn("+(in l)", out)
        self.assertIn("Top.l: not approved yet", out)

    def test_removing_a_theorem_from_the_register_is_reported(self):
        (self.root / "project" / "plan.toml").write_text(PLAN.replace('"proved"', '"planned"'), encoding="utf-8")
        self.assertEqual(self.run_check()[0], 1)

    def test_missing_theorem_is_an_error(self):
        self.assertEqual(self.change("theorem main", "theorem other")[0], 2)

    def test_commands_that_can_hide_a_change_are_rejected(self):
        for command in (
            'notation good ("OK _")',
            "no_notation less (infix \"<\" 50)",
            'context assumes "False" begin end',
            "declare [[coercion Suc]]",
            'private definition d where "d = 1"',
            "hide_const good",
            'definition e (infix "~~" 50) where "e a b = (a = b)"',
        ):
            with self.subTest(command):
                self.write(top=TOP.replace("(* the main result *)", command))
                self.assertEqual(self.run_check()[0], 2)

    def test_double_primes_are_not_strings(self):
        self.assertEqual(statements.normalise("s''  = t''"), "s'' = t''")
        self.assertEqual(statements.normalise("f  ''a  b''"), "f ''a  b''")

    def test_the_project_matches_its_record(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            self.assertEqual(statements.main([]), 0, out.getvalue())


class LintTests(unittest.TestCase):
    def lint(self, body: str) -> list[str]:
        return lint.lint_text("T.thy", f"theory T imports Main begin\n{body}\nend\n")

    def test_accepts_ordinary_proofs(self):
        self.assertEqual(self.lint('(* back *)\nlemma a [simp]: "back = x"\n  by (case_tac y) auto'), [])
        self.assertEqual(self.lint("nitpick [expect = none]"), [])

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
