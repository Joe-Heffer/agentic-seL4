"""Unit tests for the check that theories run no ML. Run with: make test"""

from __future__ import annotations

import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import ml_guard  # noqa: E402

CHECKS = Path(ml_guard.__file__).parent / "theories" / "Agentic_Checks.thy"
O, C = "\\<open>", "\\<close>"


def errors(body: str, theory: str = "T") -> list[str]:
    raw = f"theory {theory} imports Main begin\n{body}\nend\n"
    return [message for _, message in ml_guard.ml_errors(theory, raw)]


class MlGuardTests(unittest.TestCase):
    def assertRejected(self, body: str, theory: str = "T") -> None:
        self.assertTrue(errors(body, theory), body)

    def test_every_command_that_takes_ml(self):
        for command in (
            "ML", "ML_command", "ML_export", "ML_prf", "ML_val", "SML_export", "SML_import", "setup", "local_setup",
            "declaration", "syntax_declaration", "parse_translation", "print_translation", "typed_print_translation",
            "parse_ast_translation", "print_ast_translation",
        ):  # fmt: skip
            with self.subTest(command):
                self.assertEqual(errors(f"{command} {O}val x = 1{C}"), [f"{command!r} is not on the list of commands known not to run ML"])
        for command in ("attribute_setup", "method_setup", "oracle", "simproc_setup"):
            with self.subTest(command):
                self.assertRejected(f"{command} foo = {O}x{C}")
        for command in ("ML_file", "ML_file_debug", "ML_file_no_debug", "SML_file", "SML_file_debug", "SML_file_no_debug"):
            with self.subTest(command):
                self.assertRejected(f'{command} "x.ML"')

    def test_commands_that_run_generated_code(self):
        self.assertRejected('code_printing constant c \\<rightharpoonup> (Eval) "evil ()"')
        self.assertRejected("code_reflect X functions c")

    def test_a_command_needs_no_space_or_new_line_before_it(self):
        for before in ("lemma a: True by simp ", "lemma a: True by simp-", "declare [[x=5]]", "lemmas a = b 5", 'term "x"', "\t"):
            with self.subTest(before):
                self.assertRejected(f"{before}ML{O}x{C}")

    def test_proof_methods(self):
        for name in (
            "tactic", "raw_tactic", "Pure.tactic", '"tactic"', '"Pure.raw_tactic"', '"\\116actic"',
            f"{O}tactic{C}", f"{O}Pure.raw_tactic{C}",
        ):  # fmt: skip
            with self.subTest(name):
                self.assertRejected(f"lemma True by ({name} {O}x{C})")

    def test_antiquotations(self):
        for text in (
            f"@{{ML {O}x{C}}}", f"@{{ ML_type {O}x{C}}}", f'@{{"ML" {O}x{C}}}', f"\\<^ML>{O}x{C}",
            f"\\<^ML>[source]{O}x{C}", f'@{{lemma "True" by (simp)}}', f"{O}@{{ML x}}{C}",
            f"@{{term.x y}}", f"@{{term-x y}}", f"@{{text\\<^sub>1 x}}", f"@{{thm/x}}",
        ):  # fmt: skip
            for where in (f"text {O}{text}{C}", f"section {O}{text}{C}", f"lemma a: True \\<comment> {O}{text}{C} by simp"):
                with self.subTest(where):
                    self.assertRejected(where)
        self.assertRejected('lemma "True \\<comment> \\<open>\\064{ML x}\\<close>"')

    def test_a_character_cannot_hide_a_command(self):
        self.assertRejected(f"text {O} ‹ {C}\nML {O}x{C}\ntext {O} › {C}")
        self.assertRejected(f"text {{* (* *}}\nML {O}x{C}\ntext {{* *) *}}")

    def test_what_theories_may_use(self):
        for body in (
            f"(* ML {O}x{C} ‹ *)",
            f"text {O} ML, setup and tactic are words here. {C}",
            f"text {O} \\<^item> @{{term x}} and @{{term[show_types] x}} and \\<^emph>{O}y{C} and @{{thm conjI}} {C}",
            f"text {O} {{* ok *}} {C}",
            'definition ML_x where "ML_x \\<equiv> setup"',
            'lemma tactic_ok: "True" and b.ML: "True" by simp_all',
            'fun f where "f 0 = 1"\nexport_code f in SML module_name M file_prefix "m"',
            'lemma a: "r\\<^sup>*\\<^sup>* x y" by (rule rtranclp.rtrancl_refl)',
        ):
            with self.subTest(body):
                self.assertEqual(errors(body), [])

    def test_only_the_reviewed_ml_is_accepted(self):
        raw = CHECKS.read_text(encoding="utf-8")
        self.assertEqual(ml_guard.ml_errors("Agentic_Checks", raw), [])
        self.assertTrue(ml_guard.ml_errors("Other", raw))
        for old, new in (
            ("[] => ()", "_ => ()"),
            ("Thm_Deps.all_oracles checked", "take 0 (Thm_Deps.all_oracles checked)"),
            ("ML \\<open>\n  local", "ML_val \\<open>\n  local"),
            ("needed_low_equiv};\n\\<close>\n\nend", "needed_low_equiv}; evil ();\n\\<close>\n\nend"),
            ("needed_low_equiv};\n\\<close>\n\nend", "needed_low_equiv[quick]};\n\\<close>\n\nend"),
            ("\nend", "\nML \\<open>val x = 1\\<close>\nend"),
        ):
            with self.subTest(new):
                at = raw.rindex(old)
                self.assertTrue(ml_guard.ml_errors("Agentic_Checks", raw[:at] + new + raw[at + len(old) :]))
        # A new theorem adds names and calls, which need no change to the reviewed ML.
        more = raw.replace("needed_low_equiv};\n  val _", "needed_low_equiv check_b};\n  val _")
        more = more.replace("\nend\n", '\nML \\<open>\n  check_statement "THM-13" @{thms b} [] [];\n\\<close>\n\nend\n')
        self.assertNotEqual(more, raw)
        self.assertEqual(ml_guard.ml_errors("Agentic_Checks", more), [])

    def test_command_lists_are_for_the_isabelle_version_in_use(self):
        self.assertFalse(ml_guard.ALLOWED & ml_guard.OTHER_COMMANDS)
        root = os.path.join(os.path.dirname(__file__), "..", "..")
        for path in ("scripts/isabelle.sh", "proofs/docker/Dockerfile"):
            with open(os.path.join(root, path), encoding="utf-8") as f:
                self.assertIn(f"makarius/isabelle:{ml_guard.ISABELLE_VERSION}", f.read(), "list the commands again")


if __name__ == "__main__":
    unittest.main()
