"""Unit tests for the Isabelle/HOL proof auditor. Run with: make test"""

from __future__ import annotations

import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import audit  # noqa: E402
import statements  # noqa: E402


def _root_file(theories: list[str]) -> str:
    return "session Agentic_seL4 = HOL +\n  options [timeout = 300]\n  theories\n    " + "\n    ".join(theories) + "\n"


def _checks(*names: str, theory: str = "T") -> str:
    """An Agentic_Checks theory covering ``names``, all of which state True."""
    lemmas = "".join(f'lemma check_{n}: "True"\n  by (fact {n})\n' for n in names)
    listed = " ".join(f"check_{n}" for n in names)
    return f"theory Agentic_Checks imports {theory} begin\n{lemmas}ML \\<open> val x = @{{thms {listed}}} \\<close>\nend\n"


def _write_statements(root: Path, plan: dict) -> None:
    out = root / "proofs" / "statements"
    out.mkdir(parents=True, exist_ok=True)
    for name, text in statements.expected(plan, statements.Theories(root / "proofs" / "theories")).items():
        (out / name).write_text(text, encoding="utf-8")


def _make_tree(root: Path, theories: dict[str, str], provenance: dict[str, str] | None = None) -> None:
    thy_dir = root / "proofs" / "theories"
    thy_dir.mkdir(parents=True, exist_ok=True)
    for name, body in theories.items():
        (thy_dir / name).write_text(body, encoding="utf-8")
    names = [n.removesuffix(".thy") for n in theories]
    if "ROOT" not in theories:
        (thy_dir / "ROOT").write_text(_root_file(names), encoding="utf-8")
    if provenance:
        prov_dir = root / "proofs" / "provenance"
        prov_dir.mkdir(parents=True, exist_ok=True)
        for name, body in provenance.items():
            (prov_dir / name).write_text(body, encoding="utf-8")


class StripAndScanTests(unittest.TestCase):
    def test_ignores_nested_comments_strings_and_cartouches(self):
        src = (
            "theory Test imports Main begin\n"
            "(* outer (* nested sorry axiomatization *) still comment oracle *)\n"
            "text \\<open> sorry oops \\<open> Skip_Proof quick_and_dirty \\<close> \\<close>\n"
            'definition note :: string where "note = \'\'sorry axiomatization\'\'"\n'
            'lemma real_ok: "True"\n'
            "  by simp\n"
            "end\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"Test.thy": src})
            res = audit.audit(None, root)
            self.assertTrue(res.ok)
            self.assertEqual(res.sorries, [])
            self.assertEqual(res.axioms, [])
            self.assertEqual([d.name for d in res.theorems_found["Test"]], ["real_ok"])
            self.assertFalse(res.theorems_found["Test"][0].has_sorry)

    def test_detects_real_sorries_and_forbidden_tokens_with_line_numbers(self):
        src = (
            "theory Bad imports Main begin\n"
            "axiomatization foo :: nat\n"
            "lemma l1: True\n"
            "  sorry\n"
            "lemma l2: False\n"
            "  oops\n"
            "oracle bar = ‹fn _ => error›\n"
            "ML ‹Skip_Proof.cheat_tac›\n"
            "end\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"Bad.thy": src})
            res = audit.audit(None, root)
            self.assertFalse(res.ok)
            self.assertEqual([(f.token, f.line) for f in res.sorries], [("sorry", 4), ("oops", 6)])
            self.assertEqual(
                [(f.token, f.line) for f in res.axioms],
                [
                    ("axiomatization", 2),
                    ("oracle", 7),
                    ("Skip_Proof", 8),
                    ("cheat_tac", 8),
                ],
            )
            decls = {d.name: d for d in res.theorems_found["Bad"]}
            self.assertTrue(decls["l1"].has_sorry)
            self.assertTrue(decls["l2"].has_sorry)

    def test_detects_skip_proof_outside_cartouche_and_in_tactic(self):
        src = "theory Bad2 imports Main begin\nlemma x: True by (tactic \"Skip_Proof\")\nSkip_Proof\nend\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"Bad2.thy": src})
            res = audit.audit(None, root)
            self.assertEqual(
                [(f.token, f.line) for f in res.axioms],
                [("Skip_Proof", 2), ("Skip_Proof", 3)],
            )

    def test_scans_ml_blocks_and_respects_comments_and_doc_cartouches(self):
        src = (
            "theory MlChecks imports Main begin\n"
            "text ‹Skip_Proof quick_and_dirty add_oracle cheat_tac›\n"
            "ML ‹ (* Skip_Proof add_oracle *) 1 + 1 ›\n"
            "ML \\<open>\n"
            "  Config.put quick_and_dirty true\n"
            "\\<close>\n"
            "setup ‹Thm.add_oracle (Binding.name \"bad\", fn x => x)›\n"
            "local_setup ‹fn ctxt => (Skip_Proof.make_thm ctxt @{prop False}; ctxt)›\n"
            "declaration (pervasive) ‹fn _ => Thm.add_axiom›\n"
            "method_setup foo = ‹\n"
            "  Scan.succeed (fn ctxt => SIMPLE_METHOD (cheat_tac ctxt 1))\n"
            "› \"harmless description\"\n"
            "ML ‹val k = \"quick_and_dirty\"›\n"
            "ML ‹val s = \"(*\"; val _ = Skip_Proof.cheat_tac›\n"
            "end\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"MlChecks.thy": src})
            res = audit.audit(None, root)
            self.assertFalse(res.ok)
            self.assertEqual(
                [(f.token, f.line) for f in res.axioms],
                [
                    ("quick_and_dirty", 5),
                    ("add_oracle", 7),
                    ("Skip_Proof", 8),
                    ("add_axiom", 9),
                    ("cheat_tac", 11),
                    ("quick_and_dirty", 13),
                    ("Skip_Proof", 14),
                    ("cheat_tac", 14),
                ],
            )

    def test_scans_ml_file_and_rejects_missing_or_escaping_paths(self):
        thy_ok = 'theory Ok imports Main begin\nML_file "helper.ML"\nend\n'
        thy_bad = 'theory Dirty imports Main begin\nML_file ‹bad.ML›\nend\n'
        thy_missing = 'theory Miss imports Main begin\nML_file "does_not_exist.ML"\nend\n'
        thy_escape = 'theory Esc imports Main begin\nML_file "../escape.ML"\nend\n'

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"Ok.thy": thy_ok})
            (root / "proofs" / "theories" / "helper.ML").write_text(
                "(* Skip_Proof in comment is ok *)\nval x = 1\n", encoding="utf-8"
            )
            res = audit.audit(None, root)
            self.assertTrue(res.ok)
            self.assertEqual(res.axioms, [])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"Dirty.thy": thy_bad})
            (root / "proofs" / "theories" / "bad.ML").write_text(
                "val a = 1\nval b = Skip_Proof.cheat_tac\n", encoding="utf-8"
            )
            res = audit.audit(None, root)
            self.assertFalse(res.ok)
            self.assertEqual(
                [(f.file, f.token, f.line) for f in res.axioms],
                [
                    ("proofs/theories/bad.ML", "Skip_Proof", 2),
                    ("proofs/theories/bad.ML", "cheat_tac", 2),
                ],
            )

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"Miss.thy": thy_missing})
            res = audit.audit(None, root)
            self.assertFalse(res.ok)
            self.assertTrue(any("not found" in e for e in res.errors))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"Esc.thy": thy_escape})
            (root / "proofs" / "escape.ML").write_text("val x = 1\n", encoding="utf-8")
            res = audit.audit(None, root)
            self.assertFalse(res.ok)
            self.assertTrue(any("escapes" in e for e in res.errors))


class TheoremAndWitnessTests(unittest.TestCase):
    def test_proved_fails_if_missing(self):
        plan = {
            "theorem": [
                {
                    "id": "THM-01",
                    "name": "missing_thm",
                    "theory": "Empty",
                    "dynamic_policy": False,
                    "status": "proved",
                    "proved_by": "human",
                }
            ]
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"Empty.thy": "theory Empty imports Main begin\nend\n"})
            res = audit.audit(plan, root)
            self.assertFalse(res.ok)
            self.assertTrue(any("not found" in e for e in res.errors))

    def test_proved_fails_if_contains_sorry(self):
        src = "theory T imports Main begin\nlemma foo: True\n  sorry\nend\n"
        plan = {
            "theorem": [
                {
                    "id": "THM-01",
                    "name": "foo",
                    "theory": "T",
                    "dynamic_policy": False,
                    "status": "proved",
                    "proved_by": "human",
                }
            ]
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"T.thy": src})
            res = audit.audit(plan, root)
            self.assertFalse(res.ok)
            self.assertTrue(any("sorry/oops" in e for e in res.errors))

    def test_skeleton_theorem_can_be_stated_but_not_proved(self):
        src = (
            "theory S imports Main begin\n"
            'lemma leaf: "False"\n  sorry\n'
            'theorem top: "False"\n  by (rule leaf)\n'
            "end\n"
        )
        thm = {
            "id": "T1", "name": "top", "theory": "S", "dynamic_policy": False, "proved_by": "human",
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "proofs" / "theories" / "skeleton").mkdir(parents=True)
            _make_tree(root, {"skeleton/S.thy": src})
            stated = audit.audit({"theorem": [thm | {"status": "stated"}]}, root)
            self.assertTrue(stated.ok, stated.errors)
            self.assertEqual(len(stated.sorries), 1)
            proved = audit.audit({"theorem": [thm | {"status": "proved"}]}, root)
            self.assertTrue(any("proof skeleton" in e for e in proved.errors))

    def test_dynamic_policy_requires_proved_witness(self):
        src_no_witness = "theory T imports Main begin\nlemma dyn: True by simp\nend\n"
        src_sorry_witness = (
            "theory T imports Main begin\n"
            "lemma dyn: True by simp\n"
            "lemma dyn_nv: True sorry\n"
            "end\n"
        )
        src_ok = (
            "theory T imports Main begin\n"
            "lemma dyn: True by simp\n"
            "lemma dyn_nv: True by simp\n"
            "end\n"
        )
        plan = {
            "theorem": [
                {
                    "id": "THM-05",
                    "name": "dyn",
                    "theory": "T",
                    "dynamic_policy": True,
                    "witness": "dyn_nv",
                    "status": "proved",
                    "proved_by": "human",
                }
            ]
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"T.thy": src_no_witness})
            res = audit.audit(plan, root)
            self.assertFalse(res.ok)
            self.assertTrue(any("witness" in e for e in res.errors))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"T.thy": src_sorry_witness})
            res = audit.audit(plan, root)
            self.assertFalse(res.ok)
            self.assertTrue(any("sorry/oops" in e for e in res.errors))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"T.thy": src_ok, "Agentic_Checks.thy": _checks("dyn", "dyn_nv")})
            _write_statements(root, plan)
            res = audit.audit(plan, root)
            self.assertTrue(res.ok)
            self.assertEqual(res.errors, [])


class ProvenanceTests(unittest.TestCase):
    def test_ai_theorem_requires_valid_provenance(self):
        src = "theory T imports Main begin\nlemma ai_thm: True by simp\nend\n"
        base_thm = {
            "id": "THM-02",
            "name": "ai_thm",
            "theory": "T",
            "dynamic_policy": False,
            "status": "proved",
            "proved_by": "ai-auto",
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"T.thy": src})
            res = audit.audit({"theorem": [base_thm]}, root)
            self.assertFalse(res.ok)
            self.assertTrue(any("provenance" in e for e in res.errors))

        valid_prov = (
            'theorem = "ai_thm"\n'
            'model = "test-model"\n'
            'prompt = "Prove ai_thm using simp"\n'
            'tool_version = "0.1.0"\n'
            "date = 2026-12-20\n"
        )
        thm_with_prov = dict(base_thm, provenance="proofs/provenance/thm-02.toml")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(
                root, {"T.thy": src, "Agentic_Checks.thy": _checks("ai_thm")}, {"thm-02.toml": valid_prov}
            )
            _write_statements(root, {"theorem": [thm_with_prov]})
            res = audit.audit({"theorem": [thm_with_prov]}, root)
            self.assertTrue(res.ok)
            self.assertEqual(res.errors, [])

        bad_prov = 'theorem = "other"\nmodel = "m"\nprompt = "p"\ntool_version = "1"\ndate = "2026-12-20"\n'
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(root, {"T.thy": src}, {"thm-02.toml": bad_prov})
            res = audit.audit({"theorem": [thm_with_prov]}, root)
            self.assertFalse(res.ok)
            self.assertTrue(any("TOML date" in e for e in res.errors))
            self.assertTrue(any("records theorem" in e for e in res.errors))


class MeaningTests(unittest.TestCase):
    """Checks on what a proved theorem says and whether Isabelle builds it."""

    SRC = (
        "theory T imports Main begin\n"
        'definition small :: "nat \\<Rightarrow> bool" where "small n \\<equiv> n < 5"\n'
        'definition unused :: "nat" where "unused \\<equiv> 1"\n'
        'lemma main:\n  assumes "small n"\n  shows "n < 9"\n  using assms by (simp add: small_def)\n'
        'lemma small_needed: "\\<not> (9::nat) < 9" by simp\n'
        "end\n"
    )
    CHECKS = (
        "theory Agentic_Checks imports T begin\n"
        'lemma check_main:\n  assumes "small n"\n  shows "n < 9"\n  by (fact main[OF assms])\n'
        "ML \\<open> val x = @{thms check_main small_needed} \\<close>\n"
        "end\n"
    )

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.theorem = {
            "id": "THM-01", "name": "main", "theory": "T", "dynamic_policy": False,
            "status": "proved", "proved_by": "human", "hypotheses": {"small n": "small_needed"},
        }  # fmt: skip
        self.plan = {"theorem": [self.theorem]}
        _make_tree(self.root, {"T.thy": self.SRC, "Agentic_Checks.thy": self.CHECKS})
        _write_statements(self.root, self.plan)

    def edit(self, name: str, old: str, new: str) -> None:
        path = self.root / "proofs" / "theories" / name
        text = path.read_text(encoding="utf-8")
        self.assertIn(old, text)
        path.write_text(text.replace(old, new), encoding="utf-8")

    def assertError(self, part: str) -> None:
        errors = audit.audit(self.plan, self.root).errors
        self.assertTrue(any(part in e for e in errors), f"{part!r} not in {errors}")

    def test_accepts_a_theorem_that_meets_every_rule(self):
        self.assertEqual(audit.audit(self.plan, self.root).errors, [])

    def test_theorem_outside_the_session(self):
        self.edit("ROOT", "    T\n", "")
        self.edit("Agentic_Checks.thy", "imports T", "imports Main")
        self.assertError("T.thy is not built")

    def test_theory_built_through_an_import(self):
        self.edit("ROOT", "    T\n", "")
        self.assertEqual(audit.audit(self.plan, self.root).errors, [])

    def test_commented_out_theory_is_not_built(self):
        self.edit("ROOT", "    Agentic_Checks", "    (* Agentic_Checks *)")
        self.assertError("Agentic_Checks.thy is not built")

    def test_root_options_that_skip_proofs(self):
        for option in ("quick_and_dirty", "skip_proofs", 'condition = "X"'):
            with self.subTest(option):
                self.edit("ROOT", "[timeout = 300]", f"[timeout = 300, {option}]")
                self.assertError("must not set")
                self.edit("ROOT", f"[timeout = 300, {option}]", "[timeout = 300]")

    def test_root_must_define_the_session(self):
        self.edit("ROOT", "session Agentic_seL4", "session Other")
        self.assertError("does not define session")

    def test_statement_change_makes_the_snapshot_stale(self):
        self.edit("T.thy", "n < 9", "n < 99")
        self.assertError("thm-01.txt is out of date")

    def test_definition_change_makes_the_snapshot_stale(self):
        self.edit("T.thy", "n < 5", "False")
        self.assertError("thm-01.txt is out of date")

    def test_unrelated_changes_leave_the_snapshot_alone(self):
        self.edit("T.thy", "equiv> 1", "equiv> 2")
        self.edit("T.thy", "by (simp add: small_def)", "unfolding small_def by simp")
        self.assertEqual(audit.audit(self.plan, self.root).errors, [])

    def test_leftover_snapshot(self):
        (self.root / "proofs" / "statements" / "thm-99.txt").write_text("old", encoding="utf-8")
        self.assertError("thm-99.txt is out of date")

    def test_missing_restatement(self):
        self.edit("Agentic_Checks.thy", "lemma check_main:", "lemma other:")
        self.assertError("has no lemma check_main")

    def test_restatement_must_use_the_original(self):
        self.edit("Agentic_Checks.thy", "by (fact main[OF assms])", "using assms by (simp add: small_def)")
        self.assertError("must be proved by (fact main")

    def test_restatement_must_be_in_the_oracle_check(self):
        self.edit("Agentic_Checks.thy", "@{thms check_main small_needed}", "@{thms small_needed} (* check_main *)")
        self.assertError("check_main is missing from the oracle check")

    def test_every_hypothesis_needs_a_counterexample(self):
        self.theorem["hypotheses"] = {}
        self.assertError("no counterexample registered for hypothesis 'small n'")
        self.theorem["hypotheses"] = {"small n": "absent"}
        self.assertError("counterexample 'absent' not found")
        self.theorem["hypotheses"] = {"small n": "small_needed", "large n": "small_needed"}
        self.assertError("registered hypothesis 'large n' is not in the statement")

    def test_hypotheses_cannot_be_hidden(self):
        self.edit("T.thy", 'shows "n < 9"', 'shows "n > 1 \\<Longrightarrow> n < 9"')
        self.assertError("write every hypothesis under 'assumes'")
        self.edit("T.thy", 'shows "n > 1 \\<Longrightarrow> n < 9"', 'shows "n < 9" if "n > 1"')
        self.assertError("write every hypothesis under 'assumes'")
        self.edit("T.thy", 'shows "n < 9" if "n > 1"', 'shows "n < 9"')
        self.edit("T.thy", "lemma main:", "lemma (in order) main:")
        self.assertError("outside locale order")


class SnapshotTests(unittest.TestCase):
    def test_fields_constructors_and_notation_are_followed(self):
        src = (
            "theory T imports Main begin\n"
            'record st = f_x :: nat\n  f_y :: "nat set"\n'
            "datatype col = Red | Blue nat\n"
            "datatype other = Green\n"
            'notation plus (infixl "+++" 60)\n\n'
            'lemma a: "f_x s = 1 \\<or> c = Blue 1" sorry\n'
            "end\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            _make_tree(Path(tmp), {"T.thy": src})
            theories = statements.Theories(Path(tmp) / "proofs" / "theories")
        text = statements.render(theories, {"id": "THM-01", "name": "a", "theory": "T"})
        self.assertIn("record st", text)
        self.assertIn("datatype col", text)
        self.assertIn("notation plus", text)
        self.assertNotIn("Green", text)


if __name__ == "__main__":
    unittest.main()
