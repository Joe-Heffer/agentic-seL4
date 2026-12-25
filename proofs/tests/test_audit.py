"""Unit tests for the Isabelle/HOL proof auditor. Run with: make test"""

from __future__ import annotations

import os
import re
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import audit  # noqa: E402
import statements  # noqa: E402


def _root_file(theories: list[str]) -> str:
    return "session Agentic_seL4 = HOL +\n  options [timeout = 300]\n  theories\n    " + "\n    ".join(theories) + "\n"


# The audit accepts only the reviewed ML, so the test theories use the project's own blocks.
_ORACLE_CHECK = re.search(
    r"^ML \\<open>\n  val checked =.*?\\<close>\n",
    (audit.ROOT / "proofs" / "theories" / "Agentic_Checks.thy").read_text(encoding="utf-8"),
    re.MULTILINE | re.DOTALL,
).group()


def _oracle_check(names: str) -> str:
    return re.sub(r"@\{thms [^}]*\}", lambda _: f"@{{thms {names}}}", _ORACLE_CHECK)


def _checks(tid: str, *names: str, theory: str = "T") -> str:
    """An Agentic_Checks theory for a theorem and its witness, if any, which all state True."""
    lemmas = "".join(f'lemma check_{n}: "True"\n  by (fact {n})\n' for n in names)
    listed = " ".join(f"check_{n}" for n in names)
    witness = f"@{{thms {names[1]}}}" if len(names) > 1 else "[]"
    return (
        f"theory Agentic_Checks imports {theory} begin\n{lemmas}"
        f"{_oracle_check(listed)}"
        f'ML \\<open> check_statement "{tid}" @{{thms {names[0]}}} {witness} [] \\<close>\nend\n'
    )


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
            self.assertEqual(res.axioms, [])
            self.assertEqual(len(res.errors), 1)
            self.assertIn("'ML_file' is not on the list", res.errors[0])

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

    def test_detects_quoted_config_options_in_attributes(self):
        cases = (
            ('declare [[ "quick_and_dirty" = true ]]', "quick_and_dirty"),
            ('using [[ "quick_and_dirty" = true ]]', "quick_and_dirty"),
            ("declare [[ \\<open>quick_and_dirty\\<close> = true ]]", "quick_and_dirty"),
            ('declare [[ "skip_proofs" = true ]]', "skip_proofs"),
        )
        for line, token in cases:
            with self.subTest(line), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _make_tree(root, {"Attr.thy": f"theory Attr imports Main begin\n{line}\nend\n"})
                res = audit.audit(None, root)
                self.assertFalse(res.ok)
                self.assertEqual([(f.token, f.line) for f in res.axioms], [(token, 2)])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_tree(
                root,
                {"AttrOk.thy": 'theory AttrOk imports Main begin\ndeclare [[ (* "quick_and_dirty" *) simp ]]\nend\n'},
            )
            res = audit.audit(None, root)
            self.assertTrue(res.ok)
            self.assertEqual(res.axioms, [])

    def test_subdirectory_agentic_checks_gets_no_ml_exception(self):
        checks_src = (audit.ROOT / "proofs" / "theories" / "Agentic_Checks.thy").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            skel_dir = root / "proofs" / "theories" / "skeleton"
            skel_dir.mkdir(parents=True, exist_ok=True)
            (skel_dir / "Agentic_Checks.thy").write_text(checks_src, encoding="utf-8")
            res = audit.audit(None, root)
            self.assertFalse(res.ok)
            self.assertTrue(any("is not on the list of commands known not to run ML" in e for e in res.errors))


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
            _make_tree(root, {"T.thy": src_ok, "Agentic_Checks.thy": _checks("THM-05", "dyn", "dyn_nv")})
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
                root, {"T.thy": src, "Agentic_Checks.thy": _checks("THM-02", "ai_thm")}, {"thm-02.toml": valid_prov}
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
        "end\n"
    )
    CHECKS = (
        "theory Agentic_Checks imports T begin\n"
        'lemma check_main:\n  assumes "small n"\n  shows "n < 9"\n  by (fact main[OF assms])\n'
        'lemma small_needed: "\\<not> (\\<forall>n. n < 9)" by (metis less_irrefl)\n'
        + _oracle_check("check_main small_needed")
        +
        'ML \\<open> check_statement "THM-01" @{thms main} [] @{thms small_needed} \\<close>\n'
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

    def test_root_options_other_than_timeout(self):
        # Isabelle reads \\095 in a quoted name as an underscore.
        for option in ('"skip\\095proofs" = true', "ML_process_policy = x", "document = pdf"):
            with self.subTest(option):
                self.edit("ROOT", "[timeout = 300]", f"[timeout = 300, {option}]")
                self.assertError("may set only the option 'timeout'")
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
        for bad in (
            "using assms by (simp add: small_def)",
            "apply simp by (fact main[OF assms])",
            "by (fact main[OF assms], simp)",
        ):
            with self.subTest(bad):
                self.edit("Agentic_Checks.thy", "by (fact main[OF assms])", bad)
                self.assertError("must be proved by (fact main")
                self.edit("Agentic_Checks.thy", bad, "by (fact main[OF assms])")
        self.edit("Agentic_Checks.thy", "by (fact main[OF assms])", 'by simp\ncorollary decoy: "True" by (fact main[OF assms])')
        self.assertError("must be proved by (fact main")

    def test_restatement_must_be_in_the_oracle_check(self):
        self.edit("Agentic_Checks.thy", "@{thms check_main small_needed}", "@{thms small_needed} (* check_main *)")
        self.assertError("check_main is missing from the oracle check")
        self.edit("Agentic_Checks.thy", "@{thms small_needed} (* check_main *)", "@{thms check_main}")
        self.assertError("small_needed is missing from the oracle check")
        self.edit("Agentic_Checks.thy", "@{thms check_main}", "@{thms check_main small_needed}")
        self.edit("Agentic_Checks.thy", "Thm_Deps.all_oracles checked", "checked")
        self.assertError("check_main is missing from the oracle check")

    def test_denied_handles_typed_binders_and_rejects_extra_conjuncts(self):
        def decl(prop: str) -> statements.Declaration:
            return statements.Declaration("h", "lemma", "T", f'lemma h: "{prop}"', "", (0, 0))

        self.assertEqual(statements.denied(decl(r"\<not> (\<forall>(n::nat). n < 9)")), "n < 9")
        self.assertEqual(statements.denied(decl(r"\<not> (\<forall>(n::nat) m. n < m)")), "n < m")
        self.assertIsNone(statements.denied(decl(r"\<not> (\<forall>x. True) \<and> (\<forall>n. n < 9)")))

    def test_every_hypothesis_needs_a_counterexample(self):
        self.theorem["hypotheses"] = {}
        self.assertError("no counterexample registered for hypothesis 'small n'")
        self.theorem["hypotheses"] = {"small n": "absent"}
        self.assertError("counterexample 'absent' not found")
        self.theorem["hypotheses"] = {"small n": "small_needed", "large n": "small_needed"}
        self.assertError("registered hypothesis 'large n' is not in the statement")

    def test_counterexample_must_deny_the_theorem_without_the_hypothesis(self):
        said = '"\\<not> (\\<forall>n. n < 9)"'
        for other in ('"True"', '"\\<not> (\\<forall>n. n < 8)"', '"\\<not> (\\<forall>n. small n \\<longrightarrow> n < 9)"'):
            with self.subTest(other):
                self.edit("Agentic_Checks.thy", f"small_needed: {said}", f"small_needed: {other}")
                self.assertError("counterexample 'small_needed' must say \"\\<not> (\\<forall>variables. n < 9)\"")
                self.edit("Agentic_Checks.thy", f"small_needed: {other}", f"small_needed: {said}")
        self.edit("Agentic_Checks.thy", f"small_needed: {said}", f'small_needed: assumes False shows {said}')
        self.assertError("counterexample 'small_needed' must say")

    def test_isabelle_must_check_the_parsed_statement(self):
        call = 'check_statement "THM-01" @{thms main} [] @{thms small_needed}'
        for other in ('check_statement "THM-01" @{thms main} [] []', f"(* {call} *)"):
            with self.subTest(other):
                self.edit("Agentic_Checks.thy", call, other)
                self.assertError(f"Agentic_Checks.thy must run {call}")
                self.edit("Agentic_Checks.thy", other, call)

    def test_hypotheses_cannot_be_hidden(self):
        self.edit("T.thy", 'shows "n < 9"', 'shows "n < 9" if "n > 1"')
        self.assertError("write every hypothesis under 'assumes'")
        self.edit("T.thy", 'shows "n < 9" if "n > 1"', 'shows "n < 9"')
        self.edit("T.thy", "lemma main:", "lemma (in order) main:")
        self.assertError("outside locale order")

    def test_hypothesis_in_the_conclusion(self):
        for arrow in ("\\<Longrightarrow>", "==>", "\\<longrightarrow>", "-->"):
            with self.subTest(arrow):
                self.edit("T.thy", 'shows "n < 9"', f'shows "n > 1 {arrow} n < 9"')
                self.assertError("write every hypothesis under 'assumes'")
                self.edit("T.thy", f'shows "n > 1 {arrow} n < 9"', 'shows "n < 9"')

    def test_hypothesis_without_double_quotes(self):
        for extra in ("False", "\\<open>False\\<close>", "and False", 'and x[simp]: "False"', '(is "?P") False'):
            with self.subTest(extra):
                self.edit("T.thy", 'assumes "small n"', f'assumes "small n" {extra}')
                self.assertError("no counterexample registered for hypothesis 'False'")
                self.edit("T.thy", f'assumes "small n" {extra}', 'assumes "small n"')

    def test_statement_that_is_not_understood(self):
        for old, new, message in (
            ('assumes "small n"', 'assumes "small n" ?', "cannot read"),
            ('assumes "small n"', 'assumes "small n"\n  notes TrueI', "'notes' is not accepted here"),
            ('shows "n < 9"', 'obtains "n < 9"', "'obtains' is not accepted here"),
        ):
            with self.subTest(new):
                self.edit("T.thy", old, new)
                self.assertError(message)
                self.edit("T.thy", new, old)


class SessionTests(unittest.TestCase):
    """The audit must read the same files that Isabelle builds."""

    def errors(self, files: dict[str, str]) -> list[str]:
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for name, text in files.items():
                (directory / name).parent.mkdir(parents=True, exist_ok=True)
                (directory / name).write_text(text, encoding="utf-8")
            self.theories = statements.Theories(directory)
            return self.theories.errors

    def test_session_in_another_directory(self):
        root = _root_file(["T"]).replace("seL4 =", "seL4 in real =")
        thy = "theory T imports Main begin end\n"
        self.assertIn("from another directory", self.errors({"ROOT": root, "T.thy": thy, "real/T.thy": thy})[0])

    def test_imports_are_relative_to_the_importing_file(self):
        files = {
            "ROOT": _root_file(['"lib/A"']),
            "lib/A.thy": "theory A imports B begin end\n",
            "lib/B.thy": "theory B imports Main begin\nno_notation plus (infixl \"+\" 65)\nend\n",
        }
        self.assertEqual(self.errors(files), [])
        self.assertEqual(self.theories.built, ["B", "A"])
        self.assertIn("no_notation", self.theories.ambient_for("A")[0].text)

    def test_ambiguous_import(self):
        thy = "theory B imports Main begin end\n"
        files = {"ROOT": _root_file(['"lib/A"']), "lib/A.thy": "theory A imports B begin end\n"}
        self.assertIn("several files match", self.errors({**files, "lib/B.thy": thy, "B.thy": thy})[0])

    def test_imports_that_are_not_found(self):
        root = _root_file(["T"])
        for name in ("Missing", '"Other.Thing"', '"../Outside"', "HOLX.Y", '"HOL-Library.Multiset"'):
            with self.subTest(name):
                self.assertTrue(self.errors({"ROOT": root, "T.thy": f"theory T imports {name} begin end\n"}))
        for name in ("Main", "Complex_Main"):
            with self.subTest(name):
                self.assertEqual(self.errors({"ROOT": root, "T.thy": f"theory T imports {name} begin end\n"}), [])
        self.assertIn("cannot find", self.errors({"ROOT": root})[0])

    def test_root_parent_must_be_hol_or_pure(self):
        thy = "theory T imports Main begin end\n"
        for parent in ('"HOL-ex"', '"HOL-Library"'):
            with self.subTest(parent):
                root = _root_file(["T"]).replace("= HOL +", f"= {parent} +")
                self.assertTrue(any("must extend HOL or Pure" in e for e in self.errors({"ROOT": root, "T.thy": thy})))

    def test_root_allows_brackets_in_description(self):
        thy = "theory T imports Main begin end\n"
        root = _root_file(["T"]).replace("  options", '  description "Agentic-seL4 [v1]"\n  options')
        self.assertEqual(self.errors({"ROOT": root, "T.thy": thy}), [])

    def test_root_rejects_character_escapes_outside_options(self):
        thy = "theory Agentic_Model imports Main begin end\n"
        root = _root_file(['"Agentic\\095Model"'])
        self.assertTrue(
            any("may set only the option 'timeout'" in e for e in self.errors({"ROOT": root, "Agentic_Model.thy": thy}))
        )


class SnapshotTests(unittest.TestCase):
    """Which definitions a snapshot shows."""

    def load(self, *bodies: str) -> statements.Theories:
        """Theories T0, T1, ..., each importing the one before."""
        with tempfile.TemporaryDirectory() as tmp:
            _make_tree(
                Path(tmp),
                {
                    f"T{i}.thy": f"theory T{i} imports {f'T{i - 1}' if i else 'Main'} begin\n{body}\nend\n"
                    for i, body in enumerate(bodies)
                },
            )
            return statements.Theories(Path(tmp) / "proofs" / "theories")

    def snapshot(self, *bodies: str) -> str:
        theories = self.load(*bodies)
        self.assertEqual(theories.errors, [])
        text = statements.render(theories, {"id": "THM-01", "name": "a", "theory": theories.built[-1]})
        self.assertIsNotNone(text)
        return text

    def test_fields_constructors_and_notation_are_followed(self):
        text = self.snapshot(
            'record st = f_x :: nat\n  f_y :: "nat set"\n'
            "datatype col = Red | Blue nat\n"
            "datatype other = Green\n"
            'notation plus (infixl "+++" 60)\n\n'
            'lemma a: "f_x s = 1 \\<or> c = Blue 1" sorry'
        )
        self.assertIn("record st", text)
        self.assertIn("datatype col", text)
        self.assertIn("notation plus", text)
        self.assertNotIn("Green", text)

    def test_infix_and_mixfix_notation(self):
        for notation, use in (
            ('(infix "\\<approx>" 50)', "s \\<approx> t"),
            ("(infix \\<open>\\<approx>\\<close> 50)", "s \\<approx> t"),
            ('(binder "ALLOW " 10)', "ALLOW x. P x"),
            ('("_ \\<turnstile> _ \'_ok" [50, 50] 50)', "s \\<turnstile> t _ok"),
            ("(\\<open>(\\<open>notation=\\<open>x\\<close>\\<close>_/ \\<approx> _)\\<close> [50, 50] 50)", "s \\<approx> t"),
        ):
            with self.subTest(notation):
                body = f"definition indist {notation} where \"indist \\<equiv> x\"\nlemma a: \"%s\" sorry"
                self.assertIn("definition indist", self.snapshot(body % use))
                self.assertNotIn("definition indist", self.snapshot(body % "s = t"))

    def test_notation_added_later(self):
        text = self.snapshot(
            'definition indist where "indist s t \\<equiv> s = t"\nnotation indist (infix "\\<approx>" 50)\n'
            'lemma a: "s \\<approx> t" sorry'
        )
        self.assertIn("definition indist", text)

    def test_every_name_in_a_mutual_definition(self):
        ev = 'fun ev :: "nat \\<Rightarrow> bool" and od :: "nat \\<Rightarrow> bool" where "ev 0 = True" | "od 0 = False"'
        ind = "inductive base :: \"nat \\<Rightarrow> bool\" and secure where \"base 0\" | \"base n \\<Longrightarrow> secure n\""
        types = "datatype 'a one = One 'a and ('a, 'b) two = Two 'a 'b"
        for source, use in ((ev, "od 1"), (ind, "secure 1"), (types, "x = Two 1 2"), (types, "(x :: ('a, 'b) two) = y")):
            with self.subTest(use):
                self.assertIn(source, self.snapshot(f'{source}\nlemma a: "{use}" sorry'))

    def test_private_definitions(self):
        text = self.snapshot(
            'context begin\nprivate definition hidden where "hidden \\<equiv> True"\nlemma a: "hidden" sorry\nend'
        )
        self.assertIn("definition hidden", text)

    def test_overloaded_operators(self):
        text = self.snapshot(
            'definition low where "low x \\<equiv> x"\ndatatype lv = Lo | Hi\ninstantiation lv :: ord\nbegin\n\n'
            'definition less_eq_lv where\n  "less_eq_lv a b = low (a = b)"\n\n'
            'definition "less_lv a b = (a \\<noteq> (b :: lv))"\n\ninstance ..\n\nend\n'
            'lemma a: "s \\<le> t" sorry'
        )
        for part in ("instantiation lv", '"less_eq_lv a b', '"less_lv a b', "definition low"):
            self.assertIn(part, text)

    def test_locales_classes_and_derived_names(self):
        for source, use in (
            ("locale sys = fixes s assumes \"s = 0\"", "sys x"),
            ("class secure = fixes sec :: 'a", "sec = x"),
            ("record st = f_x :: nat", "s = f_x_update g t"),
            ("datatype col = Red | Blue", "case_col a b c"),
            ("typedef small = \"{0::nat}\" by simp", "Rep_small x = 0"),
            ("typedef small = \"{0::nat}\" morphisms out into by simp", "out x = 0"),
        ):
            with self.subTest(use):
                self.assertIn(source.removesuffix(" by simp"), self.snapshot(f'{source}\nlemma a: "{use}" sorry'))

    def test_a_later_declaration_hides_an_earlier_one(self):
        old, new = 'definition step where "step \\<equiv> 1"', 'definition step where "step \\<equiv> 2"'
        text = self.snapshot(old, f'{new}\nlemma a: "step = 2" sorry')
        self.assertIn(new, text)
        self.assertNotIn(old, text)
        # The old meaning is still reachable by its full name, or if the new one is hidden.
        self.assertIn(old, self.snapshot(old, f'{new}\nlemma a: "step = T0.step" sorry'))
        self.assertIn(old, self.snapshot(old, f'{new}\nhide_const (open) step\nlemma a: "step = 1" sorry'))
        self.assertIn(old, self.snapshot(old, f'qualified {new}\nlemma a: "step = 1" sorry'))
        # A declaration after the theorem does not affect it.
        self.assertIn(old, self.snapshot(f'{old}\nlemma a: "step = 1" sorry\n{new}'))

    def test_a_type_synonym_can_extend_the_type_that_it_hides(self):
        text = self.snapshot("datatype lab = Lab", 'type_synonym lab = "lab list"\nlemma a: "(x :: lab) = y" sorry')
        self.assertIn("datatype lab", text)
        self.assertIn("type_synonym lab", text)

    def test_input_that_is_not_understood(self):
        for body, message in (
            ("quotient_type q = nat / \"(=)\"", "does not understand 'quotient_type'"),
            ('  lift_definition f :: nat is "0"', "does not understand 'lift_definition'"),
            ('nominal_datatype t = "x"', "does not understand 'nominal_datatype'"),
            ('definition f ("_") where "f \\<equiv> 1"', "no symbol to search for"),
            ('definition f (infix "≈" 50) where "f \\<equiv> 1"', "not as Unicode"),
            ("definition 1", "cannot tell what this definition declares"),
        ):
            with self.subTest(body):
                self.assertTrue(any(message in e for e in self.load(body).errors), self.load(body).errors)

    def test_confirm_reports_what_isabelle_finds_and_the_snapshot_omits(self):
        theories = self.load(
            'definition used where\n  "used \\<equiv> 1"\n\ndefinition other where "other \\<equiv> 1"\nlemma a: "used = 1" sorry'
        )
        plan = {"theorem": [{"id": "THM-01", "name": "a", "theory": "T0", "status": "proved"}]}
        line = "statement-check: THM-01 T0 {} const T0.x\n"
        self.assertEqual(statements.confirm(plan, theories, line.format(2) + line.format(3)), [])
        problems = statements.confirm(plan, theories, line.format(2) + line.format(5))
        self.assertEqual(problems, ["THM-01: proofs/statements/ leaves out const T0.x (T0.thy:5)"])
        self.assertIn("reported no dependencies", statements.confirm(plan, theories, "Finished\n")[0])


if __name__ == "__main__":
    unittest.main()
