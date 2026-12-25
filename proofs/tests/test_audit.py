"""Unit tests for the Isabelle/HOL proof auditor. Run with: make test"""

from __future__ import annotations

import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import audit  # noqa: E402


def _make_tree(root: Path, theories: dict[str, str], provenance: dict[str, str] | None = None) -> None:
    thy_dir = root / "proofs" / "theories"
    thy_dir.mkdir(parents=True, exist_ok=True)
    for name, body in theories.items():
        (thy_dir / name).write_text(body, encoding="utf-8")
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
            _make_tree(root, {"T.thy": src_ok})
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
            _make_tree(root, {"T.thy": src}, {"thm-02.toml": valid_prov})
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


if __name__ == "__main__":
    unittest.main()
