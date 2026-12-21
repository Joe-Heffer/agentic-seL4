"""Offline unit tests for proofs/crosscheck_scenarios.py."""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
PROOFS_DIR = ROOT / "proofs"
if str(PROOFS_DIR) not in sys.path:
    sys.path.insert(0, str(PROOFS_DIR))

import crosscheck_scenarios as xc  # noqa: E402


class TestCrosscheckScenarios(unittest.TestCase):
    def test_generate_sml_covers_all_scenarios(self) -> None:
        scenarios = xc.run_scenarios.load_all()
        self.assertGreaterEqual(len(scenarios), 19)
        sml = xc.generate_sml(scenarios, exported_ml_path="/out/code/agentic_monitor.ML")
        self.assertIn('use "/out/code/agentic_monitor.ML";', sml)
        for sc in scenarios:
            self.assertIn(f'"{sc["id"]}"', sml)
        self.assertIn("matches_akia", sml)
        self.assertIn("interp vals", sml)
        self.assertIn("OS.Process.exit OS.Process.success;", sml)

    def test_sml_filter_expr_rejects_unknown_pattern(self) -> None:
        with self.assertRaisesRegex(ValueError, "unsupported sanitiser block_pattern"):
            xc.sml_filter_expr(["FOO[0-9]+"])

    def test_sml_filter_expr_supports_akia_and_empty(self) -> None:
        self.assertEqual(xc.sml_filter_expr([]), "(fn _ => true)")
        expr = xc.sml_filter_expr(["AKIA[0-9A-Z]{16}"])
        self.assertIn("not (matches_akia msg)", expr)

    def test_sml_escape_handles_special_chars_and_rejects_non_ascii(self) -> None:
        self.assertEqual(xc.sml_escape('a"b\\c\nd\te'), '"a\\"b\\\\c\\nd\\te"')
        with self.assertRaisesRegex(ValueError, "non-ASCII"):
            xc.sml_escape("caf\u00e9")

    def test_parse_sml_output_ignores_banner_lines(self) -> None:
        raw = "\n".join(
            [
                "Poly/ML 5.9.2 Release",
                json.dumps(
                    {
                        "id": "S-1",
                        "steps": [{"index": 1, "actor": "agent", "op": "read", "got": "denied"}],
                        "leaks": [["tool-b", "s2"], ["tool-a", "s1"]],
                    }
                ),
                "val it = () : unit",
            ]
        )
        parsed = xc.parse_sml_output(raw)
        self.assertEqual(list(parsed.keys()), ["S-1"])
        self.assertEqual(parsed["S-1"]["leaks"], [["tool-a", "s1"], ["tool-b", "s2"]])

    def test_compare_results_matching_and_mismatches(self) -> None:
        base = {
            "S-1": {
                "id": "S-1",
                "steps": [{"index": 1, "actor": "agent", "op": "read", "got": "denied"}],
                "leaks": [],
            },
            "S-2": {
                "id": "S-2",
                "steps": [{"index": 1, "actor": "agent", "op": "send", "got": "allowed"}],
                "leaks": [["mail", "SECRET"]],
            },
        }
        matched, diffs = xc.compare_results(base, base)
        self.assertEqual(matched, 2)
        self.assertEqual(diffs, [])

        bad_step = {
            "S-1": {
                "id": "S-1",
                "steps": [{"index": 1, "actor": "agent", "op": "read", "got": "allowed"}],
                "leaks": [],
            },
            "S-2": base["S-2"],
        }
        matched, diffs = xc.compare_results(base, bad_step)
        self.assertEqual(matched, 1)
        self.assertTrue(any("S-1 step 1" in d for d in diffs))

        bad_leak = {
            "S-1": base["S-1"],
            "S-2": {
                "id": "S-2",
                "steps": base["S-2"]["steps"],
                "leaks": [],
            },
        }
        matched, diffs = xc.compare_results(base, bad_leak)
        self.assertEqual(matched, 1)
        self.assertTrue(any("S-2 leaks" in d for d in diffs))

        missing_extra = {
            "S-1": base["S-1"],
            "S-3": base["S-1"] | {"id": "S-3"},
        }
        matched, diffs = xc.compare_results(base, missing_extra)
        self.assertEqual(matched, 1)
        self.assertTrue(any("S-2: missing" in d for d in diffs))
        self.assertTrue(any("S-3: unexpected extra" in d for d in diffs))

    def test_run_python_reference_matches_all_scenarios(self) -> None:
        scenarios = xc.run_scenarios.load_all()
        ref = xc.run_python_reference(scenarios)
        self.assertEqual(len(ref), len(scenarios))
        matched, diffs = xc.compare_results(ref, ref)
        self.assertEqual(matched, len(scenarios))
        self.assertEqual(diffs, [])


if __name__ == "__main__":
    unittest.main()
