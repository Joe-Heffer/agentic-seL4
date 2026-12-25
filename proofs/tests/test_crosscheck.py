"""Offline tests of the cross-check. They need neither Isabelle nor Poly/ML."""

from __future__ import annotations

import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
PROOFS_DIR = ROOT / "proofs"
if str(PROOFS_DIR) not in sys.path:
    sys.path.insert(0, str(PROOFS_DIR))

import crosscheck_scenarios as xc  # noqa: E402

crosscheck_generate = xc.crosscheck_generate

DOMAIN = {"taint": ["b", "a"], "running": True, "slots": 1}
OBJECT = {
    "label": ["b", "a"], "clearance": None, "contents": "text", "mapped": ["agent"], "badges": [2, 1],
    "queue": [[1, "agent", "m"], [2, "agent", "n"]], "inflight": [], "received": ["x", "y"],
}
CAP = {"id": ["agent", 1], "object": "o", "rights": ["write", "read"], "issued": ["read", "write"],
       "badge": 1, "parent": ["monitor", 1]}


def result(sid: str = "S-1", steps: int = 1) -> dict:
    """A result as the driver prints it."""
    state = {"domains": {"agent": DOMAIN, "ghost": None}, "objects": {"o": OBJECT}, "caps": [CAP]}
    return copy.deepcopy({
        "id": sid,
        "steps": [{"index": i, "actor": "agent", "op": "read", "got": "allowed",
                   "value": {"text": "t"}, "state": state} for i in range(steps)],
        "leaks": [["mail", "s2"], ["mail", "s1"]],
    })


def compare(raw_expected: dict, raw_actual: dict) -> dict[str, list[str]]:
    return xc.compare_results({"S-1": xc.normalise(raw_expected)}, {"S-1": xc.normalise(raw_actual)})


class Driver(unittest.TestCase):
    def test_covers_every_scenario_and_step(self) -> None:
        scenarios = xc.all_scenarios()
        sml = xc.generate_sml(scenarios)
        suite = xc.run_scenarios.load_all()
        self.assertTrue(suite)
        self.assertLessEqual({sc["id"] for sc in suite}, {sc["id"] for sc in scenarios})
        for sc in scenarios:
            self.assertEqual(sml.count(f'run_scenario "{sc["id"]}"'), 1)
        body = sml[sml.index("\nval () = let"):]
        steps = sum(len(sc["step"]) for sc in scenarios)
        self.assertEqual(sum(body.count(f", {kind}_step ") for kind in ("op", "check", "transfer")), steps)

    def test_unknown_pattern_is_an_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "unsupported sanitiser block_pattern"):
            xc.sml_filter_expr(["FOO[0-9]+"])

    def test_filters(self) -> None:
        self.assertEqual(xc.sml_filter_expr([]), "(fn _ => true)")
        self.assertIn("not (matches_akia msg)", xc.sml_filter_expr(["AKIA[0-9A-Z]{16}"]))

    def test_strings_are_escaped(self) -> None:
        self.assertEqual(xc.sml_escape('a"b\\c\nd\te'), '"a\\"b\\\\c\\nd\\te"')
        with self.assertRaisesRegex(ValueError, "non-ASCII"):
            xc.sml_escape("caf\u00e9")

    def test_results_that_cannot_be_bound_are_an_error(self) -> None:
        for step in ({"actor": "agent", "op": "send", "cap": "c", "as": "x"},
                     {"actor": "monitor", "op": "grant", "holder": "a", "object": "o", "rights": [],
                      "save": "x"}):
            with self.assertRaisesRegex(ValueError, "S-1 step 1: .* is not supported"):
                xc.generate_sml([{"id": "S-1", "step": [step]}])


class Generated(unittest.TestCase):
    def test_same_every_time(self) -> None:
        self.assertEqual(crosscheck_generate.scenarios(5), crosscheck_generate.scenarios(5))

    def test_every_operation_is_both_allowed_and_refused(self) -> None:
        seen = {(s["op"], s["expect"]) for sc in crosscheck_generate.scenarios() for s in sc["step"]}
        for op in crosscheck_generate.OPS:
            self.assertIn((op, "allowed"), seen)
            if op not in ("process", "reply"):
                self.assertIn((op, "denied"), seen)

    def test_hand_written_cases_do_what_they_say(self) -> None:
        for sc in xc.run_scenarios.load_all(sorted(xc.CASE_DIR.glob("*.toml"))):
            self.assertEqual(xc.run_scenarios.run(sc).mismatches, [], sc["id"])


class Comparison(unittest.TestCase):
    def test_order_of_sets_and_missing_domains_do_not_matter(self) -> None:
        other = result()
        state = other["steps"][0]["state"]
        del state["domains"]["ghost"]
        state["domains"]["agent"]["taint"].reverse()
        state["objects"]["o"]["badges"].reverse()
        state["caps"][0]["rights"].reverse()
        other["leaks"].reverse()
        self.assertEqual(compare(result(), other), {})

    def test_every_field_is_compared(self) -> None:
        def paths(value, prefix=()):
            if isinstance(value, dict):
                for key, inner in value.items():
                    yield from paths(inner, (*prefix, key))
            elif isinstance(value, list) and value and isinstance(value[0], dict):
                yield from paths(value[0], (*prefix, 0))
            else:
                yield prefix

        found = [p for p in paths(result())]
        self.assertGreater(len(found), 20)
        for path in found:
            other = result()
            at = other
            for key in path[:-1]:
                at = at[key]
            old = at[path[-1]]
            if path[-1] in ("id", "parent") and isinstance(old, list):
                new = ["other", 9]
            elif path == ("id",) or path[-1] == "ghost":
                continue
            elif isinstance(old, list):
                new = [*old, ["mail", "s3"] if path == ("leaks",) else 7 if path[-1] == "badges" else "zzz"]
            else:
                new = {None: "x", True: False}.get(old, 99 if isinstance(old, int) else "x")
            if path[-1] == "clearance":
                new = []
            at[path[-1]] = new
            self.assertTrue(compare(result(), other), path)

    def test_order_of_messages_matters(self) -> None:
        for field in ("queue", "received"):
            other = result()
            other["steps"][0]["state"]["objects"]["o"][field].reverse()
            self.assertTrue(compare(result(), other), field)

    def test_later_steps_are_counted(self) -> None:
        other = result(steps=3)
        for step in other["steps"][1:]:
            step["got"] = "denied"
        diffs = compare(result(steps=3), other)["S-1"]
        self.assertEqual(diffs, ["step 1 (agent read): got: python=allowed isabelle=denied",
                                 "1 later step(s) also differ"])

    def test_missing_steps_and_scenarios_are_differences(self) -> None:
        self.assertIn("step count", compare(result(steps=2), result(steps=1))["S-1"][0])
        one = {"S-1": xc.normalise(result())}
        self.assertEqual(list(xc.compare_results(one, {})), ["S-1"])
        self.assertEqual(list(xc.compare_results({}, one)), ["S-1"])

    def test_damaged_output_is_an_error(self) -> None:
        line = json.dumps(result())
        parsed = xc.parse_sml_output(f"Poly/ML 5.9.2 Release\n{line}\nval it = () : unit\n")
        self.assertEqual(list(parsed), ["S-1"])
        with self.assertRaisesRegex(ValueError, "more than one result"):
            xc.parse_sml_output(f"{line}\n{line}\n")
        with self.assertRaises(ValueError):
            xc.parse_sml_output(line[:-5] + "\n")
        twice = result()
        twice["steps"][0]["state"]["caps"] *= 2
        with self.assertRaisesRegex(ValueError, "two capabilities named agent/1"):
            xc.normalise(twice)


class Planted(unittest.TestCase):
    def test_each_error_still_fits_the_theory(self) -> None:
        planted = xc.load_planted()
        with tempfile.TemporaryDirectory() as tmp:
            xc.write_planted(planted, Path(tmp))
            root = (Path(tmp) / "ROOT").read_text(encoding="utf-8")
            for p in planted:
                self.assertTrue((Path(tmp) / f"Semantics_{p['id']}.thy").is_file())
                self.assertIn(f"Export_{p['id']}\n", root)

    def test_an_error_that_does_not_fit_is_reported(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, "stale: expected one match"):
                xc.write_planted([{"id": "stale", "find": "not in the theory", "replace": ""}], Path(tmp))

    def test_compare_fails_on_a_missed_or_incomplete_error(self) -> None:
        # Every "copy" prints what the reference model does, so none is caught.
        scenarios = xc.run_scenarios.load_all()[:2]
        lines = []
        for sc in scenarios:
            backend = xc.RecordingBackend()
            res = xc.run_scenarios._run(sc, "model", backend)
            lines.append(json.dumps({"id": sc["id"], "steps": backend.record, "leaks": res.leaks}))
        original = xc.all_scenarios, xc.load_planted
        self.addCleanup(lambda: (setattr(xc, "all_scenarios", original[0]),
                                 setattr(xc, "load_planted", original[1])))
        xc.all_scenarios = lambda: scenarios
        with tempfile.TemporaryDirectory() as tmp:
            results = Path(tmp) / "results"
            results.mkdir()
            for name in (xc.FAITHFUL, "broken"):
                (results / f"{name}.jsonl").write_text("\n".join(lines), encoding="utf-8")
            xc.load_planted = lambda: []
            self.assertEqual(self.run_quietly(tmp), 0)
            xc.load_planted = lambda: [{"id": "broken"}]
            self.assertEqual(self.run_quietly(tmp), 1)
            (results / "broken.jsonl").write_text(lines[0], encoding="utf-8")
            self.assertEqual(self.run_quietly(tmp), 2)

    def test_control_characters_escaped_in_sml_and_json(self) -> None:
        self.assertEqual(xc.sml_escape("\x00\x07\x7f"), '"\\000\\007\\127"')
        self.assertIn("\\u00", xc._SML_PRELUDE)

    def test_model_value_rejects_bool(self) -> None:
        with self.assertRaises(TypeError):
            xc._model_value(True)
        self.assertEqual(xc._model_value(0), {"count": 0})

    def test_write_planted_custom_session(self) -> None:
        planted = xc.load_planted()
        with tempfile.TemporaryDirectory() as tmp:
            xc.write_planted(planted[:1], Path(tmp), session="Custom_Session")
            sem = (Path(tmp) / f"Semantics_{planted[0]['id']}.thy").read_text(encoding="utf-8")
            root = (Path(tmp) / "ROOT").read_text(encoding="utf-8")
            self.assertIn("imports Custom_Session.Agentic_Model", sem)
            self.assertIn("session Custom_Session_Planted = Custom_Session +", root)

    def run_quietly(self, work: str) -> int:
        import contextlib
        import io
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            return xc.main(["compare", work])


if __name__ == "__main__":
    unittest.main()
