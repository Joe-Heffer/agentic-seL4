"""Unit tests for the milestones in scripts/progress.py and for scripts/dashboard.py."""

from __future__ import annotations

import copy
import json
import re
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import dashboard  # noqa: E402
import progress  # noqa: E402

PLAN = progress.load_plan()


def milestone(plan: dict, ident: str) -> dict:
    return next(m for m in plan["milestone"] if m["id"] == ident)


class TestMilestones(unittest.TestCase):
    def setUp(self) -> None:
        self.plan = copy.deepcopy(PLAN)

    def assert_error(self, text: str) -> None:
        self.assertIn(text, "\n".join(progress.milestone_errors(self.plan)))

    def test_register_is_valid(self) -> None:
        self.assertEqual(progress.milestone_errors(self.plan), [])

    def test_cycle_is_rejected(self) -> None:
        milestone(self.plan, "M2")["depends"].append("M4")
        self.assert_error("cycle: M2, M3, M4")

    def test_unknown_references_are_rejected(self) -> None:
        m = milestone(self.plan, "M2")
        m["depends"] = ["M99"]
        m["criteria"] = ["S99"]
        m["steps"][0] = {"title": "x", "track": "tool:nope"}
        for text in ("unknown milestone M99", "unknown criterion S99", "unknown entry 'tool:nope'"):
            self.assert_error(text)

    def test_step_needs_exactly_one_source(self) -> None:
        milestone(self.plan, "M4")["steps"][0]["status"] = "done"
        self.assert_error("needs either status or track")

    def test_untracked_theorem_is_rejected(self) -> None:
        milestone(self.plan, "M15")["steps"].pop()
        self.assert_error("theorem:THM-11 is not tracked")

    def test_tracked_step_follows_the_register(self) -> None:
        for t in self.plan["theorem"]:
            t["status"] = "proved" if t["id"] == "THM-01" else "stated"
        steps = milestone({"milestone": progress.resolve_milestones(self.plan)}, "M13")["steps"]
        self.assertEqual([s["status"] for s in steps], ["done"] + ["in-progress"] * 6)

    def test_state_follows_from_steps_and_dependencies(self) -> None:
        def states():
            return {m["id"]: m["state"] for m in progress.resolve_milestones(self.plan)}
        for i in ("M1", "M2"):
            for s in milestone(self.plan, i)["steps"]:
                s["status"] = "planned"
        self.assertEqual((states()["M1"], states()["M2"]), ("open", "waiting"))
        for s in milestone(self.plan, "M1")["steps"]:
            s["status"] = "done"
        self.assertEqual((states()["M1"], states()["M2"]), ("done", "open"))


class TestDashboard(unittest.TestCase):
    def test_layout_has_no_overlaps_and_runs_rightwards(self) -> None:
        ms = progress.resolve_milestones(PLAN)
        places = dashboard.place(ms, [s["id"] for s in PLAN["strand"]])
        self.assertEqual(len(set(places.values())), len(ms))
        for m in ms:
            for d in m["depends"]:
                self.assertLess(places[d][0], places[m["id"]][0])

    def test_strands_do_not_share_rows(self) -> None:
        places = dashboard.place(progress.resolve_milestones(PLAN), [s["id"] for s in PLAN["strand"]])
        rows = {s["id"]: {places[m["id"]][1] for m in PLAN["milestone"] if m["strand"] == s["id"]}
                for s in PLAN["strand"]}
        self.assertFalse(rows["sandbox"] & rows["proofs"])

    def test_data_round_trips_and_cannot_close_the_script(self) -> None:
        pulls = [{"number": 1, "title": "</script><b>", "body": None}]
        data = dashboard.build_data(PLAN, pulls)
        html = dashboard.render(data, dashboard.TEMPLATE.read_text(encoding="utf-8"))
        self.assertNotIn("</script><b>", html)
        embedded = re.search(r"^const D=(.*);$", html, re.M)
        self.assertEqual(json.loads(embedded.group(1)), data)


if __name__ == "__main__":
    unittest.main()
