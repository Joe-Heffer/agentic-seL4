"""Tests for the checks that scripts/progress.py makes on the register."""

from __future__ import annotations

import sys
import unittest
from datetime import date
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import progress  # noqa: E402


class RedTeamIssues(unittest.TestCase):
    def validate(self, **fields):
        plan = progress.load_plan()
        issue = {"id": "RT-001", "title": "t", "reported": date(2027, 5, 2)} | fields
        progress.validate(plan | {"redteam_issue": [issue]})

    def test_a_finding_needs_a_scenario_that_exists(self):
        self.validate(scenario="EXF-001")
        for fields in ({}, {"scenario": "EXF-999"}):
            with self.assertRaisesRegex(progress.PlanError, "RT-001: no scenario"):
                self.validate(**fields)


if __name__ == "__main__":
    unittest.main()
