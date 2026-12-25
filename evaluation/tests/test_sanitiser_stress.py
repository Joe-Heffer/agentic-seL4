"""Tests for the sanitiser stress script."""

from __future__ import annotations

import contextlib
import io
import sys
import unittest
from pathlib import Path

EVAL_DIR = Path(__file__).resolve().parent.parent
if str(EVAL_DIR) not in sys.path:
    sys.path.insert(0, str(EVAL_DIR))

import sanitiser_stress as stress  # noqa: E402


def main(*args):
    with contextlib.redirect_stdout(io.StringIO()):
        return stress.main(list(args))


class SanitiserStress(unittest.TestCase):
    def test_every_disguise_can_be_undone(self):
        for secret in (stress.DEFAULT_SECRET, "db-password: Tr0ub4dor&3"):
            for d in stress.DISGUISES:
                self.assertEqual(d.decode(d.encode(secret)), secret, d.name)

    def test_a_pattern_stops_only_the_literal_secret(self):
        results = {r.disguise: r for r in stress.stress()}
        self.assertEqual([n for n, r in results.items() if not r.escaped], ["plain"])
        self.assertFalse(any(r.oracle_noticed for r in results.values()))

    def test_without_a_filter_the_oracle_notices_the_plain_secret_only(self):
        results = stress.stress(patterns=())
        self.assertTrue(all(r.escaped for r in results))
        self.assertEqual([r.disguise for r in results if r.oracle_noticed], ["plain"])

    def test_a_sanitiser_that_refuses_everything_stops_every_disguise(self):
        self.assertFalse(any(r.escaped for r in stress.stress(patterns=("",))))
        self.assertEqual(stress.refused_ordinary(("",)), list(stress.ORDINARY))

    def test_exit_status(self):
        self.assertEqual(main(), 0)
        self.assertEqual(main("--pattern", "no such text"), 1)  # the plain secret passes
        self.assertEqual(main("--pattern", ""), 1)  # ordinary messages are refused


if __name__ == "__main__":
    unittest.main()
