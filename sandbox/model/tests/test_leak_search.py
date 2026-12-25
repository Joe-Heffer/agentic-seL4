"""Tests for the search for leaks. Run with: make test"""

import contextlib
import io
import os
import random
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import leak_search  # noqa: E402
from agentic_model import Monitor  # noqa: E402
from agentic_model.monitor import Obj  # noqa: E402
from leak_search import LEVELS, has_shared_call, run_trial, view  # noqa: E402


# Seeds of leaking pairs. A change to the generator or the model can move them: find
# new ones with leak_search.py --shared-calls, or a loop over run_trial for PLANTED.
KNOWN = (57, 1202, 1719)
PLANTED = (1257, 1354, 1967)


class TransferIgnoresTaint(Monitor):
    """Lets a tainted domain pass a capability to a less tainted one."""

    def transfer(self, holder, cap_id, via, to):
        self.add_pd(to)
        sender, taint = self.pds[holder], self.pds[holder].taint
        sender.taint = frozenset()
        try:
            super().transfer(holder, cap_id, via, to)
        finally:
            sender.taint |= taint


class CutOffTakesCopies(Monitor):
    """A cut-off also deletes the copies that other domains hold."""

    def _taint(self, pd, labels):
        before = {c.id: c.rights for c in self.holder_caps(pd)}
        super()._taint(pd, labels)
        for cap_id, rights in before.items():
            if cap_id in self.caps and self.caps[cap_id].rights != rights:
                self._delete([self.caps[c] for c in self._descendants(cap_id)])


def leaks(seeds, **kwargs):
    return [s for s in seeds if run_trial(s, **kwargs).outcome == "leak"]


class LeakSearch(unittest.TestCase):
    def test_the_model_does_not_leak_without_shared_calls(self):
        # A short run, to catch a new leak early. The command searches more.
        self.assertEqual(leaks(range(1000)), [])

    def test_the_known_leak_is_found(self):
        self.assertTrue(leaks(KNOWN, shared_calls=True))

    def test_the_known_leak_is_excluded_by_default(self):
        for seed in KNOWN:
            self.assertEqual(run_trial(seed).outcome, "shared")

    def test_planted_leaks_are_found(self):
        self.assertTrue(leaks(range(200), monitor_class=TransferIgnoresTaint))
        self.assertTrue(leaks(PLANTED, monitor_class=CutOffTakesCopies))

    def test_a_trial_depends_only_on_its_seed(self):
        self.assertEqual(run_trial(7), run_trial(7))

    def test_a_shared_call_needs_another_holder_and_a_call_in_flight(self):
        m = Monitor()
        for p in ("p", "q"):
            m.add_pd(p)
        m.add_object(Obj("tool", "tool"))
        m.add_object(Obj("route", "tool", server="p"))
        shared = m.mint("q", "tool", {"call"}, badge=1)
        m.transfer("q", shared, m.mint("q", "route", {"grant"}, badge=1), "p")
        self.assertFalse(has_shared_call(m))
        m.call("p", m.pds["p"].inbox[0], "x", hold=True)
        self.assertTrue(has_shared_call(m))
        m.revoke(shared)
        self.assertFalse(has_shared_call(m))

    def test_the_observer_sees_only_its_own_level(self):
        first, second = (leak_search.build(random.Random(1), s, LEVELS[1]) for s in ("X", "Y"))
        self.assertEqual(view(first, LEVELS[1]), view(second, LEVELS[1]))
        self.assertNotEqual(view(first, LEVELS[3]), view(second, LEVELS[3]))
        before = view(first, LEVELS[1])["p: mapped"]
        first.monitor.grant("p", "buffer0", ["read"])
        expected = tuple(sorted({*before, "buffer0"}))
        self.assertEqual(view(first, LEVELS[1])["p: mapped"], expected)
        first.monitor.taint("p", LEVELS[3])
        self.assertNotIn("p: mapped", view(first, LEVELS[1]))
        self.assertEqual(view(first, LEVELS[3])["p: mapped"], expected)

    def test_command(self):
        def run(*args):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                status = leak_search.main(list(args))
            return status, out.getvalue()

        status, out = run("--trials", "20", "--jobs", "1")
        self.assertEqual(status, 0)
        self.assertIn("20 pairs of runs: 0 leaked", out)
        seed = str(KNOWN[0])
        for args in (["--replay", seed], ["--first-seed", seed, "--trials", "1", "--jobs", "1"]):
            status, out = run("--shared-calls", *args)
            self.assertEqual(status, 1)
            self.assertIn(f"seed {seed}: leak after", out)
            self.assertIn("run 2:", out)


if __name__ == "__main__":
    unittest.main()
