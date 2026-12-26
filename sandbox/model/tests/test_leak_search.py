"""Tests for the search for leaks. Run with: make test"""

import contextlib
import io
import os
import random
import sys
import unittest
import unittest.mock

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import leak_search  # noqa: E402
from agentic_model import Monitor  # noqa: E402
from leak_search import LEVELS, run_trial, view  # noqa: E402


# Seeds that leak with a planted error. A change to the generator or the model can move
# them: find new ones with a loop over run_trial.
MINT = (785, 1082, 3038)  # for MintWithoutTaint
COPIES = (161, 606, 1213)  # for CutOffTakesCopies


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


class MintWithoutTaint(Monitor):
    """Taints a caller when it calls, and not when it is given the capability."""

    minting = False

    def mint(self, *args, **kwargs):
        self.minting = True
        try:
            return super().mint(*args, **kwargs)
        finally:
            self.minting = False

    def _taint(self, pd, labels):
        if not self.minting:
            super()._taint(pd, labels)


class CutOffTakesCopies(MintWithoutTaint):
    """A cut-off also deletes the copies that other domains hold.

    This leaks only if a domain can raise its own taint, so it needs the other error."""

    def _taint(self, pd, labels):
        if self.minting:
            return
        before = {c.id: c.rights for c in self.holder_caps(pd)}
        super()._taint(pd, labels)
        for cap_id, rights in before.items():
            if cap_id in self.caps and self.caps[cap_id].rights != rights:
                self._delete([self.caps[c] for c in self._descendants(cap_id)])


def leaks(seeds, **kwargs):
    return [s for s in seeds if run_trial(s, **kwargs).outcome == "leak"]


class LeakSearch(unittest.TestCase):
    def test_the_model_does_not_leak(self):
        # A short run, to catch a new leak early. The command searches more.
        self.assertEqual(leaks(range(1000)), [])

    def test_planted_leaks_are_found(self):
        self.assertTrue(leaks(range(200), monitor_class=TransferIgnoresTaint))
        for seed in MINT:
            self.assertEqual(leaks([seed], monitor_class=MintWithoutTaint), [seed])
        self.assertTrue(leaks(COPIES, monitor_class=CutOffTakesCopies))

    def test_whoever_can_call_a_labelled_tool_has_its_label(self):
        # Including through a copy. The search's domains pass capabilities on.
        def untainted(monitor_class, seeds):
            found = 0
            for seed in seeds:
                rng = random.Random(seed)
                system = leak_search.build(rng, "X", LEVELS[0], monitor_class)
                leak_search.share_a_call(rng, system, LEVELS[0])
                for _ in range(30):
                    event = ("act", rng.choice(leak_search.DOMAINS)) if rng.random() < 0.6 else leak_search.request(rng)
                    leak_search.perform(system, event, seed)
                    m = system.monitor
                    found += any(c.holder in leak_search.DOMAINS and "call" in c.rights
                                 and not m.objects[c.obj].label <= m.pds[c.holder].taint
                                 for c in m.caps.values())
            return found

        self.assertEqual(untainted(Monitor, range(300)), 0)
        self.assertGreater(untainted(MintWithoutTaint, range(20)), 0)

    def test_a_trial_depends_only_on_its_seed(self):
        self.assertEqual(run_trial(7), run_trial(7))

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
        self.assertEqual(run("--replay", "7")[0], 0)

        seed = str(MINT[0])
        for args in (["--replay", seed], ["--first-seed", seed, "--trials", "1", "--jobs", "1"]):
            with unittest.mock.patch.object(leak_search.run_trial, "__kwdefaults__",
                                            {"monitor_class": MintWithoutTaint}):
                status, out = run(*args)
            self.assertEqual(status, 1)
            self.assertIn(f"seed {seed}: leak after", out)
            self.assertIn("run 2:", out)


if __name__ == "__main__":
    unittest.main()
