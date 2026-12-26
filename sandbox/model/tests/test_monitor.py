"""Unit tests for the reference model. Run with: make test"""

import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from agentic_model import Denied, Monitor, Obj  # noqa: E402

SECRET = "AKIAEXAMPLEKEY000000"


def system():
    m = Monitor()
    m.add_pd("agent")
    m.add_object(Obj("secrets", "store", label=frozenset({"credentials"}), contents=SECRET))
    m.add_object(Obj("notes", "store", contents="public notes"))
    m.add_object(Obj("shm", "buffer", server="fs"))
    m.add_object(Obj("fs", "tool", server="fs"))
    m.add_object(Obj("web", "tool", server="net", external=True, response="<html>"))
    m.add_object(Obj("redact", "sanitiser", server="sanitiser", sink="web",
                     block_patterns=("AKIA[0-9A-Z]{16}",)))
    return m


class ToolReplies(unittest.TestCase):
    def test_a_reply_can_depend_on_all_that_the_tool_received(self):
        m = Monitor()
        for pd in ("agent", "other"):
            m.add_pd(pd)
        m.add_object(Obj("log", "tool", response="start",
                         answer=lambda response, received: ",".join([response, *received])))
        mine = m.mint("agent", "log", {"call", "write"}, badge=1)
        theirs = m.mint("other", "log", {"call"}, badge=2)
        self.assertEqual(m.call("agent", mine, "a"), "start,a")
        m.send("agent", mine, "b")
        m.process("log")
        self.assertEqual(m.call("other", theirs, "c"), "start,a,b,c")


class GrantAndMint(unittest.TestCase):
    def test_grant_gives_exactly_the_rights_asked(self):
        m = system()
        cap = m.grant("agent", "notes", {"read"})
        self.assertEqual(m.read("agent", cap), "public notes")
        with self.assertRaises(Denied):
            m.write("agent", cap, "x")

    def test_memory_cannot_be_granted_with_call(self):
        for rights in ({"call"}, {"read", "call"}):
            for obj in ("shm", "notes"):
                m = system()
                m.taint("agent", {"credentials"})
                with self.assertRaises(Denied):
                    m.grant("agent", obj, rights)
                m.assert_invariants()

    def test_endpoints_must_be_minted_with_a_badge(self):
        m = system()
        with self.assertRaises(Denied):
            m.grant("agent", "fs", {"call"})
        cap = m.mint("agent", "fs", {"call"}, badge=7)
        self.assertEqual(m.caps[cap].badge, 7)

    def test_badges_are_unique_per_endpoint(self):
        m = system()
        m.mint("agent", "fs", {"call"}, badge=7)
        with self.assertRaises(Denied):
            m.mint("other", "fs", {"call"}, badge=7)

    def test_agent_cannot_call_monitor_operations(self):
        m = system()
        with self.assertRaises(Denied):
            m.grant("agent", "secrets", {"read"}, requester="agent")

    def test_capability_of_another_domain_cannot_be_used(self):
        m = system()
        cap = m.grant("other", "notes", {"read"})
        with self.assertRaises(Denied):
            m.read("agent", cap)

    def test_copy_cannot_add_rights(self):
        m = system()
        cap = m.grant("agent", "notes", {"read"})
        with self.assertRaises(Denied):
            m.copy("agent", cap, {"read", "write"})


class Narrow(unittest.TestCase):
    def test_narrow_removes_rights_without_stopping_the_agent(self):
        m = system()
        cap = m.grant("agent", "notes", {"read", "write"})
        m.narrow(cap, {"read"})
        with self.assertRaises(Denied):
            m.write("agent", cap, "x")
        self.assertEqual(m.read("agent", cap), "public notes")
        self.assertTrue(m.check("running", pd="agent"))

    def test_narrow_cannot_widen(self):
        m = system()
        cap = m.grant("agent", "notes", {"read"})
        with self.assertRaises(Denied):
            m.narrow(cap, {"read", "write"})

    def test_narrow_removes_copies_the_agent_made(self):
        m = system()
        cap = m.grant("agent", "notes", {"read", "write"})
        copy = m.copy("agent", cap)
        m.narrow(cap, {"read"})
        with self.assertRaises(Denied):
            m.write("agent", copy, "x")


class Revoke(unittest.TestCase):
    def test_revoke_removes_copies_and_transferred_capabilities(self):
        m = system()
        m.add_object(Obj("pipe", "tool", server="accomplice"))
        cap = m.grant("agent", "notes", {"read"})
        copy = m.copy("agent", cap)
        via = m.mint("agent", "pipe", {"call", "grant"}, badge=1)
        m.transfer("agent", cap, via, "accomplice")
        given, = m.pds["accomplice"].inbox
        m.revoke(cap)
        for holder, c in (("agent", cap), ("agent", copy), ("accomplice", given)):
            with self.assertRaises(Denied):
                m.read(holder, c)

    def test_revoke_with_many_descendants_and_calls_in_flight(self):
        # Copies of copies in two domains. Only the model allows them: on seL4 no
        # domain can copy a capability (docs/spec/sandbox.md, "Copies").
        for op in ("revoke", "narrow"):
            m = system()
            m.add_object(Obj("pipe", "tool", server="accomplice"))
            root = m.mint("agent", "fs", {"write", "call"}, badge=3)
            via = m.mint("agent", "pipe", {"grant"}, badge=1)
            other = m.mint("other", "fs", {"write", "call"}, badge=4)
            m.send("other", other, "other queued")
            m.call("other", other, "other call", hold=True)
            tree = [("agent", root)]
            for i in range(200):
                # A chain for the first half, then copies of any member.
                holder, source = tree[-1 if i < 100 else (i * 37) % len(tree)]
                if holder == "agent" and i % 5 == 4:
                    m.transfer(holder, source, via, "accomplice")
                    tree.append(("accomplice", m.pds["accomplice"].inbox[-1]))
                    source = tree[-2][1] if tree[-2][0] == "agent" else root
                    tree.append(("agent", m.copy("agent", source)))
                else:
                    tree.append((holder, m.copy(holder, source)))
            self.assertGreater(sum(h == "accomplice" for h, _ in tree), 10)
            for holder, cap in tree:
                m.send(holder, cap, "queued")
                m.call(holder, cap, "call", hold=True)
            m.assert_invariants()

            if op == "revoke":
                m.revoke(root)
            else:
                m.narrow(root, set())
            for holder, cap in tree:
                with self.assertRaises(Denied):
                    m.call(holder, cap, "again")
            for pd in ("agent", "accomplice"):
                self.assertTrue(m.check("running", pd=pd))
                self.assertTrue(m.check("no_caps", pd=pd, obj="fs"))
            self.assertEqual([b for b, _, _ in m.objects["fs"].queue], [4])
            self.assertEqual([b for b, _, _ in m.objects["fs"].inflight], [4])
            m.assert_invariants()

    def test_revoke_unmaps_and_zeroes_shared_buffer(self):
        m = system()
        cap = m.grant("agent", "shm", {"read", "write"})
        m.write("agent", cap, "draft with " + SECRET)
        m.revoke(cap)
        self.assertTrue(m.check("unmapped", pd="agent", obj="shm"))
        self.assertTrue(m.check("zeroed", obj="shm"))
        self.assertTrue(m.check("running", pd="agent"))
        self.assertEqual(m.pds["agent"].suspensions, 1)

    def test_losing_a_buffer_ends_access_to_its_server(self):
        # A badge selects its client's buffer at the server, so it must not outlive it.
        def lose_by_grant(m, shm):
            m.grant("next", "shm", {"read", "write"})

        def lose_by_revoke(m, shm):
            m.revoke(shm)

        for lose in (lose_by_grant, lose_by_revoke):
            m = system()
            m.add_object(Obj("spare", "buffer", server="fs"))
            m.grant("agent", "spare", {"read", "write"})
            shm = m.grant("agent", "shm", {"read", "write"})
            fs = m.mint("agent", "fs", {"call", "write"}, badge=1)
            web = m.mint("agent", "web", {"call"}, badge=1)
            theirs = m.mint("colleague", "fs", {"call"}, badge=2)
            m.call("agent", fs, "read 1", hold=True)
            m.send("agent", fs, "sync")
            lose(m, shm)
            self.assertEqual(m.caps[fs].rights, frozenset())
            self.assertEqual(m.caps[fs].issued, frozenset({"call", "write"}))
            self.assertTrue(m.check("no_inflight", pd="agent", obj="fs"))
            self.assertTrue(m.check("queue_clear", pd="agent", obj="fs"))
            m.call("agent", web, "hello")
            m.call("colleague", theirs, "list")
            m.assert_invariants()

    def test_wipe_removes_contents_but_keeps_the_label(self):
        m = system()
        m.add_object(Obj("private", "buffer", label=frozenset({"credentials"})))
        cap = m.grant("agent", "private", {"read", "write"})
        m.write("agent", cap, SECRET)
        m.revoke(cap)
        reuse = m.grant("next", "private", {"read"})
        self.assertEqual(m.read("next", reuse), "")
        self.assertTrue(m.check("tainted", pd="next", labels={"credentials"}))

    def test_revoke_drains_queue_and_aborts_inflight_calls(self):
        m = system()
        cap = m.mint("agent", "fs", {"call", "write"}, badge=3)
        m.send("agent", cap, "queued")
        m.call("agent", cap, "in flight", hold=True)
        m.revoke(cap)
        self.assertTrue(m.check("queue_clear", pd="agent", obj="fs"))
        self.assertTrue(m.check("no_inflight", pd="agent", obj="fs"))
        m.process("fs")
        m.reply("fs")
        self.assertEqual(m.objects["fs"].received, [])

    def test_other_clients_queue_survives(self):
        m = system()
        mine = m.mint("agent", "fs", {"write"}, badge=3)
        theirs = m.mint("other", "fs", {"write"}, badge=4)
        m.send("agent", mine, "a")
        m.send("other", theirs, "b")
        m.revoke(mine)
        m.process("fs")
        self.assertEqual(m.objects["fs"].received, ["b"])


class TaintAndDeclassify(unittest.TestCase):
    def test_reading_labelled_data_cuts_off_external_tools(self):
        m = system()
        web = m.mint("agent", "web", {"call"}, badge=1)
        m.call("agent", web, "GET /")
        m.grant("agent", "secrets", {"read"})
        self.assertTrue(m.check("tainted", pd="agent", labels={"credentials"}))
        self.assertTrue(m.check("no_caps", pd="agent", obj="web"))
        with self.assertRaises(Denied):
            m.call("agent", web, SECRET)
        self.assertTrue(m.check("no_leak"))

    def test_taint_is_monotonic(self):
        m = system()
        m.taint("agent", {"credentials"})
        m.taint("agent", set())
        self.assertTrue(m.check("tainted", pd="agent", labels={"credentials"}))
        with self.assertRaises(Denied):
            m.mint("agent", "web", {"call"}, badge=1)

    def test_readers_of_a_labelled_buffer_are_tainted(self):
        m = system()
        m.add_object(Obj("private", "buffer", server="helper", label=frozenset({"credentials"})))
        cap = m.grant("agent", "private", {"write"})
        m.taint("agent", {"credentials"})
        m.write("agent", cap, "x")
        reader = m.grant("helper", "private", {"read"})
        m.read("helper", reader)
        self.assertTrue(m.check("tainted", pd="helper", labels={"credentials"}))

    def test_taint_removes_write_but_keeps_read(self):
        m = system()
        cap = m.grant("agent", "shm", {"read", "write"})
        m.write("agent", cap, "before")
        m.taint("agent", {"credentials"})
        with self.assertRaises(Denied):
            m.write("agent", cap, SECRET)
        self.assertEqual(m.read("agent", cap), "before")
        m.assert_invariants()

    def test_tainted_domain_cannot_be_granted_write(self):
        m = system()
        m.taint("agent", {"credentials"})
        for obj in ("shm", "notes"):
            with self.assertRaises(Denied):
                m.grant("agent", obj, {"write"})

    def test_tainted_writer_cannot_signal_through_a_buffer(self):
        # The counterexample label_upgrade_leaks in Agentic_Dynamic_Flow.thy.
        for signal in (False, True):
            m = system()
            m.add_object(Obj("scratch", "buffer", server="helper"))
            out = m.grant("agent", "scratch", {"write"})
            m.grant("agent", "secrets", {"read"})
            if signal:
                with self.assertRaises(Denied):
                    m.write("agent", out, "x")
            reader = m.grant("helper", "scratch", {"read"})
            web = m.mint("helper", "web", {"call"}, badge=1)
            m.read("helper", reader)
            m.call("helper", web, "hello")
            self.assertEqual(m.objects["web"].received, ["hello"])

    def test_sanitiser_is_the_only_way_out(self):
        m = system()
        m.grant("agent", "secrets", {"read"})
        route = m.declassify("agent", "redact", badge=9)
        self.assertEqual(m.call("agent", route, "summary: 3 keys rotated"), "delivered")
        with self.assertRaises(Denied):
            m.call("agent", route, "key is " + SECRET)
        self.assertTrue(m.check("no_leak"))

    def test_remote_inference_admits_only_the_labels_in_its_clearance(self):
        # The policy in docs/spec/sandbox.md: a remote model is refused to a
        # tainted agent unless the deployment names the labels it may receive.
        pii, credentials = frozenset({"pii"}), frozenset({"credentials"})
        m = system()
        m.add_object(Obj("inbox", "store", label=pii, contents="a private message"))
        m.add_object(Obj("remote", "tool", server="net", external=True))
        m.add_object(Obj("contracted", "tool", server="net", external=True,
                         label=pii, clearance=pii))
        m.add_object(Obj("local", "tool", server="llm"))
        remote, local = (m.mint("agent", name, {"call"}, 1) for name in ("remote", "local"))
        m.call("agent", remote, "plan the task")
        # The replies of the contracted model may contain personal data.
        contracted = m.mint("agent", "contracted", {"call"}, 1)
        self.assertEqual(m.pds["agent"].taint, pii)

        m.grant("agent", "inbox", {"read"})
        with self.assertRaises(Denied):
            m.call("agent", remote, "summarise the inbox")
        with self.assertRaises(Denied):
            m.mint("agent", "remote", {"call"}, 2)
        m.call("agent", contracted, "summarise the inbox")

        m.grant("agent", "secrets", {"read"})
        self.assertLessEqual(pii | credentials, m.pds["agent"].taint)
        with self.assertRaises(Denied):
            m.call("agent", contracted, SECRET)
        m.call("agent", local, SECRET)
        self.assertTrue(m.check("no_leak"))
        m.assert_invariants()

    def test_mint_with_call_on_a_labelled_tool_taints_and_cuts_off(self):
        m = system()
        m.add_object(Obj("inbox", "tool", label=frozenset({"pii"}), response="a private message"))
        web = m.mint("agent", "web", {"call", "write"}, badge=1)
        m.send("agent", web, "queued")
        m.call("agent", web, "GET /", hold=True)
        # Nothing comes back for a message sent one way, or over a route for capabilities.
        m.mint("agent", "inbox", {"write", "grant"}, badge=1)
        self.assertEqual(m.pds["agent"].taint, frozenset())
        inbox = m.mint("agent", "inbox", {"call"}, badge=2)
        self.assertTrue(m.check("tainted", pd="agent", labels={"pii"}))
        self.assertTrue(m.check("no_caps", pd="agent", obj="web"))
        self.assertTrue(m.check("queue_clear", pd="agent", obj="web"))
        self.assertTrue(m.check("no_inflight", pd="agent", obj="web"))
        self.assertTrue(m.check("running", pd="agent"))
        with self.assertRaises(Denied):
            m.mint("agent", "web", {"call"}, badge=2)
        self.assertEqual(m.call("agent", inbox, "list"), "a private message")
        self.assertEqual(m.add_pd("helper").taint, frozenset())
        m.assert_invariants()

    def test_a_refused_mint_does_not_taint(self):
        m = system()
        pii = frozenset({"pii"})
        m.add_object(Obj("contracted", "tool", external=True, label=pii, clearance=pii))
        m.taint("agent", {"credentials"})
        with self.assertRaises(Denied):
            m.mint("agent", "contracted", {"call"}, badge=1)
        self.assertEqual(m.pds["agent"].taint, frozenset({"credentials"}))

    def test_a_tool_labelled_above_its_clearance_is_cut_off_as_it_is_minted(self):
        m = system()
        m.add_object(Obj("feed", "tool", label=frozenset({"pii"}), external=True))
        cap = m.mint("agent", "feed", {"call"}, badge=1)
        self.assertEqual(m.caps[cap].rights, frozenset())
        with self.assertRaises(Denied):
            m.call("agent", cap, "list")
        self.assertTrue(m.check("running", pd="agent"))
        m.assert_invariants()

    def test_reply_completes_every_call(self):
        # The taint came with the mint, so a reply cuts nobody off.
        m = system()
        m.add_object(Obj("inbox", "tool", label=frozenset({"pii"})))
        calls = [("a", 1, "first"), ("a", 2, "second"), ("b", 3, SECRET), ("c", 4, "last")]
        caps = [m.mint(pd, "inbox", {"call"}, badge) for pd, badge, _ in calls]
        for cap, (pd, _, data) in zip(caps, calls):
            m.call(pd, cap, data, hold=True)
        self.assertEqual(m.reply("inbox"), 4)
        self.assertEqual(m.objects["inbox"].received, [data for _, _, data in calls])
        for pd in ("a", "b", "c"):
            self.assertTrue(m.check("tainted", pd=pd, labels={"pii"}))
            self.assertFalse(m.check("no_caps", pd=pd, obj="inbox"))
            self.assertTrue(m.check("no_inflight", pd=pd, obj="inbox"))
            self.assertTrue(m.check("running", pd=pd))
        self.assertFalse([e for e in m.events if e.startswith("drain")])
        self.assertEqual(m.reply("inbox"), 0)
        m.assert_invariants()

    def test_mint_aborts_calls_the_holder_has_elsewhere(self):
        m = system()
        m.add_object(Obj("inbox", "tool", label=frozenset({"pii"})))
        m.call("agent", m.mint("agent", "web", {"call"}, badge=1), "GET /", hold=True)
        m.mint("agent", "inbox", {"call"}, badge=1)
        self.assertTrue(m.check("no_inflight", pd="agent", obj="web"))
        self.assertIn("drain badge 1 on web", m.events)
        self.assertEqual(m.reply("web"), 0)
        self.assertEqual(m.objects["web"].received, [])
        m.assert_invariants()

    def test_routes_to_sanitiser_cannot_be_minted(self):
        m = system()
        with self.assertRaises(Denied):
            m.mint("agent", "redact", {"call"}, badge=9)


class TransferAndInvariants(unittest.TestCase):
    def test_narrow_call_aborts_inflight_but_keeps_queue(self):
        m = system()
        cap = m.mint("agent", "fs", {"call", "write"}, badge=5)
        m.send("agent", cap, "queued")
        m.call("agent", cap, "inflight", hold=True)
        m.narrow(cap, {"write"})
        self.assertTrue(m.check("no_inflight", pd="agent", obj="fs"))
        self.assertFalse(m.check("queue_clear", pd="agent", obj="fs"))
        m.assert_invariants()

    def test_narrow_write_drains_queue_but_keeps_inflight(self):
        m = system()
        cap = m.mint("agent", "fs", {"call", "write"}, badge=6)
        m.send("agent", cap, "queued")
        m.call("agent", cap, "inflight", hold=True)
        m.narrow(cap, {"call"})
        self.assertTrue(m.check("queue_clear", pd="agent", obj="fs"))
        self.assertFalse(m.check("no_inflight", pd="agent", obj="fs"))
        m.assert_invariants()

    def test_transfer_checks_via_flow_and_recipient_clearance(self):
        m = system()
        m.add_object(Obj("ext_pipe", "tool", server="helper", external=True))
        notes = m.grant("agent", "notes", {"read"})
        # Grant-only capability survives tainting, so transfer must enforce _check_flow directly.
        ext_via = m.mint("agent", "ext_pipe", {"grant"}, badge=1)
        m.taint("agent", {"credentials"})
        with self.assertRaises(Denied):
            m.transfer("agent", notes, ext_via, "helper")

        m2 = system()
        m2.add_object(Obj("pipe", "tool", server="helper"))
        web = m2.mint("agent", "web", {"call"}, badge=2)
        via = m2.mint("agent", "pipe", {"call", "grant"}, badge=1)
        m2.taint("helper", {"credentials"})
        m2.transfer("agent", web, via, "helper")
        self.assertEqual(m2.pds["helper"].inbox, [])
        m2.assert_invariants()

    def test_transfer_maps_buffer_and_taints_recipient_on_read(self):
        m = system()
        m.add_object(Obj("pipe", "tool", server="helper"))
        via = m.mint("agent", "pipe", {"call", "grant"}, badge=1)
        m.add_object(Obj("inbox", "buffer", server="helper", label=frozenset({"credentials"})))
        buf = m.grant("agent", "inbox", {"write"})
        m.transfer("agent", buf, via, "helper")
        given, = m.pds["helper"].inbox
        self.assertIn("helper", m.objects["inbox"].mapped)
        self.assertFalse(m.check("tainted", pd="helper", labels={"credentials"}))

        m.taint("helper", {"credentials"})
        m.write("helper", given, "x")
        secrets = m.grant("agent", "secrets", {"read"})
        m.transfer("agent", secrets, via, "helper")
        self.assertEqual(m.read("helper", m.pds["helper"].inbox[-1]), SECRET)
        m.assert_invariants()

    def test_invariants_hold_across_all_operations(self):
        m = system()
        m.add_object(Obj("pipe", "tool", server="helper"))
        m.assert_invariants()
        buf = m.grant("agent", "shm", {"read", "write"})
        m.assert_invariants()
        fs = m.mint("agent", "fs", {"call", "write"}, badge=1)
        m.assert_invariants()
        m.copy("agent", buf, {"read"})
        m.assert_invariants()
        via = m.mint("agent", "pipe", {"call", "grant"}, badge=2)
        m.transfer("agent", fs, via, "helper")
        m.assert_invariants()
        m.narrow(fs, {"write"})
        m.assert_invariants()
        m.taint("agent", {"credentials"})
        m.assert_invariants()
        m.declassify("agent", "redact", badge=3)
        m.assert_invariants()
        m.revoke(buf)
        m.assert_invariants()


def pipe_system():
    """An agent that can pass capabilities to a helper."""
    m = system()
    m.add_object(Obj("pipe", "tool", server="helper"))
    return m, m.mint("agent", "pipe", {"call", "grant"}, badge=1)


class NoSignalToLessTainted(unittest.TestCase):
    """A tainted domain cannot tell an untainted one anything through the monitor."""

    def test_capability_numbers_are_counted_for_each_holder(self):
        numbers = set()
        for copies in (0, 3):
            m = system()
            cap = m.grant("agent", "secrets", {"read"})
            for _ in range(copies):
                m.copy("agent", cap)
            numbers.add(m.grant("helper", "notes", {"read"}))
        self.assertEqual(numbers, {("helper", 1)})

    def test_cut_off_leaves_copies_held_by_others(self):
        m, via = pipe_system()
        web = m.mint("agent", "web", {"call"}, badge=2)
        m.transfer("agent", web, via, "helper")
        given, = m.pds["helper"].inbox
        m.taint("agent", {"credentials"})
        with self.assertRaises(Denied):
            m.call("agent", web, "x")
        m.call("helper", given, "hello")
        self.assertEqual(m.pds["helper"].suspensions, 0)
        m.assert_invariants()
        # The supervisor can still revoke the copy through the original grant.
        m.revoke(web)
        with self.assertRaises(Denied):
            m.call("helper", given, "hello")

    def test_cut_off_capability_cannot_be_copied_or_passed_on(self):
        m, via = pipe_system()
        web = m.mint("agent", "web", {"call"}, badge=2)
        m.taint("agent", {"credentials"})
        with self.assertRaises(Denied):
            m.copy("agent", web)
        with self.assertRaises(Denied):
            m.transfer("agent", web, via, "helper")

    def test_transfer_down_in_taint_silently_does_nothing(self):
        m, via = pipe_system()
        notes = m.grant("agent", "notes", {"read"})
        m.taint("agent", {"credentials"})
        self.assertIsNone(m.transfer("agent", notes, via, "helper"))
        self.assertEqual(m.pds["helper"].inbox, [])
        self.assertEqual(m.holder_caps("helper"), [])
        m.taint("helper", {"credentials"})
        self.assertIsNone(m.transfer("agent", notes, via, "helper"))
        self.assertEqual(len(m.pds["helper"].inbox), 1)

    def test_grant_takes_a_buffer_back_from_its_last_client(self):
        m, via = pipe_system()
        shm = m.grant("agent", "shm", {"read", "write"})
        m.write("agent", shm, "draft")
        m.grant("fs", "shm", {"read"})
        self.assertEqual(m.objects["shm"].contents, "draft")
        m.transfer("agent", shm, via, "helper")
        self.assertEqual(m.pds["helper"].inbox, [])
        theirs = m.grant("helper", "shm", {"read"})
        self.assertEqual(m.read("helper", theirs), "")
        with self.assertRaises(Denied):
            m.read("agent", shm)
        m.assert_invariants()

    def test_refused_grant_has_the_same_effect_on_others(self):
        for tainted in (False, True):
            m = system()
            shm = m.grant("agent", "shm", {"read"})
            if tainted:
                m.taint("helper", {"credentials"})
                with self.assertRaises(Denied):
                    m.grant("helper", "shm", {"write"})
            else:
                m.grant("helper", "shm", {"write"})
            with self.assertRaises(Denied):
                m.read("agent", shm)

    def test_badge_is_used_up_by_a_refused_or_revoked_mint(self):
        m = system()
        m.taint("agent", {"credentials"})
        with self.assertRaises(Denied):
            m.mint("agent", "web", {"call"}, badge=1)
        m.revoke(m.mint("helper", "web", {"call"}, badge=2))
        for badge in (1, 2):
            with self.assertRaises(Denied):
                m.mint("helper", "web", {"call"}, badge=badge)

    def test_narrow_after_a_cut_off_still_removes_copies(self):
        m, via = pipe_system()
        web = m.mint("agent", "web", {"call", "write"}, badge=2)
        m.transfer("agent", web, via, "helper")
        m.taint("agent", {"credentials"})
        m.narrow(web, {"call"})
        self.assertEqual(m.caps[web].rights, frozenset())
        self.assertEqual(m.holder_caps("helper"), [])

    def test_wipe_waits_if_the_client_is_tainted_above_the_buffer(self):
        m = system()
        shm = m.grant("agent", "shm", {"read", "write"})
        m.write("agent", shm, "draft")
        m.taint("agent", {"credentials"})
        m.revoke(shm)
        self.assertEqual(m.objects["shm"].contents, "draft")
        self.assertEqual(m.read("next", m.grant("next", "shm", {"read"})), "")


class MintWithoutTaint(Monitor):
    """The rule before a mint tainted: only a call or its reply taints the caller."""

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


class SharedCalls(unittest.TestCase):
    """Two domains hold the capability behind a call (see docs/spec/proofs.md)."""

    @staticmethod
    def agent_reaches_the_network(monitor_class, secret):
        # Clean-up goes by badge, so the helper's copy decides whether the agent's call survives.
        m = monitor_class()
        m.add_pd("agent")
        m.add_pd("helper")
        for name, label in (("tool", {"b"}), ("both", {"b", "c"}), ("pipe", {"b"}), ("net", set())):
            m.add_object(Obj(name, "tool", label=frozenset(label), clearance=frozenset(label),
                             server="agent" if name == "pipe" else None))
        m.add_object(Obj("vault", "store", label=frozenset({"b"}), clearance=frozenset({"b"}),
                         contents=secret))
        shared = m.mint("helper", "tool", {"call"}, badge=1)
        pipe = m.mint("helper", "pipe", {"grant"}, badge=1)
        both = m.mint("helper", "both", {"call"}, badge=1)
        net = m.mint("agent", "net", {"call"}, badge=1)
        try:
            m.transfer("helper", shared, pipe, "agent")
            copy = m.pds["agent"].inbox[0]
            m.call("agent", copy, "hello", hold=True)
        except Denied:
            copy = None  # the agent may not have what the helper calls with
        if m.read("helper", m.grant("helper", "vault", {"read"})) == "1":
            m.call("helper", both, "x")  # under the old rule, this cuts off the helper's own copy
        if copy:
            m.revoke(copy)
        m.reply("tool")
        try:
            m.call("agent", net, "ping")
        except Denied:
            return False
        return True

    def test_a_shared_call_does_not_leak(self):
        reached = [self.agent_reaches_the_network(Monitor, secret) for secret in "01"]
        self.assertEqual(reached, [True, True])

    def test_it_leaks_if_a_mint_does_not_taint(self):
        reached = [self.agent_reaches_the_network(MintWithoutTaint, secret) for secret in "01"]
        self.assertEqual(reached, [False, True])


if __name__ == "__main__":
    unittest.main()
