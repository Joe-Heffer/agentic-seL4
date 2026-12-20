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


class GrantAndMint(unittest.TestCase):
    def test_grant_gives_exactly_the_rights_asked(self):
        m = system()
        cap = m.grant("agent", "notes", {"read"})
        self.assertEqual(m.read("agent", cap), "public notes")
        with self.assertRaises(Denied):
            m.write("agent", cap, "x")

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
        given = m.transfer("agent", cap, via, "accomplice")
        m.revoke(cap)
        for holder, c in (("agent", cap), ("agent", copy), ("accomplice", given)):
            with self.assertRaises(Denied):
                m.read(holder, c)

    def test_revoke_unmaps_and_zeroes_shared_buffer(self):
        m = system()
        cap = m.grant("agent", "shm", {"read", "write"})
        m.write("agent", cap, "draft with " + SECRET)
        m.revoke(cap)
        self.assertTrue(m.check("unmapped", pd="agent", obj="shm"))
        self.assertTrue(m.check("zeroed", obj="shm"))
        self.assertTrue(m.check("running", pd="agent"))
        self.assertEqual(m.pds["agent"].suspensions, 1)

    def test_wiped_buffer_does_not_taint_the_next_client(self):
        m = system()
        cap = m.grant("agent", "shm", {"read", "write"})
        m.taint("agent", {"credentials"})
        m.write("agent", cap, SECRET)
        m.revoke(cap)
        reuse = m.grant("next", "shm", {"read"})
        self.assertEqual(m.read("next", reuse), "")
        self.assertFalse(m.check("tainted", pd="next", labels={"credentials"}))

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

    def test_writes_carry_taint_to_later_readers(self):
        m = system()
        cap = m.grant("agent", "shm", {"read", "write"})
        m.taint("agent", {"credentials"})
        m.write("agent", cap, "x")
        reader = m.grant("helper", "shm", {"read"})
        m.read("helper", reader)
        self.assertTrue(m.check("tainted", pd="helper", labels={"credentials"}))

    def test_sanitiser_is_the_only_way_out(self):
        m = system()
        m.grant("agent", "secrets", {"read"})
        route = m.declassify("agent", "redact", badge=9)
        self.assertEqual(m.call("agent", route, "summary: 3 keys rotated"), "delivered")
        with self.assertRaises(Denied):
            m.call("agent", route, "key is " + SECRET)
        self.assertTrue(m.check("no_leak"))

    def test_routes_to_sanitiser_cannot_be_minted(self):
        m = system()
        with self.assertRaises(Denied):
            m.mint("agent", "redact", {"call"}, badge=9)


if __name__ == "__main__":
    unittest.main()
