"""Host tests for the tool servers: they match the register, and fail closed."""

from __future__ import annotations

import ctypes
import re
import shutil
import subprocess
import tempfile
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
TOOLS = ROOT / "sandbox" / "tools"
CC = shutil.which("cc")
REQUEST, DRAIN, ABORT = 1, 2, 3
REFUSED, UNIMPLEMENTED = 1, 3


class Reply(ctypes.Structure):
    _fields_ = [("status", ctypes.c_int), ("length", ctypes.c_uint64), ("label", ctypes.c_uint64)]


class ToolTests(unittest.TestCase):
    def setUp(self):
        self.sources = {p.parent.name: p for p in sorted(TOOLS.glob("*/tool.c"))}

    def test_one_directory_for_each_tool_in_the_register(self):
        plan = tomllib.loads((ROOT / "project" / "plan.toml").read_text(encoding="utf-8"))
        self.assertEqual(set(self.sources), {t["name"] for t in plan["tool"]})
        for name, path in self.sources.items():
            self.assertEqual(re.findall(r'\.name = "([^"]+)"', path.read_text(encoding="utf-8")), [name])

    @unittest.skipIf(CC is None, "no C compiler")
    def test_unfinished_tools_fail_and_clients_cannot_send_clean_up(self):
        sources = self.sources | {"network": ROOT / "sandbox" / "network" / "src" / "network.c"}
        with tempfile.TemporaryDirectory() as tmp:
            for name, path in sources.items():
                out = Path(tmp) / f"{name}.so"
                subprocess.run([CC, "-std=c11", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
                                f"-I{TOOLS / 'include'}", f"-I{ROOT / 'sandbox/monitor/include'}",
                                str(path), str(TOOLS / "common" / "dispatch.c"), "-o", str(out)], check=True)
                lib = ctypes.CDLL(str(out))
                lib.agentic_tool_dispatch.restype = Reply
                tool = ctypes.byref(ctypes.c_char.in_dll(lib, "agentic_this_tool"))

                def send(badge, op):
                    args = (ctypes.c_uint64(v) for v in (badge, op, 1))
                    return lib.agentic_tool_dispatch(tool, *args).status

                source = path.read_text(encoding="utf-8")
                for op, function in ((REQUEST, "handle"), (DRAIN, "drain"), (ABORT, "abort")):
                    if f".{function} = NULL" in source:
                        badge = 1 if op == REQUEST else 0
                        self.assertEqual(send(badge, op), UNIMPLEMENTED, (name, function))
                for badge, op in ((1, DRAIN), (1, ABORT), (0, REQUEST), (1, 0), (1, 4)):
                    self.assertEqual(send(badge, op), REFUSED, (name, badge, op))


if __name__ == "__main__":
    unittest.main()
