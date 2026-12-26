"""Tests for check_c.py: each rule accepts the real code and finds a planted error."""

from __future__ import annotations

import copy
import re
import shutil
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_c  # noqa: E402

ROOT = check_c.ROOT
CONFIG = tomllib.loads((ROOT / check_c.CONFIG).read_text(encoding="utf-8"))
CORE = "sandbox/monitor/src/core.c"
CORE_H = "sandbox/monitor/include/agentic/core.h"
SERVE = "sandbox/monitor/src/serve.c"
PLATFORM = "sandbox/monitor/src/platform_sel4.c"
FILE_STORE = "sandbox/tools/file-store/tool.c"
CODE_EXEC = "sandbox/tools/code-exec/tool.c"


def function(source: str) -> check_c.Function:
    return check_c.parse("f.c", source).functions[0]


class Parsing(unittest.TestCase):
    def test_functions_and_prototypes(self):
        source = check_c.parse("f.c", """
            static const struct { int a; } table[] = {{1}, {f(2)}};
            bool shared(int a, void (*b)(int, int));
            static inline unsigned long g(void)
            {
                return 0;
            }
            """)
        self.assertEqual([(r, n) for r, n, _ in source.prototypes], [("bool", "shared")])
        (g,) = source.functions
        self.assertEqual((g.name, g.returns, g.static, g.parameters, g.lines),
                         ("g", "unsigned long", True, 0, 4))

    def test_comments_literals_and_directives_are_not_code(self):
        source = check_c.parse("f.c", '/* goto\n */ int f(void) { return s("goto"); } // goto\n'
                               "#define X \\\n goto\nint y;\n")
        self.assertNotIn("goto", [t.text for t in source.tokens])
        self.assertEqual(source.functions[0].line, 2)
        self.assertEqual(source.tokens[-1].line, 5)

    def test_metrics(self):
        f = function("int f(int a, int b) {\n"
                     " for (int i = 0; i < a; i++) { if (a && b) { a++; } else { b++; } }\n"
                     " struct s x = {{1}};\n return a ? 1 : 2;\n}")
        self.assertEqual((f.parameters, f.complexity, f.nesting, f.lines), (2, 5, 2, 5))


class Rules(unittest.TestCase):
    """Plant one error in a copy of the tree, and expect one kind of problem."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        for path in CONFIG["paths"]:
            shutil.copytree(ROOT / path, self.root / path,
                            ignore=shutil.ignore_patterns("__pycache__", "*.py"))
        self.config = copy.deepcopy(CONFIG)

    def plant(self, path: str, old: str, new: str) -> None:
        text = (self.root / path).read_text(encoding="utf-8")
        self.assertIn(old, text)
        (self.root / path).write_text(text.replace(old, new, 1), encoding="utf-8")

    def append(self, path: str, code: str) -> None:
        with (self.root / path).open("a", encoding="utf-8") as f:
            f.write(code)

    def problems(self) -> list[check_c.Problem]:
        return check_c.Checker(self.root, self.config).run()

    def expect(self, rule: str, path: str, message: str) -> None:
        found = self.problems()
        self.assertEqual({(p.rule, p.path) for p in found}, {(rule, path)}, found)
        self.assertTrue(any(message in p.message for p in found), found)

    def test_real_code_passes(self):
        self.assertEqual(self.problems(), [])

    def test_kernel_call_in_the_core(self):
        self.append(CORE, "\nstatic void f(void)\n{\n    seL4_Yield();\n}\n")
        self.expect("kernel-call", CORE, "seL4_Yield")

    def test_new_kernel_call_in_the_platform_layer(self):
        self.append(PLATFORM, "\nstatic void f(void)\n{\n    seL4_DebugHalt();\n}\n")
        self.expect("kernel-call", PLATFORM, "seL4_DebugHalt")

    def test_tool_that_reaches_into_the_monitor(self):
        self.plant(FILE_STORE, "#include <agentic/tool.h>",
                   "#include <agentic/tool.h>\n#include <agentic/core.h>")
        self.expect("layering", FILE_STORE, "monitor-core")

    def test_header_from_outside_the_project(self):
        self.plant(CORE, "#include <agentic/core.h>", "#include <agentic/core.h>\n#include <time.h>")
        self.expect("layering", CORE, "<time.h>")

    def test_cycle_between_components(self):
        self.config["component"]["monitor-interface"]["uses"] = ["monitor-core"]
        found = [p for p in self.problems() if p.rule == "layering"]
        self.assertIn("depend on each other", found[0].message)

    def test_file_without_a_component(self):
        new = "sandbox/monitor/src/new.c"
        (self.root / new).write_text("/* New. */\n", encoding="utf-8")
        self.expect("component", new, "no component")

    def test_permission_that_nothing_needs(self):
        self.config["component"]["tools"]["kernel"] = ["seL4_Send"]
        self.expect("component", check_c.CONFIG, "does not need seL4_Send")

    def test_trusted_code_that_is_not_counted(self):
        del self.config["component"]["monitor-serve"]["tcb"]
        self.expect("tcb", SERVE, "metric P3")

    def test_declaration_without_a_definition(self):
        self.plant(CORE_H, "bool agentic_add_pd(", "bool agentic_gone(void);\nbool agentic_add_pd(")
        self.expect("declaration", CORE_H, "agentic_gone")

    def test_ignored_result(self):
        for call in ("agentic_plat_wipe(0)", "seL4_TCB_Suspend(0)", "local()",
                     "if (g(1)) local()", "for (;;) if (a) { a = 1; } else local()"):
            with self.subTest(call=call):
                original = (self.root / PLATFORM).read_text(encoding="utf-8")
                self.append(PLATFORM, "\nstatic bool local(void)\n{\n    return true;\n}\n"
                            f"\nstatic void f(void)\n{{\n    {call};\n}}\n")
                self.expect("result", PLATFORM, "is ignored")
                (self.root / PLATFORM).write_text(original, encoding="utf-8")

    def test_result_ignored_on_purpose(self):
        self.append(PLATFORM, "\nstatic void f(void)\n{\n    (void)agentic_plat_wipe(0);\n}\n")
        self.assertEqual(self.problems(), [])

    def test_include_guard(self):
        self.plant(CORE_H, "#define AGENTIC_CORE_H", "#define AGENTIC_CORE")
        self.expect("guard", CORE_H, "AGENTIC_CORE_H")

    def test_comments(self):
        for comment in ("/* TODO: later */", "/* FIXME(#1) */", "/* NOLINT */",
                        "/* clang-format off */"):
            with self.subTest(comment=comment):
                original = (self.root / CORE).read_text(encoding="utf-8")
                self.append(CORE, f"\n{comment}\n")
                self.expect("comment", CORE, "")
                (self.root / CORE).write_text(original, encoding="utf-8")

    def test_banned_function_and_pragma(self):
        self.append(FILE_STORE, "\nstatic void f(void)\n{\n    x = malloc(4);\n}\n#pragma once\n")
        found = self.problems()
        self.assertEqual([p.rule for p in found], ["banned", "banned"], found)

    def test_mutual_recursion(self):
        code = ("\nstatic int f(int n);\nstatic int g(int n)\n{\n    return f(n);\n}\n"
                "\nstatic int f(int n)\n{\n    return g(n);\n}\n")
        self.append(CODE_EXEC, code)  # listed as bounded
        self.assertEqual(self.problems(), [])
        self.append(FILE_STORE, code)
        self.expect("recursion", FILE_STORE, "can call itself")

    def test_limits(self):
        for limit in self.config["limits"]:
            with self.subTest(limit=limit):
                config = copy.deepcopy(self.config)
                config["limits"] = {limit: 1}
                found = check_c.Checker(self.root, config).run()
                self.assertEqual({p.rule for p in found}, {"size"})

    def test_verifiable_subset(self):
        for statement in (
                "static int x;", "union u y;", "do { a = 1; } while (a);", "a = b = 1;",
                "a = b++;", "f(a++);", "if ((a = b)) { a = 1; }", "f(&a);", "p = &a;",
                "return &a;", "for (;;) { a = 1; }", "while (true) { a = 1; }", "(*p)(a);",
                "double d;", "for (a = 0; a++ < 3; b = 1) { b = 2; }"):
            with self.subTest(statement=statement):
                original = (self.root / CORE).read_text(encoding="utf-8")
                self.append(CORE, f"\nstatic void h(int a, int b)\n{{\n    {statement}\n}}\n")
                self.expect("verifiable", CORE, "")
                (self.root / CORE).write_text(original, encoding="utf-8")

    def test_verifiable_subset_accepts(self):
        self.append(CORE, "\nstatic void h(int a, int b)\n{\n    for (int i = 0; i < a; i++) {\n"
                    "        b |= a & 1;\n        a = (b & ~3) & a;\n        b--;\n    }\n"
                    "    p = &q->pds[a];\n    if (!f(a) && a == b) {\n        a++;\n    }\n}\n")
        self.assertEqual(self.problems(), [])


class Compiling(unittest.TestCase):
    def setUp(self):
        self.checker = check_c.Checker(ROOT, CONFIG)

    def test_symbols(self):
        check_c.check_symbols(self.checker, CORE, "agentic_grant T 0 1\nagentic_plat_map U \n"
                              "memcpy U \n")
        self.assertEqual(self.checker.problems, [])
        check_c.check_symbols(self.checker, CORE, "count b 0 4\nprintf U \n")
        self.assertEqual([p.message for p in self.checker.problems],
                         ["count keeps state outside its arguments",
                          "refers to printf, which `links` does not list"])

    def test_compiler_warning(self):
        compiler = check_c.find_gcc()
        if compiler is None:
            self.skipTest("no GCC")
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            shutil.copytree(ROOT / "sandbox", root / "sandbox")
            shutil.copytree(ROOT / "evaluation/sel4", root / "evaluation/sel4")
            path = root / FILE_STORE
            path.write_text(path.read_text(encoding="utf-8")
                            + "\nuint8_t extra(uint64_t x);\nuint8_t extra(uint64_t x)\n"
                            "{\n    return x;\n}\n", encoding="utf-8")
            checker = check_c.Checker(root, CONFIG)
            check_c.compile_host_sources(checker, compiler)
        self.assertEqual([(p.rule, p.path) for p in checker.problems], [("compile", FILE_STORE)])

    def test_clang_tidy_covers_the_same_files(self):
        hooks = (ROOT / ".pre-commit-config.yaml").read_text(encoding="utf-8")
        pattern = re.search(r"id: clang-tidy\n(?:.*\n)*?\s+files: (.*)", hooks)[1]
        covered = {p for p in self.checker.sources if re.search(pattern, p)}
        self.assertEqual(covered, {*check_c.host_sources(self.checker),
                                   "sandbox/tests/fake_platform.c",
                                   "sandbox/tests/fuzz_tools.c",
                                   "sandbox/tests/hook_platform.c"})


if __name__ == "__main__":
    unittest.main()
