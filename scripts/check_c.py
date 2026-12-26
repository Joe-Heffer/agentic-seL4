#!/usr/bin/env python3
"""Check the architecture and quality rules for the seL4 C code.

Usage: scripts/check_c.py [--compile | --metrics]

The rules are in sandbox/architecture.toml, and sandbox/README.md explains them.
This reads the sources as tokens, so it needs no seL4 headers and covers code
that only builds in the seL4 container. Preprocessor macros are not expanded.

With --compile it also compiles the components that make no kernel calls, with
the warnings in sandbox/warnings.txt and GCC's static analyser, and checks what
the object files refer to and whether they keep state.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass, field
from fnmatch import fnmatchcase
from pathlib import Path

import progress

ROOT = Path(__file__).resolve().parent.parent
CONFIG = "sandbox/architecture.toml"
WARNINGS = "sandbox/warnings.txt"
# GCC can call these to copy or clear a structure, whatever the source says.
COMPILER_SYMBOLS = {"memcpy", "memmove", "memset", "memcmp"}

COMMENT_OR_LITERAL = re.compile(
    r"""/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'""", re.S)
DIRECTIVE = re.compile(r"^[ \t]*#(?:[^\n]*\\\n)*[^\n]*", re.M)
INCLUDE = re.compile(r'^[ \t]*#[ \t]*include[ \t]*([<"])([^>"\n]+)[>"]', re.M)
TOKEN = re.compile(r"[A-Za-z_]\w*|\.?\d[\w.]*|\"\"|<<=|>>=|\.\.\.|->|\+\+|--|&&|\|\||"
                   r"[-+*/%&|^=!<>]=|<<|>>|\S")
IDENTIFIER = re.compile(r"[A-Za-z_]\w*\Z")

ASSIGNMENTS = {"=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="}
BRANCHES = {"if", "for", "while", "case", "&&", "||", "?"}
BLOCKS = {"if", "for", "while", "do", "switch"}
KEYWORDS = BLOCKS | {"else", "return", "sizeof", "case", "default", "break", "continue", "goto"}
# Kernel calls that report an error, as opposed to seL4_Send, seL4_SetMR and so on.
FALLIBLE = re.compile(r"seL4_(CNode|TCB|Untyped|IRQ\w*|X86|ARM|RISCV)_\w+\Z")


@dataclass(frozen=True)
class Token:
    text: str
    line: int


@dataclass
class Function:
    name: str
    line: int
    static: bool
    returns: str
    parameters: int
    body: list[Token]  # without the outer braces
    end: int

    @property
    def lines(self) -> int:
        return self.end - self.line + 1

    @property
    def complexity(self) -> int:
        return 1 + sum(t.text in BRANCHES for t in self.body)

    @property
    def nesting(self) -> int:
        """The deepest nesting of blocks that belong to a control statement."""
        deepest, stack, start = 0, [], 0
        for i, token in enumerate(self.body):
            if token.text == "{":
                words = {t.text for t in self.body[start:i]}
                stack.append(bool(words & (BLOCKS | {"else"})))
                deepest = max(deepest, sum(stack))
                start = i + 1
            elif token.text == "}":
                stack.pop()
                start = i + 1
            elif token.text == ";" and _paren_depth(self.body[start:i]) == 0:
                start = i + 1
        return deepest

    def calls(self) -> Iterator[Token]:
        for token, after in zip(self.body, self.body[1:]):
            if after.text == "(" and IDENTIFIER.match(token.text) and token.text not in KEYWORDS:
                yield token

    def statements(self) -> Iterator[list[Token]]:
        """Split at `;` and braces. A `for` header stays in one piece."""
        start, depth = 0, 0
        for i, token in enumerate(self.body):
            depth += (token.text == "(") - (token.text == ")")
            if depth == 0 and token.text in (";", "{", "}"):
                if i > start:
                    yield self.body[start:i]
                start = i + 1


@dataclass
class Source:
    path: str
    text: str
    includes: list[tuple[str, str, int]] = field(default_factory=list)  # quote, name, line
    comments: list[Token] = field(default_factory=list)
    tokens: list[Token] = field(default_factory=list)
    functions: list[Function] = field(default_factory=list)
    prototypes: list[tuple[str, str, int]] = field(default_factory=list)  # return type, name, line


@dataclass(frozen=True)
class Problem:
    path: str
    line: int
    rule: str
    message: str

    def __str__(self) -> str:
        return f"{self.path}:{self.line}: [{self.rule}] {self.message}"


def _paren_depth(tokens: list[Token]) -> int:
    return sum((t.text == "(") - (t.text == ")") for t in tokens)


def _blank(match: re.Match[str]) -> str:
    """Remove a comment, literal or directive and keep the line numbers."""
    return "\n" * match.group().count("\n")


def parse(path: str, text: str) -> Source:
    source = Source(path, text)

    def line_at(offset: int) -> int:
        return text.count("\n", 0, offset) + 1

    def without_comment(match: re.Match[str]) -> str:
        if match.group().startswith("/"):
            source.comments.append(Token(match.group(), line_at(match.start())))
            return " " + _blank(match)
        return '""' if match.group().startswith('"') else "0"

    source.includes = [(m[1], m[2], line_at(m.start())) for m in INCLUDE.finditer(text)]
    code = DIRECTIVE.sub(_blank, COMMENT_OR_LITERAL.sub(without_comment, text))
    for number, content in enumerate(code.split("\n"), 1):
        source.tokens += [Token(t, number) for t in TOKEN.findall(content)]
    _find_functions(source)
    return source


def _matching(tokens: list[Token], start: int) -> int:
    """The index of the bracket that closes the one at `start`."""
    opening = tokens[start].text
    closing = {"(": ")", "{": "}"}[opening]
    depth = 0
    for i in range(start, len(tokens)):
        depth += (tokens[i].text == opening) - (tokens[i].text == closing)
        if depth == 0:
            return i
    raise ValueError(f"line {tokens[start].line}: unmatched {opening}")


def _without_control(statement: list[Token]) -> list[Token]:
    """What an `if`, `else` or loop without braces runs."""
    while statement and statement[0].text in ("if", "while", "for", "else"):
        has_condition = statement[0].text != "else"
        statement = statement[_matching(statement, 1) + 1 if has_condition else 1:]
    return statement


def _parameters(tokens: list[Token]) -> int:
    if [t.text for t in tokens] in ([], ["void"]):
        return 0
    commas, depth = 0, 0
    for token in tokens:
        depth += (token.text == "(") - (token.text == ")")
        commas += token.text == "," and depth == 0
    return commas + 1


def _find_functions(source: Source) -> None:
    tokens, start, i = source.tokens, 0, 0
    while i < len(tokens):
        text = tokens[i].text
        head = tokens[start:i]
        if text == "(" and head and IDENTIFIER.match(head[-1].text) \
                and not any(t.text in ASSIGNMENTS for t in head):
            close = _matching(tokens, i)
            words = [t.text for t in head[:-1]]
            returns = " ".join(w for w in words if w not in ("static", "extern", "inline"))
            after = tokens[close + 1].text if close + 1 < len(tokens) else ""
            if after == "{":
                end = _matching(tokens, close + 1)
                source.functions.append(Function(
                    head[-1].text, head[0].line, "static" in words, returns,
                    _parameters(tokens[i + 1:close]), tokens[close + 2:end], tokens[end].line))
                start = i = end + 1
                continue
            if after == ";" and words and "typedef" not in words:
                source.prototypes.append((returns, head[-1].text, head[-1].line))
            i = close
        elif text == "{":
            i = _matching(tokens, i)
        elif text == ";":
            start = i + 1
        i += 1


# ----------------------------------------------------------------------------
# Rules about the whole tree
# ----------------------------------------------------------------------------

class Checker:
    def __init__(self, root: Path, config: dict) -> None:
        self.root = root
        self.config = config
        self.components: dict[str, dict] = config["component"]
        self.problems: list[Problem] = []
        self.sources = {
            path: parse(path, (root / path).read_text(encoding="utf-8"))
            for path in self._files()}
        self.owner = {path: self._owner(path) for path in self.sources}
        self.used: set[tuple[str, str, str]] = set()  # component, list, entry that was needed

    def report(self, path: str, line: int, rule: str, message: str) -> None:
        self.problems.append(Problem(path, line, rule, message))

    def _files(self) -> list[str]:
        return sorted(
            str(path.relative_to(self.root))
            for directory in self.config["paths"]
            for path in (self.root / directory).rglob("*")
            if path.suffix in (".c", ".h") and path.is_file())

    def _owner(self, path: str) -> str | None:
        owners = [name for name, component in self.components.items()
                  if any(fnmatchcase(path, pattern) for pattern in component["files"])]
        if len(owners) != 1:
            found = "no component" if not owners else "components " + ", ".join(owners)
            self.report(path, 1, "component", f"belongs to {found}, but needs exactly one")
            return None
        return owners[0]

    def _allows(self, owner: str, key: str, name: str) -> bool:
        """Is this name in one of the component's lists? Also notes which entry it needs."""
        for pattern in self.components[owner].get(key, []):
            if fnmatchcase(name, pattern):
                self.used.add((owner, key, pattern))
                return True
        return False

    def run(self) -> list[Problem]:
        self.check_components()
        self.check_declarations()
        self.check_results_used()
        for path, source in self.sources.items():
            owner = self.owner[path]
            if owner is None:
                continue
            component = self.components[owner]
            self.check_includes(source, owner)
            self.check_kernel_calls(source, owner)
            self.check_guard(source)
            self.check_comments(source)
            self.check_banned(source)
            self.check_recursion(source, component)
            self.check_limits(source, component)
            if component.get("verifiable", False):
                self.check_verifiable(source)
        self.check_no_spare_permissions()
        return self.sorted_problems()

    def sorted_problems(self) -> list[Problem]:
        return sorted(self.problems, key=lambda p: (p.path, p.line, p.rule, p.message))

    def check_components(self) -> None:
        for name, component in self.components.items():
            for used in component.get("uses", []):
                if used not in self.components:
                    self.report(CONFIG, 1, "component", f"{name} uses unknown component {used}")
            for pattern in component["files"]:
                if not any(fnmatchcase(path, pattern) for path in self.sources):
                    self.report(CONFIG, 1, "component", f"{name}: no file matches {pattern}")
        done: set[str] = set()

        def visit(name: str, route: tuple[str, ...]) -> None:
            if name in route:
                cycle = " -> ".join((*route[route.index(name):], name))
                self.report(CONFIG, 1, "layering", f"components depend on each other: {cycle}")
            elif name not in done:
                for used in self.components.get(name, {}).get("uses", []):
                    visit(used, (*route, name))
                done.add(name)

        for name in self.components:
            visit(name, ())
        for path, owner in self.owner.items():
            if owner is None:
                continue
            counted = any(path.startswith(f"{directory}/") for directory in progress.TCB_PATHS)
            if counted != self.components[owner].get("tcb", False):
                self.report(path, 1, "tcb", f"component {owner} and TCB_PATHS in "
                            "scripts/progress.py disagree on whether this counts in metric P3")

    def check_declarations(self) -> None:
        """What a header declares, the component behind it or its test double defines."""
        defined = Counter(f.name for path, s in self.sources.items() if not self._is_test(path)
                          for f in s.functions if not f.static)
        for path, source in self.sources.items():
            for _, name, line in source.prototypes:
                if path.endswith(".h") and defined[name] != 1:
                    self.report(path, line, "declaration",
                                f"{name} is declared here and defined {defined[name]} times")

    def _is_test(self, path: str) -> bool:
        owner = self.owner[path]
        return owner is not None and self.components[owner].get("test", False)

    def check_results_used(self) -> None:
        """A call that can fail is not a statement of its own."""
        shared = {name for s in self.sources.values()
                  for returns, name, _ in s.prototypes if returns == "bool"}
        for path, source in self.sources.items():
            local = {f.name for f in source.functions if f.returns == "bool"}
            for function in source.functions:
                for statement in map(_without_control, function.statements()):
                    name = statement[0].text if statement else ""
                    if len(statement) > 1 and statement[1].text == "(" \
                            and (name in shared or name in local or FALLIBLE.match(name)):
                        self.report(path, statement[0].line, "result",
                                    f"the result of {name} is ignored; check it, or cast it to "
                                    "void and say why that is safe")

    def check_no_spare_permissions(self) -> None:
        for name, component in self.components.items():
            for key in ("uses", "system", "kernel"):
                for entry in component.get(key, []):
                    if (name, key, entry) not in self.used:
                        self.report(CONFIG, 1, "component",
                                    f"{name} does not need {entry} in `{key}`")

    # ------------------------------------------------------------------------
    # Rules about one file
    # ------------------------------------------------------------------------

    def check_includes(self, source: Source, owner: str) -> None:
        for quote, name, line in source.includes:
            if quote == '"':
                target = str(Path(source.path).parent / name)
            else:
                matches = [p for p in self.sources if p.endswith(f"/include/{name}")]
                target = matches[0] if matches else ""
            if target in self.sources:
                other = self.owner[target]
                if other not in (None, owner) and not self._allows(owner, "uses", other):
                    self.report(source.path, line, "layering",
                                f"{owner} may not use {other} (<{name}>)")
            elif not self._allows(owner, "system", name):
                self.report(source.path, line, "layering", f"{owner} may not include <{name}>")

    def check_kernel_calls(self, source: Source, owner: str) -> None:
        for token, after in zip(source.tokens, source.tokens[1:]):
            if token.text.startswith("seL4_") and after.text == "(" \
                    and not self._allows(owner, "kernel", token.text):
                self.report(source.path, token.line, "kernel-call",
                            f"{token.text} is not among the kernel calls of this component")

    def check_guard(self, source: Source) -> None:
        if not source.path.endswith(".h"):
            return
        path = Path(source.path)
        prefix = "AGENTIC_" if path.parent.name == "agentic" else ""
        guard = f"{prefix}{path.stem.upper()}_H"
        if f"#ifndef {guard}\n#define {guard}\n" not in source.text \
                or not source.text.endswith(f"\n#endif /* {guard} */\n"):
            self.report(source.path, 1, "guard", f"the include guard should be {guard}")

    def check_comments(self, source: Source) -> None:
        if not source.text.startswith("/*"):
            self.report(source.path, 1, "comment", "start with a comment that says what this is")
        for comment in source.comments:
            for match in re.finditer(r"\b(TODO|FIXME|XXX|HACK)\b(\(#\d+\))?", comment.text):
                if match[1] != "TODO" or match[2] is None:
                    self.report(source.path, comment.line, "comment",
                                "name the issue, as in TODO(#68)")
            if re.search(r"NOLINT|clang-format off|cppcheck-suppress", comment.text):
                self.report(source.path, comment.line, "comment", "do not silence a check here")

    def check_banned(self, source: Source) -> None:
        banned: dict[str, str] = self.config["banned"]
        for token in source.tokens:
            if token.text in banned:
                self.report(source.path, token.line, "banned",
                            f"{token.text}: {banned[token.text]}")
        for match in re.finditer(r"^[ \t]*#[ \t]*pragma\b", source.text, re.M):
            self.report(source.path, source.text.count("\n", 0, match.start()) + 1, "banned",
                        "#pragma: change the build flags for every file instead")

    def check_recursion(self, source: Source, component: dict) -> None:
        calls = {f.name: {t.text for t in f.calls()} for f in source.functions}
        bounded = component.get("recursive", {})
        for function in source.functions:
            reached: set[str] = set()
            queue = [function.name]
            while queue:
                new = (calls[queue.pop()] & calls.keys()) - reached
                reached |= new
                queue += new
            if function.name in reached and source.path not in bounded:
                self.report(source.path, function.line, "recursion",
                            f"{function.name} can call itself, so its stack has no fixed limit")

    def check_limits(self, source: Source, component: dict) -> None:
        limits = self.config["limits"] | component.get("limits", {})
        for function in source.functions:
            for name, limit in limits.items():
                value = getattr(function, name)
                if value > limit:
                    self.report(source.path, function.line, "size",
                                f"{function.name}: {name} is {value}, over the limit of {limit}")

    def check_verifiable(self, source: Source) -> None:
        """Keep to the C that the l4v parser accepts (core.h), with loops that end."""
        for token in source.tokens:
            if token.text in ("union", "float", "double", "do", "..."):
                self.report(source.path, token.line, "verifiable", f"{token.text} is not allowed")
        for function in source.functions:
            for statement in function.statements():
                self._check_statement(source, statement)
            for token, after in zip(function.body, function.body[1:]):
                if token.text == ")" and after.text == "(":
                    self.report(source.path, token.line, "verifiable",
                                "a call through a pointer is not allowed")

    def _check_statement(self, source: Source, statement: list[Token]) -> None:
        texts = [t.text for t in statement]
        line = statement[0].line
        if texts[0] == "static":
            self.report(source.path, line, "verifiable", "a static local variable is not allowed")
        if texts[:4] == ["for", "(", ";", ";"] or texts[:4] in (
                ["while", "(", "1", ")"], ["while", "(", "true", ")"]):
            self.report(source.path, line, "verifiable", "a loop needs a condition that ends it")
        clauses = [texts]
        if texts[0] == "for":
            first, second = (i for i, t in enumerate(texts) if t == ";")
            close = _matching(statement, 1)
            clauses = [texts[2:first], texts[first + 1:second], texts[second + 1:close],
                       texts[close + 1:]]
        for clause in clauses:
            self._check_side_effects(source, line, clause)
        for i, text in enumerate(texts[:-1]):
            unary = i == 0 or not (IDENTIFIER.match(texts[i - 1]) and texts[i - 1] != "return"
                                   or texts[i - 1] in (")", "]") or texts[i - 1][0].isdigit())
            following = texts[i + 2] if i + 2 < len(texts) else ""
            if text == "&" and unary and following != "->":
                self.report(source.path, statement[i].line, "verifiable",
                            "the address of a variable is not allowed")

    def _check_side_effects(self, source: Source, line: int, clause: list[str]) -> None:
        effects = [i for i, t in enumerate(clause) if t in ASSIGNMENTS or t in ("++", "--")]
        depth = 0
        for i, text in enumerate(clause):
            depth += (text == "(") - (text == ")")
            if i in effects and (depth > 0 or len(effects) > 1
                                 or text in ("++", "--") and i != len(clause) - 1):
                self.report(source.path, line, "verifiable",
                            "a side effect inside an expression is not allowed")
                return


# ----------------------------------------------------------------------------
# Rules that need a compiler
# ----------------------------------------------------------------------------

def host_sources(checker: Checker) -> list[str]:
    """The source files that build without seL4, apart from test code."""
    return [path for path, owner in checker.owner.items()
            if path.endswith(".c") and owner is not None
            and not checker.components[owner].get("kernel")
            and not checker.components[owner].get("test", False)]


def find_gcc() -> str | None:
    compiler = os.environ.get("CC", "gcc")
    try:
        version = subprocess.run([compiler, "--version"], check=False, capture_output=True,
                                 text=True)
    except OSError:
        return None
    # On macOS `gcc` is Clang, which does not know all the warnings.
    return compiler if "Free Software Foundation" in version.stdout else None


def compile_host_sources(checker: Checker, compiler: str) -> None:
    root = checker.root
    flags = [line for line in (root / WARNINGS).read_text(encoding="utf-8").splitlines()
             if line.startswith("-")]
    includes = [f"-I{path}" for path in sorted(root.glob("sandbox/*/include"))]
    with tempfile.TemporaryDirectory() as directory:
        output = Path(directory) / "out.o"
        for path in host_sources(checker):
            result = subprocess.run(
                [compiler, "-std=c11", "-O2", "-fno-stack-protector", "-fanalyzer", *flags,
                 *includes, "-c", path, "-o", str(output)],
                cwd=root, check=False, capture_output=True, text=True)
            if result.returncode != 0:
                first = next((line for line in result.stderr.splitlines() if "error:" in line),
                             result.stderr.strip())
                checker.report(path, 1, "compile", first)
                continue
            symbols = subprocess.run(["nm", "-P", str(output)], check=True,
                                     capture_output=True, text=True).stdout
            check_symbols(checker, path, symbols)


def check_symbols(checker: Checker, path: str, symbols: str) -> None:
    """Judge the output of `nm -P`: a name and a type on each line."""
    component = checker.components[checker.owner[path] or ""]
    for line in symbols.splitlines():
        name, kind = line.split()[:2]
        if kind == "U" and name not in COMPILER_SYMBOLS \
                and not any(fnmatchcase(name, p) for p in component.get("links", [])):
            checker.report(path, 1, "symbols", f"refers to {name}, which `links` does not list")
        if kind in "bBdDC" and component.get("stateless", False):
            checker.report(path, 1, "symbols", f"{name} keeps state outside its arguments")


def print_metrics(checker: Checker) -> None:
    rows = [(f.lines, f.complexity, f.nesting, f.parameters, f"{path}:{f.line} {f.name}")
            for path, source in checker.sources.items() for f in source.functions]
    print("lines complexity nesting parameters")
    for *numbers, name in sorted(rows, reverse=True):
        print("{:5} {:10} {:7} {:10}  {}".format(*numbers, name))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--root", type=Path, default=ROOT)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compile", action="store_true",
                      help="also run the checks that need GCC")
    mode.add_argument("--metrics", action="store_true",
                      help="print the size of every function, largest first")
    args = parser.parse_args(argv)
    config = tomllib.loads((args.root / CONFIG).read_text(encoding="utf-8"))
    checker = Checker(args.root, config)
    if args.metrics:
        print_metrics(checker)
        return 0
    checker.run()
    if args.compile:
        compiler = find_gcc()
        if compiler is None:
            print("skipped the checks that need GCC: not found (set CC to its name)")
        else:
            compile_host_sources(checker, compiler)
    problems = checker.sorted_problems()
    for problem in problems:
        print(problem)
    print(f"{len(checker.sources)} files, {len(problems)} problem(s)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
