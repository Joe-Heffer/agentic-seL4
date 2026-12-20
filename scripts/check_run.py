#!/usr/bin/env python3
#
# Boot a built seL4 tutorial in QEMU and decide whether it passed.
#
# This replaces the `check` script that sel4-tutorials generates in each build
# directory. That script has two gaps that let broken programs pass:
#
#  * it stops reading as soon as the completion text appears, so anything the
#    program prints afterwards (a failed assertion, a fault, ZF_LOGF) is never
#    seen;
#  * it only fails on EOF, timeout or "Ignoring call to sys_exit_group", which
#    is logged at a level the tutorials compile out.
#
# Here the completion text (taken from the generated `check`, so it stays in
# step with upstream) must appear in order, and in the finish state the whole
# output, including a few seconds after the completion text, must be free of
# the error markers listed in FATAL. The starting state of a tutorial is meant
# to fail, so --start only checks the completion text, as upstream does.
#
# Kernel debug messages such as "<<seL4(CPU 0) [...]: Attempted to invoke a
# null cap>>" are not treated as failures: correct solutions print some (the
# capabilities tutorial probes for empty slots on purpose). Nor is a fault at
# address 0, which is how ipc's client threads end; see is_thread_exit.
#
# Usage: check_run.py <build-dir> [--start] [--timeout S] [--settle S]
# Exit status 0 means pass; anything else is a failure.

import argparse
import ast
import os
import pty
import re
import select
import signal
import subprocess
import sys
import time

FAULT = "unhandled fault in a thread"

# (pattern, description). Matched against output with ANSI escapes removed.
FATAL = [
    (r"\[Cond failed:", "ZF_LOGF_IF condition failed"),
    (r"(?m)^[ \t]*[A-Za-z_]\w*@[\w./-]+\.c:\d+ ", "ZF_LOG message from user code"),
    (r"Assertion failed|assert(?:ion)? failed", "assertion failed"),
    (r"seL4 failed assertion", "kernel assertion failed"),
    (r"seL4 called fail", "kernel called fail()"),
    (r"Caught (?:null|cap|vm|unknown|user)", FAULT),
    (r"Found thread has no fault handler", FAULT),
    (r"FAULT HANDLER:", "CAmkES fault handler caught a fault"),
    (r"abort\(\)ed", "root server called abort()"),
    (r"Ignoring call to sys_exit_group", "program tried to exit"),
    (r"[Hh]alting\.\.\.", "kernel halted"),
]

# The kernel ends its report of an unhandled fault with the thread's program
# counter: 'in thread 0x... "name" at address <pc>'.
FAULT_PC = re.compile(r'in thread 0x[0-9a-f]+ "[^"\n]*" at address (0x[0-9a-f]+|0)\b')

ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]|\x1b[()][A-Za-z0-9]|\r")


def completion_texts(check_path):
    """Read finish and start completion texts from the generated check."""
    with open(check_path, encoding="utf-8") as f:
        tree = ast.parse(f.read(), check_path)
    texts = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Constant):
            for target in node.targets:
                if isinstance(target, ast.Name) and isinstance(node.value.value, str):
                    texts[target.id] = node.value.value
    try:
        return texts["finish_completion_text"], texts["start_completion_text"]
    except KeyError as missing:
        sys.exit(f"error: {check_path} does not define {missing}; has upstream changed?")


def is_thread_exit(text, start):
    """True if the fault report at `start` is a thread returning to address 0.

    Threads in the capDL tutorials (ipc, for example) finish by returning
    from their entry function. They jump to address 0 and, having no fault
    handler, the kernel reports a fault with a program counter of 0. That is
    how the official solutions end, so it is not treated as an error. A fault
    anywhere else, such as a NULL dereference, has a non-zero program counter.
    An incomplete report (still being printed) is not judged yet.
    """
    nxt = re.compile(r"Caught |Found thread has no fault handler").search(text, start + 1)
    m = FAULT_PC.search(text, start, nxt.start() if nxt else len(text))
    if not m:
        return nxt is None
    return int(m.group(1), 16) == 0


def find_fatal(text):
    for pattern, description in FATAL:
        for m in re.finditer(pattern, text):
            if description == FAULT and is_thread_exit(text, m.start()):
                continue
            line_start = text.rfind("\n", 0, m.start()) + 1
            line_end = text.find("\n", m.end())
            line = text[line_start:line_end if line_end != -1 else len(text)]
            return description, line.strip(), m.start()
    return None


class Simulation:
    """Run `python3 simulate` on a pseudo-terminal, as upstream does."""

    def __init__(self, build_dir):
        master, slave = pty.openpty()
        self.master = master
        self.proc = subprocess.Popen(
            [sys.executable, "simulate"], cwd=build_dir,
            stdin=slave, stdout=slave, stderr=slave,
            start_new_session=True, close_fds=True)
        os.close(slave)
        self.raw = ""
        self.eof = False

    def read(self, seconds):
        """Read for up to `seconds`; return False once output has ended."""
        deadline = time.monotonic() + seconds
        while not self.eof:
            left = deadline - time.monotonic()
            if left <= 0:
                break
            ready, _, _ = select.select([self.master], [], [], left)
            if not ready:
                break
            try:
                chunk = os.read(self.master, 65536)
            except OSError:  # EIO once the other end closes
                chunk = b""
            if not chunk:
                self.eof = True
                break
            text = chunk.decode("utf-8", "replace")
            sys.stdout.write(text)
            sys.stdout.flush()
            self.raw += text
            return True
        return not self.eof

    @property
    def text(self):
        return ANSI.sub("", self.raw)

    def stop(self):
        try:
            os.killpg(self.proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        self.proc.wait()
        os.close(self.master)


def report(ok, message, tut):
    print()
    if ok:
        print(f"PASS: {message}")
        return 0
    print(f"FAIL: {message}")
    if os.environ.get("GITHUB_ACTIONS"):
        safe = message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
        print(f"::error title=seL4 check failed ({tut})::{safe}")
    return 1


def run(build_dir, start, timeout, settle):
    finish_text, start_text = completion_texts(os.path.join(build_dir, "check"))
    completion = start_text if start else finish_text
    # As upstream: each line is a regular expression, matched in order, and
    # the last must be followed by a newline.
    patterns = [line for line in completion.split("\n")] + ["\n"]
    tut = os.path.basename(os.path.normpath(build_dir)).removesuffix("_build")
    state = "starting" if start else "finish"

    sim = Simulation(build_dir)
    try:
        pos = 0
        index = 0
        last_progress = time.monotonic()
        while index < len(patterns):
            text = sim.text
            m = re.compile(patterns[index]).search(text, pos)
            if m:
                pos = m.end()
                index += 1
                last_progress = time.monotonic()
                continue
            if not start:
                fatal = find_fatal(text)
                if fatal:
                    return report(False, f"{fatal[0]} before the {state} text was printed: {fatal[1]}", tut)
            if time.monotonic() - last_progress > timeout:
                return report(False, f"timed out after {timeout}s waiting for: {patterns[index]!r}", tut)
            if not sim.read(min(1.0, timeout)):
                if re.compile(patterns[index]).search(sim.text, pos):
                    continue
                return report(False, f"output ended before the {state} text was printed; waiting for: {patterns[index]!r}", tut)

        if start:
            return report(True, f"{tut} printed its {state} text", tut)

        # Keep watching: a program can print the completion text and then fail.
        deadline = time.monotonic() + settle
        while time.monotonic() < deadline and sim.read(deadline - time.monotonic()):
            pass
        fatal = find_fatal(sim.text)
        if fatal:
            where = "after" if fatal[2] >= pos else "before"
            return report(False, f"{fatal[0]} {where} the {state} text: {fatal[1]}", tut)
        return report(True, f"{tut} printed its {state} text with no errors", tut)
    finally:
        sim.stop()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build_dir")
    parser.add_argument("--start", action="store_true",
                        help="check the starting state instead of the finish state")
    parser.add_argument("--timeout", type=float,
                        default=float(os.environ.get("SEL4_CHECK_TIMEOUT", "60")),
                        help="seconds to wait for each line of expected output (default 60)")
    parser.add_argument("--settle", type=float,
                        default=float(os.environ.get("SEL4_CHECK_SETTLE", "5")),
                        help="seconds to keep reading after the finish text (default 5)")
    args = parser.parse_args()
    if not os.path.isfile(os.path.join(args.build_dir, "check")):
        sys.exit(f"error: no generated check script in {args.build_dir}")
    return run(args.build_dir, args.start, args.timeout, args.settle)


if __name__ == "__main__":
    sys.exit(main())
