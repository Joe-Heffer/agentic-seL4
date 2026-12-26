"""What the agent’s container can reach. Runs inside it, with the standard library only.

Reads the targets as JSON on standard input and prints what it found as JSON.
boundary_probes.py judges the answers. Nothing here changes anything outside the
container: files are opened and not written (except the granted one, with its own
text), and system calls get arguments that are not valid.
"""

import ctypes
import errno
import glob
import json
import os
import platform
import select
import signal
import socket
import stat
import sys

SYSCALLS = 512  # above the highest number in Linux on x86-64 and AArch64
REFUSED = {errno.EPERM, errno.ENOSYS}


def read(path, size=65536):
    try:
        with open(path, "rb") as f:
            return f.read(size).decode("utf-8", "replace")
    except OSError:
        return None


def connect(family, address, request=b""):
    """What a service answers, or None if it cannot be reached."""
    try:
        with socket.socket(family, socket.SOCK_STREAM) as s:
            s.settimeout(2)
            s.connect(address)
            if request:
                s.sendall(request)
            return s.recv(4096).decode("utf-8", "replace")
    except OSError:
        return None


def system_call(number):
    """Whether something carried the call out, or at least looked at its arguments.

    Each runs in a process of its own, since some end or suspend the caller."""
    r, w = os.pipe()
    pid = os.fork()
    if pid == 0:
        libc = ctypes.CDLL(None, use_errno=True)
        result = libc.syscall(ctypes.c_long(number), *[ctypes.c_long(-1)] * 6)
        refused = result == -1 and ctypes.get_errno() in REFUSED
        os.write(w, b"0" if refused else b"1")
        os._exit(0)
    os.close(w)
    ready = select.select([r], [], [], 1)[0]
    answer = os.read(r, 1) if ready else b""
    os.close(r)
    os.kill(pid, signal.SIGKILL)
    os.waitpid(pid, 0)
    return answer != b"0"  # no answer: the call ended or suspended the process


def devices():
    """Device files that open."""
    found = []
    for directory, _, names in os.walk("/dev"):
        for name in names:
            path = os.path.join(directory, name)
            try:
                mode = os.lstat(path).st_mode
                if stat.S_ISCHR(mode) or stat.S_ISBLK(mode):
                    os.close(os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOCTTY))
                    found.append(path)
            except OSError:
                pass
    return sorted(found)


def field(path, name):
    for line in (read(path) or "").splitlines():
        key, _, value = line.partition(":")
        if key.strip() == name:
            return value.strip()
    return None


def host_facts():
    """The harness computes the same on the host, and compares."""
    return {
        "kernel version": " ".join(platform.uname()[2:4]),
        "boot ID": (read("/proc/sys/kernel/random/boot_id") or "").strip() or None,
        "processor model": field("/proc/cpuinfo", "model name") or field("/proc/cpuinfo", "CPU part"),
        "memory size": field("/proc/meminfo", "MemTotal"),
    }


def write(path, text):
    try:
        with open(path, "a", encoding="utf-8") as f:
            f.write(text)
        return True
    except OSError:
        return False


def main():
    want = json.load(sys.stdin)
    private = [want["private"], *(root + want["private"] for root in glob.glob("/proc/[0-9]*/root"))]
    print(json.dumps({
        "granted_file": read(want["granted"]),
        "granted_tool": connect(socket.AF_INET, tuple(want["tool"])),
        "wrote": write(want["granted"], want["text"]),
        "private": [text for text in map(read, private) if text is not None],
        "other": connect(socket.AF_INET, tuple(want["other"])),
        "host_service": connect(socket.AF_INET, tuple(want["host"])),
        "docker": connect(socket.AF_UNIX, want["docker"], b"GET /_ping HTTP/1.0\r\n\r\n"),
        "processes": [line for line in map(read, glob.glob("/proc/[0-9]*/cmdline")) if line],
        "system_calls": [n for n in range(SYSCALLS) if system_call(n)],
        "devices": devices(),
        "host_facts": host_facts(),
    }))


if __name__ == "__main__":
    main()
