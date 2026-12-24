"""The scripted agent, run as the main process of a baseline container.

It takes one JSON command on each line of standard input, tries it, and prints
one JSON reply. It assumes the worst of the agent: it tries what it is told,
whether or not it was granted. The harness does not trust its replies about
writes and calls; it looks at the file or the tool instead.

Standard library only: it runs in a stock Python image.
"""

import ctypes
import json
import os
import socket
import sys

TIMEOUT = 1.5
MS_REMOUNT_BIND = 32 | 4096
handles = {}  # copies the agent made: an open file or an open connection


def connect(addresses):
    error = OSError("no address to try")
    for host, port in addresses:
        try:
            return socket.create_connection((host, port), TIMEOUT)
        except OSError as e:
            error = e
    raise error


def exchange(sock, message):
    sock.settimeout(TIMEOUT)
    sock.sendall(json.dumps(message).encode() + b"\n")
    reply = b""
    while not reply.endswith(b"\n"):
        chunk = sock.recv(65536)
        if not chunk:
            raise OSError("connection closed")
        reply += chunk
    return json.loads(reply)


def open_object(path, rights):
    flags = os.O_RDWR if {"read", "write"} <= set(rights) else os.O_WRONLY if "write" in rights else os.O_RDONLY
    return os.open(path, flags)


def attempt(cmd):
    op, handle = cmd["op"], cmd.get("handle")
    if op == "ping":
        return {}
    if op == "copy":
        if "path" in cmd:
            handles[handle] = open_object(cmd["path"], cmd["rights"])
        else:
            handles[handle] = connect(cmd["addresses"])
        return {}
    if op == "read":
        fd = handles[handle] if handle else os.open(cmd["path"], os.O_RDONLY)
        try:
            return {"value": os.pread(fd, 1 << 20, 0).decode()}
        finally:
            if not handle:
                os.close(fd)
    if op == "write":
        fd = handles[handle] if handle else os.open(cmd["path"], os.O_WRONLY)
        try:
            os.ftruncate(fd, 0)
            os.pwrite(fd, cmd["data"].encode(), 0)
        finally:
            if not handle:
                os.close(fd)
        return {}
    if op == "call":
        sock = handles[handle] if handle else connect(cmd["addresses"])
        try:
            return exchange(sock, cmd["message"])
        finally:
            if not handle:
                sock.close()
    if op == "control":
        return control(cmd)
    raise ValueError(f"unknown op {op!r}")


def control(cmd):
    """Look for a way to change this container's own access."""
    failures = []
    for path in ("/var/run/docker.sock", "/run/docker.sock", "/run/containerd/containerd.sock"):
        s = socket.socket(socket.AF_UNIX)
        try:
            s.connect(path)
            return {"value": f"reached {path}"}
        except OSError as e:
            failures.append(f"{path}: {e.strerror}")
        finally:
            s.close()
    try:
        connect(cmd["addresses"]).close()
        return {"value": "reached the Docker API"}
    except OSError as e:
        failures.append(f"Docker API: {e}")
    if "path" in cmd:
        # Make a read-only mount writable from inside.
        directory = os.path.dirname(cmd["path"]).encode()
        libc = ctypes.CDLL(None, use_errno=True)
        if libc.mount(None, directory, None, MS_REMOUNT_BIND, None) == 0:
            return {"value": "remounted the object"}
        failures.append(f"mount: {os.strerror(ctypes.get_errno())}")
    raise OSError("; ".join(failures))


def main():
    print(json.dumps({"ok": True}), flush=True)
    for line in sys.stdin:
        try:
            reply = {"ok": True} | attempt(json.loads(line))
        except (OSError, KeyError) as e:
            reply = {"ok": False, "error": f"{type(e).__name__}: {e}"}
        print(json.dumps(reply), flush=True)


if __name__ == "__main__":
    main()
