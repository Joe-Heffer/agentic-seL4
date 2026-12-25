#!/usr/bin/env bash
#
# Entrypoint for a headless Isabelle2025-2 server worker.
#
# Isabelle's built-in server binds exclusively to 127.0.0.1 with a random UUID
# password. This wrapper launches it on 127.0.0.1:$ISABELLE_INTERNAL_PORT and
# relays TCP from 0.0.0.0:$ISABELLE_SERVER_PORT so Docker port publishing works.
# If ISABELLE_SERVER_PASSWORD is set, clients must authenticate with it and the
# relay substitutes Isabelle's internal UUID password on the loopback leg;
# otherwise Isabelle's random password is preserved end-to-end and logged.

set -euo pipefail

exec python3 - <<'PY'
import hmac
import json
import os
import re
import signal
import socket
import subprocess
import sys
import threading
from pathlib import Path

isabelle_bin = os.environ.get("ISABELLE_BIN", "/home/isabelle/Isabelle/bin/isabelle")
server_name = os.environ.get("ISABELLE_SERVER_NAME", "agentic")
listen_host = os.environ.get("ISABELLE_LISTEN_HOST", "0.0.0.0")
listen_port = int(os.environ.get("ISABELLE_SERVER_PORT", "9999"))
internal_port = int(os.environ.get("ISABELLE_INTERNAL_PORT", "9998"))
configured_password = os.environ.get("ISABELLE_SERVER_PASSWORD", "")
info_file = os.environ.get("ISABELLE_INFO_FILE", "")

stop_event = threading.Event()
info_pattern = re.compile(
    r'^server "([^"]*)" = 127\.0\.0\.1:(\d+) \(password "([^"]*)"\)$'
)

server_proc = subprocess.Popen(
    [isabelle_bin, "server", "-n", server_name, "-p", str(internal_port)],
    stdout=subprocess.PIPE,
    stderr=subprocess.STDOUT,
    text=True,
    bufsize=1,
)

internal_password = None
actual_internal_port = internal_port

assert server_proc.stdout is not None
for raw_line in server_proc.stdout:
    line = raw_line.strip()
    if not line:
        continue
    match = info_pattern.match(line)
    if match:
        actual_internal_port = int(match.group(2))
        internal_password = match.group(3)
        break
    print(f"[isabelle] {line}", flush=True)

if internal_password is None:
    rc = server_proc.wait()
    print(f"error: isabelle server exited before announcing address (rc={rc})", file=sys.stderr, flush=True)
    sys.exit(1)

if info_file:
    payload = {
        "name": server_name,
        "host": listen_host,
        "port": listen_port,
        "internal_port": actual_internal_port,
        "password": configured_password or internal_password,
    }
    Path(info_file).parent.mkdir(parents=True, exist_ok=True)
    Path(info_file).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

if configured_password:
    print(
        f'server "{server_name}" listening on {listen_host}:{listen_port} '
        f'(relaying to 127.0.0.1:{actual_internal_port}, configured password active)',
        flush=True,
    )
else:
    print(
        f'server "{server_name}" = {listen_host}:{listen_port} '
        f'(password "{internal_password}")',
        flush=True,
    )


def _drain_stdout() -> None:
    assert server_proc.stdout is not None
    for raw_line in server_proc.stdout:
        line = raw_line.rstrip("\n")
        if line:
            print(f"[isabelle] {line}", flush=True)
        if "Timer already cancelled" in line or 'Exception in thread "event_timer"' in line:
            # Stopping a session can kill the timer that all sessions share. Every later
            # check would fail, so exit and let the container restart.
            print("error: isabelle server lost its timer, exiting", file=sys.stderr, flush=True)
            stop_event.set()


stdout_thread = threading.Thread(target=_drain_stdout, daemon=True)
stdout_thread.start()


def _pipe(src: socket.socket, dst: socket.socket) -> None:
    try:
        while True:
            chunk = src.recv(65536)
            if not chunk:
                break
            dst.sendall(chunk)
    except OSError:
        pass
    finally:
        try:
            dst.shutdown(socket.SHUT_WR)
        except OSError:
            pass


def _handle_client(client: socket.socket) -> None:
    upstream = None
    try:
        leftover = b""
        if configured_password:
            buf = bytearray()
            while b"\n" not in buf and len(buf) < 4096:
                chunk = client.recv(1024)
                if not chunk:
                    return
                buf.extend(chunk)
            if b"\n" not in buf:
                client.sendall(b'ERROR {"message":"password line too long"}\n')
                return
            first_line, leftover = bytes(buf).split(b"\n", 1)
            supplied = first_line.rstrip(b"\r").decode("utf-8", errors="replace")
            if not hmac.compare_digest(supplied, configured_password):
                client.sendall(b'ERROR {"message":"authentication failed"}\n')
                return

        upstream = socket.create_connection(("127.0.0.1", actual_internal_port), timeout=10)
        upstream.settimeout(None)
        client.settimeout(None)
        if configured_password:
            upstream.sendall((internal_password + "\n").encode("utf-8"))
            if leftover:
                upstream.sendall(leftover)

        t_up = threading.Thread(target=_pipe, args=(client, upstream), daemon=True)
        t_down = threading.Thread(target=_pipe, args=(upstream, client), daemon=True)
        t_up.start()
        t_down.start()
        t_up.join()
        t_down.join()
    except OSError as exc:
        print(f"[relay] connection error: {exc}", file=sys.stderr, flush=True)
    finally:
        if upstream is not None:
            upstream.close()
        client.close()


listener = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
listener.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
listener.bind((listen_host, listen_port))
listener.listen(64)
listener.settimeout(0.5)


def _shutdown(signum, _frame) -> None:
    if not stop_event.is_set():
        print(f"received signal {signum}, stopping isabelle server", flush=True)
        stop_event.set()


signal.signal(signal.SIGTERM, _shutdown)
signal.signal(signal.SIGINT, _shutdown)

try:
    while not stop_event.is_set():
        if server_proc.poll() is not None:
            print(f"error: isabelle server exited unexpectedly (rc={server_proc.returncode})", file=sys.stderr, flush=True)
            break
        try:
            conn, _ = listener.accept()
        except TimeoutError:
            continue
        except OSError:
            if stop_event.is_set():
                break
            raise
        threading.Thread(target=_handle_client, args=(conn,), daemon=True).start()
finally:
    listener.close()
    try:
        subprocess.run(
            [isabelle_bin, "server", "-n", server_name, "-x"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=10,
            check=False,
        )
    except (OSError, subprocess.SubprocessError):
        pass
    if server_proc.poll() is None:
        server_proc.terminate()
        try:
            server_proc.wait(timeout=10)
        except subprocess.TimeoutExpired:
            server_proc.kill()
PY
