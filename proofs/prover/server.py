"""Start or reuse a local Isabelle server and session for interactive checks.

The server outlives the command that started it. Its address, password and session
identifiers are kept in ``workspace/isabelle-check/`` so later checks can reuse them.
"""

from __future__ import annotations

import contextlib
import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
import uuid
from collections.abc import Iterator, Sequence
from pathlib import Path

from .isabelle_backend import IsabelleServerBackend, SessionStartError

ROOT = Path(__file__).resolve().parent.parent.parent
STATE_DIR = ROOT / "workspace" / "isabelle-check"
DEFAULT_IMAGE = "makarius/isabelle:Isabelle2025-2"
CONTAINER_PORT = 9999
CONTAINER_ISABELLE = "/home/isabelle/Isabelle/bin/isabelle"

# show_states prints the goals after each proof command. The delays are how long the
# server waits before it reports a finished theory; the defaults add two seconds.
CHECK_OPTIONS = (
    "quick_and_dirty=false",
    "show_states=true",
    "headless_consolidate_delay=0.2",
    "headless_check_delay=0.1",
)

_ADDRESS_RE = re.compile(r'^server "[^"]*" = ([\d.]+):(\d+) \(password "([^"]*)"\)', re.MULTILINE)


class ServerError(Exception):
    """No Isabelle server could be started or reached."""


def server_mode() -> str:
    """``native`` or ``docker``, following ``scripts/isabelle.sh`` where both exist."""
    if os.environ.get("ISABELLE_NATIVE") == "1" or not shutil.which("docker"):
        if not shutil.which("isabelle"):
            raise ServerError(
                "neither docker nor isabelle found on PATH"
                if os.environ.get("ISABELLE_NATIVE") != "1"
                else "isabelle not found on PATH (unset ISABELLE_NATIVE to use Docker)"
            )
        return "native"
    return "docker"


def _server_name(state_dir: Path) -> str:
    digest = hashlib.sha256(str(state_dir.resolve()).encode("utf-8")).hexdigest()[:12]
    return f"agentic-sel4-check-{digest}"


@contextlib.contextmanager
def _locked_state(state_dir: Path) -> Iterator[dict]:
    """Yield the saved state under a lock, and save it afterwards."""
    state_dir.mkdir(parents=True, exist_ok=True)
    fd = os.open(state_dir / "state.json", os.O_RDWR | os.O_CREAT, 0o600)
    with os.fdopen(fd, "r+", encoding="utf-8") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        try:
            state = json.loads(f.read() or "{}")
        except json.JSONDecodeError:
            state = {}
        try:
            yield state
        finally:
            f.seek(0)
            f.truncate()
            json.dump(state, f, indent=2)


def _is_reachable(server: dict) -> bool:
    backend = IsabelleServerBackend(server["host"], server["port"], server["password"])
    try:
        backend._connect(5.0).close()
    except OSError:
        return False
    return True


def _run(command: Sequence[str], **kwargs) -> str:
    result = subprocess.run(command, capture_output=True, text=True, check=False, **kwargs)
    if result.returncode != 0:
        raise ServerError(f"{' '.join(command[:2])} failed: {result.stderr.strip()}")
    return result.stdout.strip()


def _start_native(state_dir: Path, deadline: float) -> dict:
    # `isabelle server -n` prints the address of a running server of that name, or
    # becomes that server.
    log_path = state_dir / "server.log"
    log_path.unlink(missing_ok=True)
    with os.fdopen(os.open(log_path, os.O_WRONLY | os.O_CREAT, 0o600), "w") as log:
        proc = subprocess.Popen(
            ["isabelle", "server", "-n", _server_name(state_dir)],
            stdin=subprocess.DEVNULL,
            stdout=log,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
    while time.monotonic() < deadline:
        exited = proc.poll() is not None
        output = log_path.read_text(encoding="utf-8")
        m = _ADDRESS_RE.search(output)
        if m:
            log_path.write_text("", encoding="utf-8")  # it holds the password
            return {"host": m.group(1), "port": int(m.group(2)), "password": m.group(3)}
        if exited:
            raise ServerError(f"isabelle server exited: {output.strip()}")
        time.sleep(0.1)
    proc.terminate()
    raise ServerError("isabelle server did not start in time")


def _start_docker(state_dir: Path, deadline: float) -> dict:
    name = _server_name(state_dir)
    scratch = state_dir / "scratch"
    password = str(uuid.uuid4())
    subprocess.run(["docker", "rm", "-f", name], capture_output=True, check=False)
    _run(
        [
            "docker", "run", "-d", "--rm", "--name", name,
            "-p", f"127.0.0.1::{CONTAINER_PORT}",
            "-e", "ISABELLE_SERVER_PASSWORD",
            "-v", f"{scratch}:/scratch:ro",
            "-v", f"{ROOT}:{ROOT}:ro",
            "--entrypoint", "/bin/bash",
            os.environ.get("ISABELLE_IMAGE", DEFAULT_IMAGE),
            str(ROOT / "proofs" / "docker" / "entrypoint.sh"),
        ],
        env={**os.environ, "ISABELLE_SERVER_PASSWORD": password},
    )  # fmt: skip
    port = int(_run(["docker", "port", name, str(CONTAINER_PORT)]).splitlines()[0].rsplit(":", 1)[1])
    server = {"host": "127.0.0.1", "port": port, "password": password}
    while time.monotonic() < deadline:
        if _is_reachable(server):
            return server
        time.sleep(0.3)
    subprocess.run(["docker", "rm", "-f", name], capture_output=True, check=False)
    raise ServerError("isabelle server container did not start in time")


def _session_digest(session_dirs: Sequence[str]) -> str:
    """Hash the sources of a session, so that a changed session is rebuilt."""
    digest = hashlib.sha256()
    for session_dir in session_dirs:
        for path in sorted(Path(session_dir).rglob("*")):
            if path.is_file() and (path.suffix in (".thy", ".ML") or path.name in ("ROOT", "ROOTS")):
                digest.update(f"{path}\0".encode("utf-8") + path.read_bytes() + b"\0")
    return digest.hexdigest()


class CheckServer:
    """A server and a kept session, shared by successive ``check`` commands."""

    def __init__(
        self,
        *,
        session: str = "HOL",
        session_dirs: Sequence[str] = (),
        start_timeout_s: float = 300.0,
        state_dir: Path = STATE_DIR,
        external: dict | None = None,
        scratch_dir: str | None = None,
        container_scratch_dir: str | None = None,
    ) -> None:
        self.state_dir = Path(state_dir)
        self.external = external
        self.start_timeout_s = start_timeout_s
        self.session_dirs = tuple(session_dirs)
        self.session = session
        self.scratch_dir = scratch_dir
        self.container_scratch_dir = container_scratch_dir
        self.server_started = False
        self.session_started = False
        self._session_key = json.dumps([session, *self.session_dirs])

    def _ensure_server(self, state: dict, deadline: float) -> dict:
        if self.external is not None:
            key = f"{self.external['host']}:{self.external['port']}"
            if not _is_reachable(self.external):
                raise ServerError(f"cannot connect to isabelle server at {key}")
            server = state.setdefault(key, {"sessions": {}})
            return {**self.external, "sessions": server["sessions"]}

        mode = server_mode()
        server = state.get(mode)
        if server is None or not _is_reachable(server):
            scratch = self.state_dir / "scratch"
            scratch.mkdir(exist_ok=True)
            scratch.chmod(0o755)
            start = _start_native if mode == "native" else _start_docker
            server = state[mode] = {**start(self.state_dir, deadline), "sessions": {}}
            self.server_started = True
        return server

    def connect(self) -> IsabelleServerBackend:
        """Return a backend with a session ready, starting what is not running."""
        deadline = time.monotonic() + self.start_timeout_s
        with _locked_state(self.state_dir) as state:
            server = self._ensure_server(state, deadline)
            if self.external is not None:
                scratch, container_scratch = self.scratch_dir, self.container_scratch_dir
            else:
                scratch = self.state_dir / "scratch"
                container_scratch = "/scratch" if server_mode() == "docker" else None
            backend = IsabelleServerBackend(
                server["host"],
                server["port"],
                server["password"],
                self.session,
                session_dirs=self.session_dirs,
                options=CHECK_OPTIONS,
                scratch_dir=scratch,
                container_scratch_dir=container_scratch,
                keep_session=True,
            )
            digest = _session_digest(self.session_dirs)
            saved = server["sessions"].get(self._session_key)
            if saved is not None and saved["digest"] == digest:
                backend.session_id = saved["id"]
                return backend
            if saved is not None:
                backend.stop_session(saved["id"])
                del server["sessions"][self._session_key]
            try:
                session_id = backend.start_session(max(1.0, deadline - time.monotonic()))
            except TimeoutError as exc:
                raise ServerError("the Isabelle session did not start in time") from exc
            except (SessionStartError, OSError) as exc:
                raise ServerError(str(exc)) from exc
            server["sessions"][self._session_key] = {"id": session_id, "digest": digest}
            self.session_started = True
            return backend

    def isabelle_command(self) -> list[str]:
        """Command prefix that runs ``isabelle`` where the server keeps its heaps."""
        if server_mode() == "native":
            return ["isabelle"]
        return ["docker", "exec", "-i", _server_name(self.state_dir), CONTAINER_ISABELLE]

    def stop_other_sessions(self, prefix: str) -> None:
        """Stop kept sessions whose name starts with ``prefix``, apart from this one.

        Each holds the memory of a whole Isabelle process."""
        with _locked_state(self.state_dir) as state:
            if self.external is not None:
                saved_server = state.get(f"{self.external['host']}:{self.external['port']}")
                if saved_server is None or not _is_reachable(self.external):
                    return
                server = {**self.external, "sessions": saved_server["sessions"]}
            else:
                server = state.get(server_mode())
                if server is None or not _is_reachable(server):
                    return
            backend = IsabelleServerBackend(server["host"], server["port"], server["password"])
            for key, saved in list(server["sessions"].items()):
                if key != self._session_key and json.loads(key)[0].startswith(prefix):
                    backend.stop_session(saved["id"])
                    del server["sessions"][key]

    def save(self, backend: IsabelleServerBackend) -> None:
        """Record the session the backend ended with, for the next check."""
        with _locked_state(self.state_dir) as state:
            for server in state.values():
                saved = server["sessions"].get(self._session_key)
                address = (server.get("host"), server.get("port"))
                if self.external is not None:
                    key = f"{self.external['host']}:{self.external['port']}"
                    matches = server is state.get(key)
                else:
                    matches = address == (backend.host, backend.port)
                if not matches or saved is None:
                    continue
                if backend.session_id is None:
                    del server["sessions"][self._session_key]
                else:
                    saved["id"] = backend.session_id


def stop_servers(state_dir: Path = STATE_DIR) -> list[str]:
    """Stop the servers started by ``CheckServer`` and return their modes."""
    stopped = []
    if not (state_dir / "state.json").exists():
        return stopped
    with _locked_state(state_dir) as state:
        for mode in ("native", "docker"):
            server = state.pop(mode, None)
            if server is None:
                continue
            if mode == "docker":
                subprocess.run(
                    ["docker", "rm", "-f", _server_name(state_dir)], capture_output=True, check=False
                )
            else:
                backend = IsabelleServerBackend(server["host"], server["port"], server["password"])
                try:
                    conn = backend._connect(10.0)
                    try:
                        conn.command("shutdown")
                    finally:
                        conn.close()
                except OSError:
                    pass
            stopped.append(mode)
    return stopped
