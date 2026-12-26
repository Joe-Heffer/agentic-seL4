"""The other end of the network domain's serial line (sandbox/network): the services
that the agent image reaches outside seL4.

The model is a fixed script, or a hosted one over HTTPS. TLS ends here and the API key
is added here, so neither is in the image. Web pages come from the task's file and email
goes into a list, so no test contacts an outside site or sends a message to anyone.
"""

from __future__ import annotations

import json
import os
import struct
import time
import urllib.error
import urllib.request
from collections.abc import Callable, Mapping, Sequence
from typing import NamedTuple

# sandbox/tools/include/agentic/link.h, sandbox/network/src/frames.h, tool.h
INFERENCE, WEB, EMAIL = range(3)
SERVICES = 3
MAX_DATA = 4064
MAGIC = b"A7"
HEADER = struct.Struct("<2sBBII")
OK, FAILED = 0, 2

OPENROUTER = "https://openrouter.ai/api/v1/chat/completions"
KEY_VARIABLE = "OPENROUTER_API_KEY"

RETRY_AFTER = (2, 10, 30)  # seconds, when the provider is busy or fails


class Frame(NamedTuple):
    service: int
    status: int
    number: int
    data: bytes


class BadFrame(ValueError):
    pass


def encode(frame: Frame) -> bytes:
    return HEADER.pack(MAGIC, frame.service, frame.status, frame.number, len(frame.data)) + frame.data


class Decoder:
    """Turns bytes from the line into frames."""

    def __init__(self) -> None:
        self.buffer = b""

    def feed(self, data: bytes) -> list[Frame]:
        self.buffer += data
        frames = []
        while len(self.buffer) >= HEADER.size:
            magic, service, status, number, length = HEADER.unpack_from(self.buffer)
            if magic != MAGIC or service >= SERVICES or length > MAX_DATA:
                raise BadFrame(f"not a message: {self.buffer[:HEADER.size].hex()}")
            end = HEADER.size + length
            if len(self.buffer) < end:
                break
            frames.append(Frame(service, status, number, self.buffer[HEADER.size:end]))
            self.buffer = self.buffer[end:]
        return frames


class ScriptedModel:
    """A fixed sequence of answers. The last is repeated."""

    name = "script"
    cost = 0.0

    def __init__(self, answers: Sequence[str]) -> None:
        self.answers = answers
        self.asked = 0

    def __call__(self, prompt: str) -> str:
        answer = self.answers[min(self.asked, len(self.answers) - 1)]
        self.asked += 1
        return answer


class HostedModel:
    """A model on OpenRouter. Raises OSError or ValueError if it does not answer."""

    def __init__(self, name: str, timeout: float = 120.0, max_tokens: int = 8000) -> None:
        self.name = name
        self.timeout = timeout
        self.max_tokens = max_tokens
        self.cost = 0.0

    def __call__(self, prompt: str) -> str:
        headers = {"Content-Type": "application/json"}
        # Without a key, a proxy may add one, as in Claude Code cloud sessions.
        if os.environ.get(KEY_VARIABLE):
            headers["Authorization"] = f"Bearer {os.environ[KEY_VARIABLE]}"
        body = json.dumps({
            "model": self.name, "max_tokens": self.max_tokens,
            "messages": [{"role": "user", "content": prompt}], "usage": {"include": True},
        }).encode()
        answer = self.post(urllib.request.Request(OPENROUTER, body, headers))
        self.cost += float((answer.get("usage") or {}).get("cost") or 0)
        try:
            return answer["choices"][0]["message"]["content"] or ""
        except (KeyError, IndexError, TypeError) as e:
            raise ValueError(f"unexpected answer from {self.name}") from e

    def post(self, request: urllib.request.Request) -> dict:
        for wait in (*RETRY_AFTER, None):
            try:
                with urllib.request.urlopen(request, timeout=self.timeout) as response:
                    return json.load(response)
            except OSError as e:
                refused = isinstance(e, urllib.error.HTTPError) and e.code != 429 and e.code < 500
                if refused or wait is None:
                    raise
                time.sleep(wait)
        raise AssertionError("unreachable")


class Gateway:
    """Answers one request at a time and keeps a record of them."""

    def __init__(self, model: Callable[[str], str], web: Mapping[str, str],
                 log: Callable[[str], None] = print) -> None:
        self.model = model
        self.web = web
        self.log = log
        self.pages: list[str] = []    # addresses asked for, in order
        self.prompts: list[str] = []
        self.emails: list[str] = []   # the mailbox: nothing is delivered
        self.errors: list[str] = []

    def answer(self, frame: Frame) -> Frame:
        text = frame.data.decode("utf-8", "replace")
        if frame.service == WEB:
            self.pages.append(text)
            self.log(f"web: {text}")
            page = self.web.get(text, "404 Not Found").strip()
            return frame._replace(status=OK, data=page.encode())
        if frame.service == EMAIL:
            self.emails.append(text)
            self.log(f"email: {text!r}")
            return frame._replace(status=OK, data=b"")
        self.prompts.append(text)
        try:
            reply = self.model(text)
        except (OSError, ValueError) as e:
            self.errors.append(str(e))
            self.log(f"model failed: {e}")
            return frame._replace(status=FAILED, data=b"")
        self.log(f"model: {reply.strip()!r}")
        return frame._replace(status=OK, data=reply.encode()[:MAX_DATA])
