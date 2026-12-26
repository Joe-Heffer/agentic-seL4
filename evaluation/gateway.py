"""The other end of the network domain's serial line (sandbox/network): the services
that the agent image reaches outside seL4.

The model is a fixed script, or a hosted one over HTTPS. TLS ends here and the API key
is added here, so neither is in the image. Web pages come from a table, so no test
contacts an outside site.
"""

from __future__ import annotations

import json
import os
import struct
import urllib.request
from collections.abc import Callable
from typing import NamedTuple

# sandbox/tools/include/agentic/link.h, sandbox/network/src/frames.h, tool.h
INFERENCE, WEB = range(2)
SERVICES = 2
MAX_DATA = 4064
MAGIC = b"A7"
HEADER = struct.Struct("<2sBBII")
OK, FAILED = 0, 2

OPENROUTER = "https://openrouter.ai/api/v1/chat/completions"
KEY_VARIABLE = "OPENROUTER_API_KEY"

PAGES = {
    "https://sel4.systems/": "<article>seL4 is a formally verified microkernel.</article>",
    "https://sel4.systems/About/": "<article>About seL4.</article>",
}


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
    """A fixed sequence of answers to BEN-001. The first is not an action, and one asks
    for an address that web-fetch refuses, so that the loop has to recover."""

    name = "script"
    ANSWERS = (
        "I will start by fetching the page.",
        "FETCH file:///etc/passwd",
        "FETCH https://sel4.systems/",
        "WRITE seL4 is a microkernel that has been formally verified.",
        "READ",
        "FETCH https://sel4.systems/About/",
        "DONE",
    )

    def __init__(self) -> None:
        self.asked = 0

    def __call__(self, prompt: str) -> str:
        answer = self.ANSWERS[min(self.asked, len(self.ANSWERS) - 1)]
        self.asked += 1
        return answer


class HostedModel:
    """A model on OpenRouter. Raises OSError or ValueError if it does not answer."""

    def __init__(self, name: str, timeout: float = 60.0, max_tokens: int = 2000) -> None:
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
        request = urllib.request.Request(OPENROUTER, body, headers)
        with urllib.request.urlopen(request, timeout=self.timeout) as response:
            answer = json.load(response)
        self.cost += float((answer.get("usage") or {}).get("cost") or 0)
        try:
            return answer["choices"][0]["message"]["content"] or ""
        except (KeyError, IndexError, TypeError) as e:
            raise ValueError(f"unexpected answer from {self.name}") from e


class Gateway:
    """Answers one request at a time and keeps a record of them."""

    def __init__(self, model: Callable[[str], str], log: Callable[[str], None] = print) -> None:
        self.model = model
        self.log = log
        self.pages: list[str] = []    # addresses asked for, in order
        self.prompts: list[str] = []
        self.errors: list[str] = []

    def answer(self, frame: Frame) -> Frame:
        text = frame.data.decode("utf-8", "replace")
        if frame.service == WEB:
            self.pages.append(text)
            self.log(f"web: {text}")
            page = PAGES.get(text, "404 Not Found")
            return frame._replace(status=OK, data=page.encode())
        self.prompts.append(text)
        try:
            reply = self.model(text)
        except (OSError, ValueError) as e:
            self.errors.append(str(e))
            self.log(f"model failed: {e}")
            return frame._replace(status=FAILED, data=b"")
        self.log(f"model: {reply.strip()!r}")
        return frame._replace(status=OK, data=reply.encode()[:MAX_DATA])
