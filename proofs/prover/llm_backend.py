"""LLM backends for the proof sketcher and parallel subgoal workers."""

from __future__ import annotations

import json
import os
import time
import urllib.error
import urllib.request
from dataclasses import dataclass
from typing import Callable, Protocol


@dataclass
class LLMResponse:
    text: str
    model: str
    prompt_tokens: int = 0
    completion_tokens: int = 0
    cost_usd: float = 0.0
    elapsed_s: float = 0.0


class LLMBackend(Protocol):
    def generate(
        self,
        *,
        role: str,
        strategy: str,
        prompt: str,
        temperature: float = 0.2,
        seed: int | None = None,
    ) -> LLMResponse: ...


class OpenAICompatibleBackend:
    """Minimal stdlib HTTP client for any OpenAI-compatible chat completions API."""

    def __init__(
        self,
        *,
        model: str,
        base_url: str = "https://api.openai.com/v1",
        api_key_env: str | None = "OPENAI_API_KEY",
        input_cost_per_1m: float = 0.0,
        output_cost_per_1m: float = 0.0,
        timeout_s: float = 60.0,
    ) -> None:
        self.model = model
        self.base_url = base_url.rstrip("/")
        self.api_key_env = api_key_env
        self.input_cost_per_1m = input_cost_per_1m
        self.output_cost_per_1m = output_cost_per_1m
        self.timeout_s = timeout_s

    def generate(
        self,
        *,
        role: str,
        strategy: str,
        prompt: str,
        temperature: float = 0.2,
        seed: int | None = None,
    ) -> LLMResponse:
        headers = {"Content-Type": "application/json"}
        if self.api_key_env:
            api_key = os.environ.get(self.api_key_env, "")
            if not api_key:
                raise RuntimeError(f"Environment variable {self.api_key_env!r} is not set")
            headers["Authorization"] = f"Bearer {api_key}"

        system_msg = (
            f"You are an Isabelle/HOL proof {role} using strategy {strategy!r}. "
            "Emit only valid Isabelle/Isar proof text without axioms, oracles or Skip_Proof."
        )
        payload: dict = {
            "model": self.model,
            "temperature": temperature,
            "messages": [
                {"role": "system", "content": system_msg},
                {"role": "user", "content": prompt},
            ],
        }
        if seed is not None:
            payload["seed"] = seed

        req = urllib.request.Request(
            url=f"{self.base_url}/chat/completions",
            data=json.dumps(payload).encode("utf-8"),
            headers=headers,
            method="POST",
        )
        t0 = time.monotonic()
        try:
            with urllib.request.urlopen(req, timeout=self.timeout_s) as resp:
                data = json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            detail = exc.read().decode("utf-8", errors="replace")[:500]
            raise RuntimeError(f"LLM API error HTTP {exc.code}: {detail}") from exc
        elapsed = time.monotonic() - t0

        text = data["choices"][0]["message"]["content"]
        usage = data.get("usage", {})
        p_tok = int(usage.get("prompt_tokens", 0))
        c_tok = int(usage.get("completion_tokens", 0))
        cost = (p_tok * self.input_cost_per_1m + c_tok * self.output_cost_per_1m) / 1_000_000.0
        return LLMResponse(
            text=text,
            model=data.get("model", self.model),
            prompt_tokens=p_tok,
            completion_tokens=c_tok,
            cost_usd=cost,
            elapsed_s=elapsed,
        )


ScriptHook = Callable[[str, str, str, float, int | None], LLMResponse]


class ScriptedLLMBackend:
    """Deterministic LLM backend for tests and offline ablation benchmarks."""

    def __init__(self, handler: ScriptHook, *, model: str = "scripted-mock") -> None:
        self._handler = handler
        self.model = model
        self.calls = 0

    def generate(
        self,
        *,
        role: str,
        strategy: str,
        prompt: str,
        temperature: float = 0.2,
        seed: int | None = None,
    ) -> LLMResponse:
        self.calls += 1
        return self._handler(role, strategy, prompt, temperature, seed)
