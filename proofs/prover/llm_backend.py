"""LLM backends for the proof sketcher and parallel subgoal workers."""

from __future__ import annotations

import http.client
import json
import os
import re
import threading
import time
import urllib.error
import urllib.request
from collections.abc import Mapping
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


class LLMCallError(RuntimeError):
    """One model call failed or gave no usable reply. ``cost_usd`` is what it may have cost."""

    def __init__(self, message: str, *, cost_usd: float = 0.0, model: str = "unknown",
                 prompt_tokens: int = 0, completion_tokens: int = 0, elapsed_s: float = 0.0) -> None:
        super().__init__(message)
        self.response = LLMResponse(
            text="", model=model, prompt_tokens=prompt_tokens,
            completion_tokens=completion_tokens, cost_usd=cost_usd, elapsed_s=elapsed_s,
        )


class BudgetExhausted(RuntimeError):
    """The next model call could take the run over its spending limit."""


_FENCE_RE = re.compile(r"^```[^\n]*\n(.*?)^```[ \t]*$", re.DOTALL | re.MULTILINE)
_RETRY_STATUS = frozenset({429, 502, 503, 529})
_RETRY_DELAYS_S = (2.0, 8.0, 20.0)


def strip_code_fence(text: str) -> str:
    """Return the last fenced block of a reply, or the whole reply if it has none."""
    blocks = _FENCE_RE.findall(text)
    return (blocks[-1] if blocks else text).strip()


class Spending:
    """What a run has spent, and its limit. Backends that share one share the limit."""

    def __init__(self, max_cost_usd: float | None = None) -> None:
        if max_cost_usd is not None and max_cost_usd <= 0:
            raise ValueError("a run spending limit must be positive")
        self.max_cost_usd = max_cost_usd
        self.spent_usd = 0.0
        self._reserved_usd = 0.0
        self._lock = threading.Lock()

    def reserve(self, worst: float) -> None:
        """Set aside the most a call could cost, or end the run if that could pass the limit."""
        with self._lock:
            if self.max_cost_usd is not None and self.spent_usd + self._reserved_usd + worst > self.max_cost_usd:
                raise BudgetExhausted(
                    f"run spending limit ${self.max_cost_usd:.2f}: ${self.spent_usd:.4f} spent, "
                    f"${self._reserved_usd:.4f} reserved, next call could cost ${worst:.4f}"
                )
            self._reserved_usd += worst

    def settle(self, worst: float, cost: float) -> None:
        with self._lock:
            self._reserved_usd -= worst
            self.spent_usd += cost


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
    """Minimal stdlib HTTP client for any OpenAI-compatible chat completions API.

    With ``send_sampling=False``, ``temperature`` and ``seed`` are left out, for
    models that reject them. ``max_cost_usd`` limits everything this instance spends:
    each call first reserves the most it could cost, so parallel calls cannot
    overshoot. It needs both prices and ``max_tokens``. Pass one ``spending`` to
    several instances instead to give them a single limit.
    """

    def __init__(
        self,
        *,
        model: str,
        base_url: str = "https://api.openai.com/v1",
        api_key_env: str | None = "OPENAI_API_KEY",
        input_cost_per_1m: float = 0.0,
        output_cost_per_1m: float = 0.0,
        timeout_s: float = 60.0,
        max_tokens: int | None = None,
        send_sampling: bool = True,
        extra_body: Mapping[str, object] | None = None,
        max_cost_usd: float | None = None,
        spending: Spending | None = None,
    ) -> None:
        self.spending = spending or Spending(max_cost_usd)
        if self.spending.max_cost_usd is not None and not (
            max_tokens and input_cost_per_1m > 0 and output_cost_per_1m > 0
        ):
            raise ValueError("a run spending limit needs a positive limit, both token prices and max_tokens")
        self.model = model
        self.base_url = base_url.rstrip("/")
        self.api_key_env = api_key_env
        self.input_cost_per_1m = input_cost_per_1m
        self.output_cost_per_1m = output_cost_per_1m
        self.timeout_s = timeout_s
        self.max_tokens = max_tokens
        self.send_sampling = send_sampling
        self.extra_body = dict(extra_body or {})

    @property
    def spent_usd(self) -> float:
        return self.spending.spent_usd

    def describe(self) -> dict:
        """The settings to record with a run's results. Holds no key."""
        return {
            "model": self.model,
            "base_url": self.base_url,
            "input_cost_per_1m": self.input_cost_per_1m,
            "output_cost_per_1m": self.output_cost_per_1m,
            "max_tokens": self.max_tokens,
            "send_sampling": self.send_sampling,
            "extra_body": self.extra_body,
            "max_cost_usd": self.spending.max_cost_usd,
        }

    def _cost(self, prompt_tokens: int, completion_tokens: int) -> float:
        return (
            prompt_tokens * self.input_cost_per_1m + completion_tokens * self.output_cost_per_1m
        ) / 1_000_000.0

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
            "Emit only valid Isabelle/Isar proof text without axioms, oracles or Skip_Proof. "
            "Your reply is inserted directly after the lemma statement, so start with the proof "
            "itself (such as `by`, `proof` or `apply`), and do not restate the lemma, explain "
            "the proof or use Markdown."
        )
        payload: dict = {
            **self.extra_body,
            "model": self.model,
            "messages": [
                {"role": "system", "content": system_msg},
                {"role": "user", "content": prompt},
            ],
        }
        if self.send_sampling:
            payload["temperature"] = temperature
            if seed is not None:
                payload["seed"] = seed
        if self.max_tokens is not None:
            payload["max_tokens"] = self.max_tokens

        body = json.dumps(payload).encode("utf-8")
        # A token is at least one byte, so the request's length bounds its tokens.
        worst = self._cost(len(body), self.max_tokens or 0)
        self.spending.reserve(worst)
        cost = 0.0
        try:
            resp = self._call(body, headers, worst)
            cost = resp.cost_usd
            return resp
        except LLMCallError as exc:
            cost = exc.response.cost_usd
            raise
        finally:
            self.spending.settle(worst, cost)

    def _call(self, body: bytes, headers: dict[str, str], worst: float) -> LLMResponse:
        """Send one request. A call whose cost is unknown is charged at ``worst``."""

        req = urllib.request.Request(
            url=f"{self.base_url}/chat/completions",
            data=body,
            headers=headers,
            method="POST",
        )
        t0 = time.monotonic()
        for delay in (*_RETRY_DELAYS_S, None):
            try:
                with urllib.request.urlopen(req, timeout=self.timeout_s) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                break
            except urllib.error.HTTPError as exc:
                detail = exc.read().decode("utf-8", errors="replace")[:500]
                message = f"LLM API error HTTP {exc.code}: {detail}"
                if exc.code not in _RETRY_STATUS and exc.code < 500:
                    # A bad key, model or parameter fails every call, so end the run.
                    raise RuntimeError(message) from exc
                if exc.code not in _RETRY_STATUS or delay is None:
                    raise LLMCallError(message, model=self.model, elapsed_s=time.monotonic() - t0) from exc
                time.sleep(delay)
            except (OSError, http.client.HTTPException, ValueError) as exc:
                # The provider may have done the work and charged for it.
                raise LLMCallError(
                    f"LLM call failed: {type(exc).__name__}: {exc}",
                    cost_usd=worst, model=self.model, elapsed_s=time.monotonic() - t0,
                ) from exc
        elapsed = time.monotonic() - t0

        choice = (data.get("choices") or [{}])[0]
        text = strip_code_fence((choice.get("message") or {}).get("content") or "")
        usage = data.get("usage") or {}
        p_tok = int(usage.get("prompt_tokens", 0))
        c_tok = int(usage.get("completion_tokens", 0))
        # Some providers, such as OpenRouter, report what they charged.
        cost = max(self._cost(p_tok, c_tok), float(usage.get("cost") or 0.0))
        finish = choice.get("finish_reason")
        if not text or finish == "length":
            raise LLMCallError(
                f"no complete reply (finish_reason={finish!r}, error={data.get('error')!r})",
                cost_usd=cost if usage else worst, model=data.get("model", self.model),
                prompt_tokens=p_tok, completion_tokens=c_tok, elapsed_s=elapsed,
            )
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
