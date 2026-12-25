"""AI-assisted Isabelle/HOL proof orchestrator and evaluation harness."""

from .check import CheckReport, Snippet, check_proof, load_snippet
from .evaluate import (
    default_ablation_configs,
    format_markdown_report,
    load_suite,
    pass_at_k,
    run_ablation_suite,
)
from .failure_taxonomy import FAILURE_CATEGORIES, FailureCategory, classify_failure
from .isabelle_backend import (
    CheckResult,
    IsabelleBackend,
    IsabelleServerBackend,
    IsabelleServerPool,
    MockIsabelleBackend,
)
from .llm_backend import (
    LLMBackend,
    LLMResponse,
    OpenAICompatibleBackend,
    ScriptedLLMBackend,
)
from .orchestrator import (
    TOOL_VERSION,
    AttemptRecord,
    Budget,
    Obligation,
    ObligationResult,
    Orchestrator,
    OrchestratorConfig,
    RunStore,
    assemble_theory,
    format_retry_diagnostics,
    tactic_fingerprint,
    write_provenance,
)
from .extraction import Premise
from .retrieval import PremiseIndex

__all__ = [
    "CheckReport",
    "Snippet",
    "check_proof",
    "load_snippet",
    "AttemptRecord",
    "Budget",
    "CheckResult",
    "FAILURE_CATEGORIES",
    "FailureCategory",
    "IsabelleBackend",
    "IsabelleServerBackend",
    "IsabelleServerPool",
    "LLMBackend",
    "LLMResponse",
    "MockIsabelleBackend",
    "Obligation",
    "ObligationResult",
    "OpenAICompatibleBackend",
    "Orchestrator",
    "OrchestratorConfig",
    "Premise",
    "PremiseIndex",
    "RunStore",
    "ScriptedLLMBackend",
    "TOOL_VERSION",
    "assemble_theory",
    "classify_failure",
    "default_ablation_configs",
    "format_markdown_report",
    "format_retry_diagnostics",
    "load_suite",
    "pass_at_k",
    "run_ablation_suite",
    "tactic_fingerprint",
    "write_provenance",
]
