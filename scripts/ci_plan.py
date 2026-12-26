#!/usr/bin/env python3
"""Decide which parts of CI a change needs (.github/workflows/ci.yml).

Prints one ``name=true`` or ``name=false`` line for each part, for GITHUB_OUTPUT.

* A pull request runs the parts whose files it changes.
* A push to main does the same, unless the pull request it came from passed CI with
  exactly these files. Then only the Isabelle build runs, and only if a theory changed,
  because pull requests can restore a saved heap only from main.
* Nightly and manual runs do everything, except that nightly runs leave out the
  citation check, which depends on other sites.

When it cannot tell what changed, it runs everything.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GATE = "ci-ok"

# As in a workflow's `paths`: the last pattern that matches a file decides, and "!" excludes.
PATTERNS: dict[str, list[str]] = {
    "isabelle": [
        "proofs/theories/**",
        "proofs/audit.py",
        "proofs/ml_guard.py",
        "proofs/planted.py",
        "proofs/planted_errors.toml",
        "proofs/prover/**",
        "proofs/statements.py",
        "proofs/statements/**",
        "proofs/crosscheck_*",
        "proofs/crosscheck_cases/**",
        "evaluation/**",
        "sandbox/model/**",
        "proofs/docker/**",
        "project/plan.toml",
        "scripts/isabelle.sh",
        ".github/workflows/isabelle.yml",
        "!**/*.md",
    ],
    # The slowest jobs. Nothing else can change their result.
    "planted": [
        "proofs/theories/*.thy",
        "proofs/theories/ROOT",
        "proofs/audit.py",
        "proofs/ml_guard.py",
        "proofs/planted.py",
        "proofs/planted_errors.toml",
        "proofs/prover/**/*.py",
        "scripts/isabelle.sh",
        ".github/workflows/isabelle.yml",
    ],
    # The C code that Agentic_C_Monitor.thy reads, and what those proofs build on.
    "refinement": [
        "proofs/refinement/**",
        "proofs/theories/*.thy",
        "proofs/theories/ROOT",
        "sandbox/monitor/src/core.c",
        "sandbox/monitor/include/agentic/core.h",
        "sandbox/monitor/include/agentic/monitor.h",
        "sandbox/monitor/include/agentic/platform.h",
        "proofs/docker/Dockerfile",
        "scripts/isabelle.sh",
        "scripts/fetch-proof-sources.sh",
        ".github/workflows/refinement.yml",
        "!**/*.md",
    ],
    "sel4": [
        "scripts/sel4.sh",
        "scripts/check_run.py",
        "sel4/**",
        "sandbox/**",
        "evaluation/*.py",
        "evaluation/scenarios/**",
        "evaluation/sel4/**",
        "evaluation/results/**",
        ".github/workflows/sel4-smoke.yml",
        "!sandbox/model/**",
        "!sandbox/tests/**",
        "!**/*.md",
    ],
    "docs": [
        "README.md",
        "docs/**",
        "docs-site/**",
        "mkdocs.yml",
        "scripts/build_docs.py",
        "sandbox/README.md",
        "evaluation/**/README.md",
        "tutorials/README.md",
        "proofs/**/README.md",
        "hpc/**/README.md",
        "agentlog/README.md",
        "benchmarks/README.md",
        "experiments/**/README.md",
        "videos/README.md",
        "scripts/fetch-videos.sh",
        ".github/workflows/docs.yml",
        ".github/workflows/pages.yml",
    ],
    "citations": [
        "docs/related-work.md",
        "docs/references.bib",
        "scripts/citations.py",
        ".github/workflows/citations.yml",
    ],
    "lint": ["**"],
}
# A change to the plan itself is tested on everything.
EVERYTHING = {".github/workflows/ci.yml", "scripts/ci_plan.py"}
THEORIES = ["proofs/theories/**/*.thy", "proofs/theories/**/ROOT"]


def _regex(pattern: str) -> re.Pattern[str]:
    out = ""
    for part in re.split(r"(\*\*/|\*\*|\*)", pattern):
        out += {"**/": "(?:.*/)?", "**": ".*", "*": "[^/]*"}.get(part, re.escape(part))
    return re.compile(out)


def matches(path: str, patterns: list[str]) -> bool:
    found = False
    for pattern in patterns:
        if _regex(pattern.removeprefix("!")).fullmatch(path):
            found = not pattern.startswith("!")
    return found


def plan(files: list[str] | None, proven: bool = False) -> dict[str, bool]:
    """The parts to run for the changed files, or for an unknown change if None."""
    if proven and files is not None:
        rebuild = any(matches(f, THEORIES) for f in files)
        return {name: name == "isabelle" and rebuild for name in PATTERNS}
    if files is None or EVERYTHING & set(files):
        return dict.fromkeys(PATTERNS, True)
    return {name: any(matches(f, patterns) for f in files) for name, patterns in PATTERNS.items()}


def _run(*args: str) -> str:
    return subprocess.run(args, cwd=ROOT, capture_output=True, text=True, check=True, timeout=60).stdout.strip()


def changed(base: str) -> list[str] | None:
    try:
        # Without renames, so that a file's old path counts too.
        return _run("git", "diff", "--name-only", "--no-renames", "-z", base, "HEAD").rstrip("\0").split("\0")
    except subprocess.SubprocessError as err:
        print(f"cannot compare with {base!r}, so running everything: {err}", file=sys.stderr)
        return None


def is_proven(repo: str, before: str) -> bool:
    """Whether HEAD is one merged pull request that passed CI with these exact files."""
    try:
        head = _run("git", "rev-parse", "HEAD")
        if _run("git", "rev-parse", "HEAD^1") != before:
            return False
        for pull in json.loads(_run("gh", "api", f"repos/{repo}/commits/{head}/pulls")):
            if pull["merge_commit_sha"] != head or not pull["merged_at"]:
                continue
            tested = pull["head"]["sha"]
            _run("git", "fetch", "--quiet", "origin", tested)
            if _run("git", "rev-parse", f"{tested}^{{tree}}") != _run("git", "rev-parse", "HEAD^{tree}"):
                return False
            runs = json.loads(_run("gh", "api", f"repos/{repo}/commits/{tested}/check-runs?check_name={GATE}"))
            results = [r["conclusion"] for r in runs["check_runs"] if r["app"]["slug"] == "github-actions"]
            return bool(results) and all(r == "success" for r in results)
    except (subprocess.SubprocessError, OSError, ValueError, KeyError, TypeError) as err:
        print(f"cannot tell whether this was tested already, so testing it: {err}", file=sys.stderr)
    return False


def main() -> int:
    event = os.environ["EVENT_NAME"]
    if event == "pull_request":
        # HEAD is GitHub's merge of the pull request into its base.
        result = plan(changed("HEAD^1"))
    elif event == "push":
        before = os.environ["BEFORE"]
        result = plan(changed(before), is_proven(os.environ["GITHUB_REPOSITORY"], before))
    else:
        result = plan(None)
        result["citations"] = event != "schedule"
    for name, wanted in result.items():
        print(f"{name}={str(wanted).lower()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
