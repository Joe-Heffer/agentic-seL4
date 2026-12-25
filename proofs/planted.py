#!/usr/bin/env python3
"""Plant deliberate errors and confirm that something catches each one.

A proof or test suite that still passes with a broken definition does not
constrain that definition. ``planted_errors.toml`` lists the errors.

Usage:
    planted.py model               run the reference model's tests on each model error
    planted.py audit               run the static audit on each audit error
    planted.py prepare DIR         write one Isabelle session per theory error to DIR
    planted.py judge DIR LOG       check the build log of those sessions

``prepare`` and ``judge`` take ``--shard I/N`` to handle only the I-th of N parts
of the errors. Each part has its own unchanged baseline.

``scripts/isabelle.sh planted`` runs ``prepare``, the build and ``judge``.
"""

from __future__ import annotations

import argparse
import ast
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "proofs"))

from audit import _TOP_LEVEL_CMD_RE, CHECK_THEORY, audit  # noqa: E402
from prover.extraction import _LEMMA_KINDS, extract_premises, mask_source  # noqa: E402

REGISTER = ROOT / "proofs" / "planted_errors.toml"
THEORIES = ROOT / "proofs" / "theories"
MONITOR = Path("sandbox/model/agentic_model/monitor.py")
SESSION = "Agentic_seL4"
BASELINE = "baseline"
CHECK_STATEMENT = "check_statement"
# A broken proof can loop, so give up on a session well before the build job does.
SESSION_TIMEOUT_S = 600
_IMPORTS_RE = re.compile(r"\bimports\b(.*?)\bbegin\b", re.DOTALL)


class PlantError(ValueError):
    """The register does not match the sources."""


def load(register: Path = REGISTER) -> dict:
    data = tomllib.loads(register.read_text(encoding="utf-8"))
    ids = [e["id"] for kind in ("theory", "audit", "model") for e in data.get(kind, [])]
    if repeated := {i for i in ids if ids.count(i) > 1}:
        raise PlantError(f"repeated id: {', '.join(sorted(repeated))}")
    for entry_id in ids:
        if not re.fullmatch(r"[a-z][a-z0-9_]*", entry_id) or entry_id == BASELINE:
            raise PlantError(f"invalid id {entry_id!r}")
    return data


def edits_by_file(entry: dict) -> dict[str, list[dict]]:
    """The edits of a theory error. An edit may name a file other than the entry's."""
    found: dict[str, list[dict]] = {}
    for edit in entry.get("edit") or [entry]:
        found.setdefault(edit.get("file", entry["file"]), []).append(edit)
    return found


def plant(source: str, entry: dict, edits: list[dict] | None = None) -> str:
    for edit in edits or entry.get("edit") or [entry]:
        if (count := source.count(edit["find"])) != 1:
            raise PlantError(f"{entry['id']}: text to replace occurs {count} times, wanted 1: {edit['find']!r}")
        source = source.replace(edit["find"], edit["replace"])
    return source


def shard(data: dict, spec: str) -> dict:
    """The I-th of N parts of the errors that Isabelle builds, for ``spec`` "I/N".

    Errors are dealt out in turn, so that each part gets a similar mix.
    """
    match = re.fullmatch(r"([1-9]\d*)/([1-9]\d*)", spec)
    if not match or (index := int(match[1])) > (count := int(match[2])):
        raise PlantError(f"invalid shard {spec!r}: wanted I/N with 1 <= I <= N")
    built = [(kind, e) for kind in ("theory", "audit") for e in data.get(kind, [])]
    part = built[index - 1 :: count]
    if not part:
        raise PlantError(f"shard {spec} has no errors in it")
    return {kind: [e for k, e in part if k == kind] for kind in ("theory", "audit")}


# ---------------------------------------------------------------------------
# Isabelle
# ---------------------------------------------------------------------------


def theory_of(lemma: str, theories: Path) -> str | None:
    """The theory that states a lemma, if there is exactly one."""
    found = [
        path.stem
        for path in sorted(theories.glob("*.thy"))
        if any(
            p.name == lemma and p.kind in _LEMMA_KINDS
            for p in extract_premises(path.stem, path.read_text(encoding="utf-8"), path.stem)
        )
    ]
    return found[0] if len(found) == 1 else None


def _theory_imports(theory: str, theories: Path) -> set[str]:
    """Transitively imported project theories, including ``theory`` itself."""
    seen: set[str] = set()
    stack = [theory]
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        path = theories / f"{name}.thy"
        if not path.exists():
            continue
        seen.add(name)
        masked = mask_source(path.read_text(encoding="utf-8"))[0]
        if match := _IMPORTS_RE.search(masked):
            for imp in match.group(1).split():
                stem = imp.rsplit(".", 1)[-1]
                if stem not in seen and (theories / f"{stem}.thy").exists():
                    stack.append(stem)
    return seen


def target_theory(kind: str, entry: dict, theories: Path) -> str | None:
    """The single root theory needed to judge a planted error, if narrower than ROOT."""
    checks_exists = (theories / f"{CHECK_THEORY}.thy").exists()
    if kind == "theory":
        if entry["caught_by"] == CHECK_STATEMENT:
            return CHECK_THEORY if checks_exists else None
        return theory_of(entry["caught_by"], theories)
    if kind == "audit" and checks_exists:
        edited = {Path(f).stem for f in edits_by_file(entry)}
        if edited <= _theory_imports(CHECK_THEORY, theories):
            return CHECK_THEORY
    return None


def prepare(directory: Path, data: dict, theories: Path = THEORIES) -> None:
    root = (theories / "ROOT").read_text(encoding="utf-8")
    entries = [("theory", e) for e in data.get("theory", [])] + [("audit", e) for e in data.get("audit", [])]
    for kind, entry in [(None, None), *entries]:
        name = entry["id"] if entry else BASELINE
        target = directory / name
        target.mkdir(parents=True)
        for path in theories.glob("*.thy"):
            shutil.copy(path, target)
        for file, edits in edits_by_file(entry).items() if entry else ():
            path = target / file
            path.write_text(plant(path.read_text(encoding="utf-8"), entry, edits), encoding="utf-8")
        text, renamed = re.subn(rf"\bsession {SESSION}\b", f"session Planted_{name}", root)
        text, timed = re.subn(r"\btimeout = \d+", f"timeout = {SESSION_TIMEOUT_S}", text)
        if (renamed, timed) != (1, 1):
            raise PlantError("proofs/theories/ROOT no longer has the expected session and timeout")
        # Theories after the one that must catch the error cannot change the result.
        if entry and kind and (last := target_theory(kind, entry, theories)):
            text, trimmed = re.subn(r"(?<=\n  theories\n)(?:    \w+\n)+", f"    {last}\n", text)
            if trimmed != 1:
                raise PlantError("proofs/theories/ROOT no longer has one list of theories")
        (target / "ROOT").write_text(text, encoding="utf-8")
    names = [BASELINE, *(e["id"] for _, e in entries)]
    (directory / "ROOTS").write_text("\n".join(names) + "\n", encoding="utf-8")


def failed_lemmas(directory: Path, name: str, log: str) -> tuple[set[str], list[str]]:
    """Lemmas with an error in a session, and any errors that are not in a lemma.

    The ML checks in Agentic_Checks.thy fail whenever a lemma they cover does, so
    they count, as CHECK_STATEMENT, only if no lemma failed.
    """
    lemmas: set[str] = set()
    checks_failed = False
    elsewhere: list[str] = []
    errors = set(re.findall(rf"\(line (\d+) of \"[^\"]*/{name}/(\w+)\.thy\"\)", log))
    for line, theory in sorted((int(n), t) for n, t in errors):
        source = (directory / name / f"{theory}.thy").read_text(encoding="utf-8")
        masked = mask_source(source)[1]
        cmds = [m for m in _TOP_LEVEL_CMD_RE.finditer(masked) if masked.count("\n", 0, m.start()) < line]
        command = cmds[-1] if cmds else None
        if command is None:
            elsewhere.append(f"{theory}.thy:{line}")
            continue
        cmd_kind = command.group().strip()
        if cmd_kind == "ML" and theory == CHECK_THEORY:
            checks_failed = True
            continue
        before = [p for p in extract_premises(theory, source, theory) if p.line <= line]
        if cmd_kind in _LEMMA_KINDS and before and before[-1].kind in _LEMMA_KINDS:
            lemmas |= {p.name for p in before if p.line == before[-1].line}
        else:
            elsewhere.append(f"{theory}.thy:{line}")
    if checks_failed and not lemmas and not elsewhere:
        lemmas.add(CHECK_STATEMENT)
    return lemmas, sorted(elsewhere)


def judge(directory: Path, log: str, data: dict) -> list[str]:
    """The planted errors that were not caught as expected."""
    finished = set(re.findall(r"^Finished Planted_(\w+)", log, re.MULTILINE))
    failed = set(re.findall(r"^Planted_(\w+) FAILED", log, re.MULTILINE))
    if BASELINE not in finished:
        return ["the unchanged theories did not build, so the other results mean nothing"]
    problems = []
    for entry in data.get("theory", []):
        name, want = entry["id"], entry["caught_by"]
        if name in finished:
            problems.append(f"{name}: NOT CAUGHT: {entry['description']}")
            continue
        if name not in failed:
            problems.append(f"{name}: no result in the build log")
            continue
        lemmas, elsewhere = failed_lemmas(directory, name, log)
        if elsewhere:
            problems.append(f"{name}: broke something other than a proof, at {', '.join(elsewhere)}")
        elif want not in lemmas:
            problems.append(f"{name}: expected {want} to fail, but the failures were {sorted(lemmas) or 'none'}")
        else:
            print(f"ok   {name}: caught by {want}")
    for entry in data.get("audit", []):
        name = entry["id"]
        if name in finished:
            print(f"ok   {name}: accepted by Isabelle, so only the audit catches it")
        else:
            problems.append(f"{name}: Isabelle did not accept this, so it does not show that the audit is needed")
    return problems


# ---------------------------------------------------------------------------
# The static audit
# ---------------------------------------------------------------------------


def check_audit(data: dict, source: Path = ROOT) -> list[str]:
    """The errors that Isabelle accepts and the static audit does not catch."""
    plan = tomllib.loads((source / "project" / "plan.toml").read_text(encoding="utf-8"))
    problems = []
    for entry in [None, *data.get("audit", [])]:
        with tempfile.TemporaryDirectory(prefix="planted_") as tmp:
            root = Path(tmp)
            shutil.copytree(source / "proofs", root / "proofs", ignore=shutil.ignore_patterns("__pycache__"))
            for file, edits in edits_by_file(entry).items() if entry else ():
                path = root / "proofs" / "theories" / file
                path.write_text(plant(path.read_text(encoding="utf-8"), entry, edits), encoding="utf-8")
            result = audit(plan, root)
        if entry is None:
            if not result.ok:
                return ["the unchanged theories fail the audit, so the other results mean nothing"]
            continue
        name, want = entry["id"], entry["caught_by"]
        messages = [
            *result.errors,
            *(f"forbidden token {a.token!r} at {a.file}:{a.line}" for a in result.axioms),
        ]
        if result.ok:
            problems.append(f"{name}: NOT CAUGHT: {entry['description']}")
        elif not any(want in message for message in messages):
            problems.append(f"{name}: expected an error with {want!r}, but the errors were {messages}")
        else:
            print(f"ok   {name}: caught by the audit")
    return problems


# ---------------------------------------------------------------------------
# The reference model
# ---------------------------------------------------------------------------


def run_model_tests(source: str) -> tuple[bool, str]:
    """Run the unit tests and scenarios against a copy of the model."""
    with tempfile.TemporaryDirectory(prefix="planted_") as tmp:
        root = Path(tmp)
        for part in ("sandbox/model", "evaluation"):
            shutil.copytree(ROOT / part, root / part, ignore=shutil.ignore_patterns("__pycache__"))
        (root / MONITOR).write_text(source, encoding="utf-8")
        runs = [
            subprocess.run([sys.executable, *args], cwd=root, capture_output=True, text=True, timeout=120)
            for args in (
                ["-m", "unittest", "discover", "-s", "sandbox/model/tests"],
                ["evaluation/run_scenarios.py"],
            )
        ]
    return all(r.returncode == 0 for r in runs), "\n".join(r.stdout + r.stderr for r in runs)


def failed_checks(output: str) -> set[str]:
    """Unit tests and scenarios that failed."""
    return set(re.findall(r"^(?:FAIL|ERROR): (\w+)", output, re.MULTILINE)) | set(
        re.findall(r"^FAIL ([A-Z]+-\d+)", output, re.MULTILINE)
    )


def check_model(data: dict) -> list[str]:
    source = (ROOT / MONITOR).read_text(encoding="utf-8")
    ok, output = run_model_tests(source)
    if not ok:
        return [f"the unchanged model fails its tests, so the other results mean nothing:\n{output}"]
    entries = data.get("model", [])
    sources = [plant(source, e) for e in entries]
    for changed in sources:
        ast.parse(changed)
    problems = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        for entry, (passed, output) in zip(entries, pool.map(run_model_tests, sources)):
            name, want = entry["id"], entry["caught_by"]
            found = failed_checks(output)
            if passed:
                problems.append(f"{name}: NOT CAUGHT: {entry['description']}")
            elif want not in found:
                problems.append(f"{name}: expected {want} to fail, but the failures were {sorted(found)}")
            else:
                print(f"ok   {name}: caught by {want}")
    return problems


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="command", required=True)
    sub.add_parser("model")
    sub.add_parser("audit")
    p_prepare = sub.add_parser("prepare")
    p_prepare.add_argument("directory", type=Path)
    p_judge = sub.add_parser("judge")
    p_judge.add_argument("directory", type=Path)
    p_judge.add_argument("log", type=Path)
    for parser in (p_prepare, p_judge):
        parser.add_argument("--shard", metavar="I/N", help="handle only this part of the errors")
    args = ap.parse_args(argv)
    try:
        data = load()
        if getattr(args, "shard", None):
            data = shard(data, args.shard)
        if args.command == "prepare":
            prepare(args.directory, data)
            return 0
        if args.command == "judge":
            problems = judge(args.directory, args.log.read_text(encoding="utf-8", errors="replace"), data)
        elif args.command == "audit":
            problems = check_audit(data)
        else:
            problems = check_model(data)
    except (PlantError, SyntaxError) as e:
        problems = [str(e)]
    for problem in problems:
        print(f"error: {problem}", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
