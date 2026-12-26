#!/usr/bin/env python3
"""Stage, rewrite links, validate and build the MkDocs documentation site.

Keeps all existing Markdown files in place as the single source of truth for
GitHub browsing, markdownlint and ``make progress``. At build time this script
copies them into a git-ignored staging tree (``.docs-build/src/``), rewrites
relative links to either staged pages or canonical GitHub blob/tree URLs, and
optionally invokes ``mkdocs``.

Standard-library Python 3.11+ only.
"""

from __future__ import annotations

import argparse
import os
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile
import unicodedata
from pathlib import Path
from typing import Mapping
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parent.parent
REPO_URL = "https://github.com/Joe-Heffer/agentic-seL4"
DEFAULT_BRANCH = "main"
DEFAULT_STAGE_DIR = ROOT / ".docs-build" / "src"
DEFAULT_SITE_DIR = ROOT / "site"
MKDOCS_CONFIG = ROOT / "mkdocs.yml"
SITE_ASSETS_ROOT = ROOT / "docs-site"

# Repository source path (POSIX) -> staged path inside docs_dir (POSIX).
DOC_SOURCES: dict[str, str] = {
    "docs-site/index.md": "index.md",
    "README.md": "overview.md",
    "docs/README.md": "docs/index.md",
    "docs/getting-started.md": "docs/getting-started.md",
    "docs/concepts.md": "docs/concepts.md",
    "docs/capabilities-and-cdt.md": "docs/capabilities-and-cdt.md",
    "docs/running-sel4.md": "docs/running-sel4.md",
    "docs/related-work.md": "docs/related-work.md",
    "docs/resources.md": "docs/resources.md",
    "docs/spec/README.md": "docs/spec/index.md",
    "docs/spec/sandbox.md": "docs/spec/sandbox.md",
    "docs/spec/proofs.md": "docs/spec/proofs.md",
    "docs/proposals/agent-hosting.md": "docs/proposals/agent-hosting.md",
    "docs/proposals/holdout-protocol.md": "docs/proposals/holdout-protocol.md",
    "docs/proposals/performance-hardware.md": "docs/proposals/performance-hardware.md",
    "docs/proposals/kernel-design.md": "docs/proposals/kernel-design.md",
    "docs/proposals/red-teaming.md": "docs/proposals/red-teaming.md",
    "experiments/kernel-questions/README.md": "experiments/kernel-questions/index.md",
    "docs/project/README.md": "docs/project/index.md",
    "docs/project/objectives.md": "docs/project/objectives.md",
    "docs/project/metrics.md": "docs/project/metrics.md",
    "docs/project/progress.md": "docs/project/progress.md",
    "sandbox/README.md": "sandbox/index.md",
    "evaluation/README.md": "evaluation/index.md",
    "evaluation/baselines/README.md": "evaluation/baselines/index.md",
    "community/README.md": "community/index.md",
    "tutorials/README.md": "tutorials/index.md",
    "videos/README.md": "videos/index.md",
    "proofs/README.md": "proofs/index.md",
    "proofs/prover/README.md": "proofs/prover/index.md",
    "proofs/provenance/README.md": "proofs/provenance/index.md",
    "proofs/docker/README.md": "proofs/docker/index.md",
    "proofs/theories/skeleton/README.md": "proofs/theories/skeleton/index.md",
    "proofs/refinement/README.md": "proofs/refinement/index.md",
    "hpc/README.md": "hpc/index.md",
    "hpc/stanage/README.md": "hpc/stanage/index.md",
    "agentlog/README.md": "agentlog/index.md",
    "benchmarks/README.md": "benchmarks/index.md",
}

IGNORED_DIRS = {"workspace", ".docs-build", "build", "site", ".git", ".claude", ".github", "__pycache__"}

_FENCE_OPEN_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
_HEADING_RE = re.compile(r"^ {0,3}#{1,6}[ \t]+(.+?)(?:[ \t]+#+[ \t]*)?$")
_ATTR_ID_RE = re.compile(r"\{#([A-Za-z0-9_.:-]+)\}\s*$")
# Matches inline Markdown links (not preceded by '!'), supporting <url> and optional title.
_LINK_PATTERN = (
    r"(?<!!)\[(?P<label>(?:\\.|[^\]\\])+?)\]"
    r"\((?P<ws1>\s*)(?:<(?P<angle>[^>]+)>|(?P<bare>[^\s)]+))(?P<rest>(?:\s+(?:\"[^\"]*\"|'[^']*'|\([^)]*\)))?\s*)\)"
)
_INLINE_CODE_PATTERN = r"(?P<code_ticks>`+)(?!`)(?P<code_body>.+?)(?<!`)(?P=code_ticks)(?!`)"
# Scanning both in one pass ensures:
#   * `[not a link](x.md)` matches the code span first and is skipped;
#   * [`label`](x.md) matches the link first (starting at '[') and is rewritten.
_INLINE_TOKEN_RE = re.compile(f"{_INLINE_CODE_PATTERN}|{_LINK_PATTERN}")
_EXTERNAL_SCHEMES = ("http://", "https://", "mailto:", "tel:")
_NAV_MD_RE = re.compile(r":\s*([A-Za-z0-9_./-]+\.md)\s*$")
_PLAIN_NAV_MD_RE = re.compile(r"^\s*-\s+([A-Za-z0-9_./-]+\.md)\s*$")


class DocsBuildError(Exception):
    """Raised when staging or validation fails."""


def _strip_inline_markdown(text: str) -> str:
    """Strip common inline Markdown syntax before slugifying a heading."""
    # Links: [text](url) -> text
    text = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", text)
    # Inline code: `code` -> code
    text = re.sub(r"`+([^`]+)`+", r"\1", text)
    # HTML tags
    text = re.sub(r"<[^>]+>", "", text)
    # Emphasis markers
    text = re.sub(r"(\*\*|__|\*|_)", "", text)
    return text.strip()


def slugify_heading(text: str) -> str:
    """Generate a URL slug matching GitHub and Python-Markdown toc headings."""
    cleaned = _strip_inline_markdown(text)
    cleaned = unicodedata.normalize("NFKD", cleaned)
    cleaned = "".join(ch for ch in cleaned if not unicodedata.combining(ch))
    cleaned = cleaned.lower()
    # Keep word chars, spaces and hyphens (matching Python-Markdown default slugify).
    cleaned = re.sub(r"[^\w\s-]", "", cleaned)
    cleaned = re.sub(r"[-\s]+", "-", cleaned).strip("-")
    return cleaned


def extract_headings(markdown: str) -> set[str]:
    """Return the set of heading anchor slugs present in a Markdown document."""
    slugs: set[str] = set()
    counts: dict[str, int] = {}
    fence_char: str | None = None
    fence_len = 0

    for line in markdown.splitlines():
        if fence_char is not None:
            stripped = line.lstrip(" ")
            if (
                len(line) - len(stripped) <= 3
                and stripped.startswith(fence_char * fence_len)
                and stripped.strip(fence_char).strip() == ""
            ):
                fence_char = None
                fence_len = 0
            continue

        m_fence = _FENCE_OPEN_RE.match(line)
        if m_fence:
            marker = m_fence.group(1)
            info = m_fence.group(2)
            # Backtick info strings cannot contain backticks (CommonMark).
            if marker[0] != "`" or "`" not in info:
                fence_char = marker[0]
                fence_len = len(marker)
                continue

        m_head = _HEADING_RE.match(line)
        if not m_head:
            continue

        raw = m_head.group(1).strip()
        m_attr = _ATTR_ID_RE.search(raw)
        if m_attr:
            slug = m_attr.group(1)
            slugs.add(slug)
            continue

        base = slugify_heading(raw)
        if not base:
            continue
        seen = counts.get(base, 0)
        counts[base] = seen + 1
        if seen == 0:
            slugs.add(base)
        else:
            # Support both Python-Markdown (_N) and GitHub (-N) duplicate suffixes.
            slugs.add(f"{base}_{seen}")
            slugs.add(f"{base}-{seen}")

    return slugs


def _split_target(raw_target: str) -> tuple[str, str]:
    """Split a link target into (path_part, fragment_including_hash)."""
    if "#" in raw_target:
        path_part, frag = raw_target.split("#", 1)
        return path_part, f"#{frag}"
    return raw_target, ""


def _resolve_repo_path(base_dir: str, rel_path: str) -> str:
    """Resolve a POSIX relative path against a repository-relative base_dir."""
    joined = posixpath.join(base_dir, rel_path) if base_dir else rel_path
    return posixpath.normpath(joined)


def _rewrite_link_target(
    raw_target: str,
    *,
    src_repo_path: str,
    staged_path: str,
    root: Path,
    doc_sources: Mapping[str, str],
    repo_url: str,
    branch: str,
    errors: list[str],
    anchor_checks: list[tuple[str, str, str]],
) -> str:
    """Rewrite one non-code Markdown link target and record validation info."""
    if raw_target.startswith(_EXTERNAL_SCHEMES):
        return raw_target

    path_part, fragment = _split_target(raw_target)
    if not path_part:
        if fragment:
            anchor_checks.append((src_repo_path, staged_path, fragment[1:]))
        return raw_target

    decoded_path = unquote(path_part)
    # Absolute site paths or query-only targets are left alone unless invalid.
    if decoded_path.startswith("/"):
        errors.append(f"{src_repo_path}: unexpected absolute link {raw_target!r}")
        return raw_target

    staged_dir = posixpath.dirname(staged_path)

    # docs-site/index.md authors links directly in staged-site coordinates.
    if src_repo_path == "docs-site/index.md":
        target_staged = _resolve_repo_path(staged_dir, decoded_path)
        valid_staged = set(doc_sources.values())
        if target_staged in valid_staged:
            if fragment:
                anchor_checks.append((src_repo_path, target_staged, fragment[1:]))
            return raw_target
        errors.append(f"{src_repo_path}: broken staged link {raw_target!r} (resolved {target_staged!r})")
        return raw_target

    src_dir = posixpath.dirname(src_repo_path)
    resolved = _resolve_repo_path(src_dir, decoded_path)
    if resolved == "..":
        errors.append(f"{src_repo_path}: link escapes repository root: {raw_target!r}")
        return raw_target
    if resolved.startswith("../"):
        errors.append(f"{src_repo_path}: link escapes repository root: {raw_target!r}")
        return raw_target
    if resolved == ".":
        resolved = ""

    # 1. Direct match to a staged Markdown document.
    if resolved in doc_sources:
        target_staged = doc_sources[resolved]
        rel = posixpath.relpath(target_staged, staged_dir or ".")
        if fragment:
            anchor_checks.append((src_repo_path, target_staged, fragment[1:]))
        return f"{rel}{fragment}"

    # 2. Match to a directory whose README.md is staged.
    readme_candidate = posixpath.join(resolved, "README.md") if resolved else "README.md"
    if readme_candidate in doc_sources:
        target_staged = doc_sources[readme_candidate]
        rel = posixpath.relpath(target_staged, staged_dir or ".")
        if fragment:
            anchor_checks.append((src_repo_path, target_staged, fragment[1:]))
        return f"{rel}{fragment}"

    # 3. Match to a non-doc file or directory in the repository -> GitHub URL.
    fs_target = root / resolved if resolved else root
    if fs_target.is_file():
        return f"{repo_url}/blob/{branch}/{resolved}{fragment}"
    if fs_target.is_dir():
        return f"{repo_url}/tree/{branch}/{resolved}{fragment}" if resolved else f"{repo_url}/tree/{branch}{fragment}"

    errors.append(f"{src_repo_path}: broken link {raw_target!r} (resolved {resolved!r})")
    return raw_target


def _rewrite_line(
    line: str,
    *,
    src_repo_path: str,
    staged_path: str,
    root: Path,
    doc_sources: Mapping[str, str],
    repo_url: str,
    branch: str,
    errors: list[str],
    anchor_checks: list[tuple[str, str, str]],
) -> str:
    """Rewrite links in a single non-fenced line while skipping inline code spans."""
    def replace(match: re.Match[str]) -> str:
        if match.group("code_ticks") is not None:
            return match.group(0)
        raw_target = match.group("angle") if match.group("angle") is not None else match.group("bare")
        new_target = _rewrite_link_target(
            raw_target,
            src_repo_path=src_repo_path,
            staged_path=staged_path,
            root=root,
            doc_sources=doc_sources,
            repo_url=repo_url,
            branch=branch,
            errors=errors,
            anchor_checks=anchor_checks,
        )
        formatted = f"<{new_target}>" if match.group("angle") is not None else new_target
        return f"[{match.group('label')}]({match.group('ws1')}{formatted}{match.group('rest')})"

    return _INLINE_TOKEN_RE.sub(replace, line)


def rewrite_markdown(
    content: str,
    *,
    src_repo_path: str,
    staged_path: str,
    root: Path = ROOT,
    doc_sources: Mapping[str, str] = DOC_SOURCES,
    repo_url: str = REPO_URL,
    branch: str = DEFAULT_BRANCH,
) -> tuple[str, list[str], list[tuple[str, str, str]]]:
    """Rewrite relative links in Markdown content.

    Returns ``(rewritten_content, errors, anchor_checks)``. Each entry in
    ``anchor_checks`` is ``(source_repo_path, target_staged_path, anchor_slug)``.
    """
    errors: list[str] = []
    anchor_checks: list[tuple[str, str, str]] = []
    out_lines: list[str] = []
    fence_char: str | None = None
    fence_len = 0
    in_mermaid = False

    for line in content.splitlines(keepends=True):
        bare_line = line.rstrip("\r\n")
        if fence_char is not None:
            stripped = bare_line.lstrip(" ")
            if (
                len(bare_line) - len(stripped) <= 3
                and stripped.startswith(fence_char * fence_len)
                and stripped.strip(fence_char).strip() == ""
            ):
                fence_char = None
                fence_len = 0
                in_mermaid = False
                out_lines.append(line)
            else:
                # MkDocs HTML-escapes fenced Mermaid source once; decoding &amp;
                # stops double-escaping and avoids ';' breaking sequenceDiagrams.
                out_lines.append(line.replace("&amp;", "&") if in_mermaid else line)
            continue

        m_fence = _FENCE_OPEN_RE.match(bare_line)
        if m_fence:
            marker = m_fence.group(1)
            info = m_fence.group(2)
            if marker[0] != "`" or "`" not in info:
                fence_char = marker[0]
                fence_len = len(marker)
                in_mermaid = info.strip().split(" ", 1)[0].lower() == "mermaid"
                out_lines.append(line)
                continue

        out_lines.append(
            _rewrite_line(
                line,
                src_repo_path=src_repo_path,
                staged_path=staged_path,
                root=root,
                doc_sources=doc_sources,
                repo_url=repo_url,
                branch=branch,
                errors=errors,
                anchor_checks=anchor_checks,
            )
        )

    return "".join(out_lines), errors, anchor_checks


def discover_undocumented_markdown(
    root: Path = ROOT,
    doc_sources: Mapping[str, str] = DOC_SOURCES,
) -> list[str]:
    """Find docs/**/*.md or **/README.md files omitted from DOC_SOURCES."""
    missing: list[str] = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in IGNORED_DIRS)
        rel_dir = Path(dirpath).relative_to(root).as_posix()
        for name in sorted(filenames):
            if not name.endswith(".md"):
                continue
            rel = name if rel_dir == "." else f"{rel_dir}/{name}"
            in_docs = rel.startswith("docs/")
            is_readme = name == "README.md"
            if (in_docs or is_readme) and rel not in doc_sources:
                missing.append(rel)
    return missing


def extract_nav_pages(config_path: Path = MKDOCS_CONFIG) -> list[str]:
    """Extract all .md targets listed under ``nav:`` in mkdocs.yml."""
    pages: list[str] = []
    in_nav = False
    for raw_line in config_path.read_text(encoding="utf-8").splitlines():
        stripped = raw_line.split("#", 1)[0].rstrip()
        if not stripped:
            continue
        if not raw_line.startswith((" ", "\t")):
            in_nav = stripped == "nav:"
            continue
        if not in_nav:
            continue
        m_plain = _PLAIN_NAV_MD_RE.match(stripped)
        if m_plain:
            pages.append(m_plain.group(1))
            continue
        m_kv = _NAV_MD_RE.search(stripped)
        if m_kv:
            pages.append(m_kv.group(1))
    return pages


def check_nav_coverage(
    config_path: Path = MKDOCS_CONFIG,
    doc_sources: Mapping[str, str] = DOC_SOURCES,
) -> list[str]:
    """Verify every staged page is in mkdocs.yml nav: and vice versa."""
    errors: list[str] = []
    if not config_path.is_file():
        return [f"missing MkDocs configuration: {config_path}"]
    nav_pages = set(extract_nav_pages(config_path))
    staged_pages = set(doc_sources.values())
    for missing in sorted(staged_pages - nav_pages):
        errors.append(f"staged page missing from mkdocs.yml nav: {missing}")
    for extra in sorted(nav_pages - staged_pages):
        errors.append(f"mkdocs.yml nav references unstaged page: {extra}")
    return errors


def stage_docs(
    out_dir: Path = DEFAULT_STAGE_DIR,
    *,
    root: Path = ROOT,
    doc_sources: Mapping[str, str] = DOC_SOURCES,
    assets_root: Path = SITE_ASSETS_ROOT,
    repo_url: str = REPO_URL,
    branch: str = DEFAULT_BRANCH,
) -> tuple[list[str], dict[str, set[str]], list[tuple[str, str, str]]]:
    """Stage rewritten Markdown files and static site assets into ``out_dir``."""
    errors: list[str] = []
    headings_by_staged: dict[str, set[str]] = {}
    anchor_checks: list[tuple[str, str, str]] = []

    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    for src_rel, staged_rel in sorted(doc_sources.items()):
        src_file = root / src_rel
        if not src_file.is_file():
            errors.append(f"missing documentation source: {src_rel}")
            continue
        raw = src_file.read_text(encoding="utf-8")
        rewritten, file_errors, file_anchors = rewrite_markdown(
            raw,
            src_repo_path=src_rel,
            staged_path=staged_rel,
            root=root,
            doc_sources=doc_sources,
            repo_url=repo_url,
            branch=branch,
        )
        errors.extend(file_errors)
        anchor_checks.extend(file_anchors)
        headings_by_staged[staged_rel] = extract_headings(rewritten)

        dest = out_dir / staged_rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(rewritten, encoding="utf-8")

    # Copy static assets (logo, favicon, stylesheets).
    for subdir in ("assets", "stylesheets"):
        src_sub = assets_root / subdir
        if src_sub.is_dir():
            shutil.copytree(src_sub, out_dir / subdir)

    return errors, headings_by_staged, anchor_checks


def validate_docs(
    *,
    root: Path = ROOT,
    doc_sources: Mapping[str, str] = DOC_SOURCES,
    config_path: Path = MKDOCS_CONFIG,
    assets_root: Path = SITE_ASSETS_ROOT,
) -> list[str]:
    """Run all stdlib-only documentation checks."""
    with tempfile.TemporaryDirectory(prefix="agentic-docs-check-") as tmp:
        errors, headings, anchor_checks = stage_docs(
            Path(tmp) / "src",
            root=root,
            doc_sources=doc_sources,
            assets_root=assets_root,
        )

    for src_rel, target_staged, anchor in anchor_checks:
        target_headings = headings.get(target_staged)
        if target_headings is None:
            continue  # Already reported as missing/broken.
        if anchor not in target_headings:
            errors.append(f"{src_rel}: broken anchor #{anchor} in {target_staged}")

    for omitted in discover_undocumented_markdown(root=root, doc_sources=doc_sources):
        errors.append(f"undocumented Markdown file omitted from DOC_SOURCES: {omitted}")

    errors.extend(check_nav_coverage(config_path=config_path, doc_sources=doc_sources))
    return errors


def _run_mkdocs(args: list[str]) -> int:
    mkdocs_bin = shutil.which("mkdocs")
    if mkdocs_bin is None:
        print("error: mkdocs not found; install with: pip install -r docs-site/requirements.txt", file=sys.stderr)
        return 1
    return subprocess.call([mkdocs_bin, *args], cwd=ROOT)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build and validate the agentic-seL4 documentation site.")
    sub = parser.add_subparsers(dest="command", required=True)

    p_stage = sub.add_parser("stage", help="Stage rewritten Markdown and assets for MkDocs.")
    p_stage.add_argument("--out", type=Path, default=DEFAULT_STAGE_DIR, help="Staging directory.")

    sub.add_parser("check", help="Validate sources, links, anchors and mkdocs.yml nav coverage.")

    p_build = sub.add_parser("build", help="Validate, stage and build the MkDocs site.")
    p_build.add_argument("--strict", action="store_true", help="Pass --strict to mkdocs build.")
    p_build.add_argument("--site-dir", type=Path, default=DEFAULT_SITE_DIR, help="Output directory.")

    p_serve = sub.add_parser("serve", help="Stage and run the local MkDocs live-reload server.")
    p_serve.add_argument("--dev-addr", help="Address and port for mkdocs serve (e.g. 127.0.0.1:8000).")

    args = parser.parse_args(argv)

    if args.command == "stage":
        errors, _, _ = stage_docs(args.out)
        if errors:
            for err in errors:
                print(f"error: {err}", file=sys.stderr)
            return 1
        print(f"Staged {len(DOC_SOURCES)} documentation pages in {args.out}")
        return 0

    if args.command == "check":
        errors = validate_docs()
        if errors:
            for err in errors:
                print(f"error: {err}", file=sys.stderr)
            print(f"{len(errors)} documentation check error(s)", file=sys.stderr)
            return 1
        print(f"Documentation check passed ({len(DOC_SOURCES)} pages, links, anchors and nav verified)")
        return 0

    if args.command == "build":
        errors = validate_docs()
        if errors:
            for err in errors:
                print(f"error: {err}", file=sys.stderr)
            return 1
        stage_errors, _, _ = stage_docs(DEFAULT_STAGE_DIR)
        if stage_errors:
            for err in stage_errors:
                print(f"error: {err}", file=sys.stderr)
            return 1
        mkdocs_args = ["build", "-f", str(MKDOCS_CONFIG), "-d", str(args.site_dir)]
        if args.strict:
            mkdocs_args.append("--strict")
        return _run_mkdocs(mkdocs_args)

    if args.command == "serve":
        errors, _, _ = stage_docs(DEFAULT_STAGE_DIR)
        if errors:
            for err in errors:
                print(f"error: {err}", file=sys.stderr)
            return 1
        mkdocs_args = ["serve", "-f", str(MKDOCS_CONFIG)]
        if args.dev_addr:
            mkdocs_args.extend(["-a", args.dev_addr])
        return _run_mkdocs(mkdocs_args)

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
