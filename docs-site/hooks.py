"""MkDocs hooks for agentic-seL4 (standard-library Python only).

Maps each staged documentation page back to its real source file on GitHub so
the "Edit this page" button opens the authoritative file instead of a staged
copy in ``.docs-build/src/``.
"""

from __future__ import annotations

REPO_EDIT_BASE = "https://github.com/Joe-Heffer/agentic-seL4/edit/main/"

SPECIAL_EDIT_PATHS = {
    "index.md": "docs-site/index.md",
    "overview.md": "README.md",
    # Generated from project/plan.toml by scripts/progress.py.
    "docs/project/progress.md": "project/plan.toml",
}


def source_path_for_staged(src_uri: str) -> str:
    """Return the repository path corresponding to a staged MkDocs src_uri."""
    norm = src_uri.replace("\\", "/").lstrip("/")
    if norm in SPECIAL_EDIT_PATHS:
        return SPECIAL_EDIT_PATHS[norm]
    if norm.endswith("/index.md"):
        return norm[: -len("index.md")] + "README.md"
    return norm


def on_page_context(context, page, config, nav):  # noqa: ARG001
    """Rewrite ``page.edit_url`` to target the real repository source file."""
    orig_path = source_path_for_staged(page.file.src_uri)
    page.edit_url = f"{REPO_EDIT_BASE}{orig_path}"
    return context
