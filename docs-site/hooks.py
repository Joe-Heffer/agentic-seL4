"""MkDocs hooks for agentic-seL4 (standard-library Python only).

Maps each staged documentation page back to its real source file on GitHub so
the "Edit this page" button opens the authoritative file instead of a staged
copy in ``.docs-build/src/``.

Also puts video players into the primer videos page. GitHub does not show
``<video>`` elements, so ``videos/README.md`` has a marker instead.
"""

from __future__ import annotations

import html
import re
from pathlib import Path

VIDEO_DIR = Path(__file__).resolve().parent / "assets" / "videos"
# What is between these comments is the link that readers on GitHub see instead.
PLAYERS_MARKER = re.compile(r"<!-- players -->.*?<!-- /players -->", re.DOTALL)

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


def captions(vtt: str) -> list[str]:
    """Return the text of each cue in a WebVTT file."""
    return [" ".join(cue.splitlines()[1:]) for cue in vtt.strip().split("\n\n")[1:]]


def video_players(directory: Path = VIDEO_DIR) -> str:
    """Return a player, with captions and a transcript, for each part."""
    blocks = []
    for vtt in sorted(directory.glob("*.vtt")):
        number = vtt.stem.split("-")[0]
        # Each part opens with "Part one." and then its title.
        _, title, *rest = (html.escape(text) for text in captions(vtt.read_text(encoding="utf-8")))
        title = title.rstrip(".")
        name = f"../assets/videos/{vtt.stem}"
        blocks.append(
            f'<figure class="agentic-primer">\n'
            f'<video controls playsinline preload="none" poster="{name}.jpg" aria-label="Part {number}: {title}">\n'
            f'<source src="{name}.mp4" type="video/mp4">\n'
            f'<track kind="captions" src="{name}.vtt" srclang="en-GB" label="English" default>\n'
            f"</video>\n"
            f"<figcaption>Part {number}: {title}</figcaption>\n"
            f"<details><summary>Transcript</summary><p>{' '.join(rest)}</p></details>\n"
            f"</figure>"
        )
    return '<div class="agentic-primers">\n' + "\n".join(blocks) + "\n</div>"


def on_page_markdown(markdown, page, config, files):  # noqa: ARG001
    """Replace the marker in the primer videos page with the players."""
    if page.file.src_uri != "videos/index.md":
        return markdown
    markdown, found = PLAYERS_MARKER.subn(lambda _: video_players(), markdown)
    if found != 1:
        raise ValueError("videos/README.md needs one pair of players comments")
    return markdown


def on_page_context(context, page, config, nav):  # noqa: ARG001
    """Rewrite ``page.edit_url`` to target the real repository source file."""
    orig_path = source_path_for_staged(page.file.src_uri)
    page.edit_url = f"{REPO_EDIT_BASE}{orig_path}"
    return context
