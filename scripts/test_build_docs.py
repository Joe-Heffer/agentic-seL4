"""Unit tests for scripts/build_docs.py (standard library only)."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import build_docs  # noqa: E402

sys.path.insert(0, str(SCRIPTS_DIR.parent / "docs-site"))
import hooks  # noqa: E402


class TestRewriteMarkdown(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / "docs" / "spec").mkdir(parents=True)
        (self.root / "sandbox" / "monitor").mkdir(parents=True)
        (self.root / "project").mkdir(parents=True)
        (self.root / "project" / "plan.toml").write_text("x = 1\n", encoding="utf-8")
        (self.root / "docs" / "concepts.md").write_text("# Concepts\n", encoding="utf-8")
        (self.root / "docs" / "spec" / "sandbox.md").write_text("# Sandbox\n\n## Platform (C1)\n", encoding="utf-8")
        (self.root / "sandbox" / "README.md").write_text("# Sandbox dir\n", encoding="utf-8")
        (self.root / "README.md").write_text("# Root\n", encoding="utf-8")

        self.doc_sources = {
            "README.md": "overview.md",
            "docs/concepts.md": "docs/concepts.md",
            "docs/spec/sandbox.md": "docs/spec/sandbox.md",
            "sandbox/README.md": "sandbox/index.md",
        }

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def test_rewrites_docs_dir_and_repo_links(self) -> None:
        md = (
            "See [concepts](concepts.md), "
            "[platform](spec/sandbox.md#platform-c1), "
            "[sandbox dir](../sandbox/), "
            "[plan](../project/plan.toml), "
            "[monitor](../sandbox/monitor), "
            "and [external](https://example.com/a.md).\n"
        )
        rewritten, errors, anchors = build_docs.rewrite_markdown(
            md,
            src_repo_path="docs/concepts.md",
            staged_path="docs/concepts.md",
            root=self.root,
            doc_sources=self.doc_sources,
        )
        self.assertEqual(errors, [])
        self.assertIn("[concepts](concepts.md)", rewritten)
        self.assertIn("[platform](spec/sandbox.md#platform-c1)", rewritten)
        self.assertIn("[sandbox dir](../sandbox/index.md)", rewritten)
        self.assertIn(f"[plan]({build_docs.REPO_URL}/blob/main/project/plan.toml)", rewritten)
        self.assertIn(f"[monitor]({build_docs.REPO_URL}/tree/main/sandbox/monitor)", rewritten)
        self.assertIn("[external](https://example.com/a.md)", rewritten)
        self.assertEqual(anchors, [("docs/concepts.md", "docs/spec/sandbox.md", "platform-c1")])

    def test_rewrites_links_with_backticks_in_label(self) -> None:
        md = "See [`sandbox/`](../sandbox/README.md) and [`plan.toml`](../project/plan.toml).\n"
        rewritten, errors, anchors = build_docs.rewrite_markdown(
            md,
            src_repo_path="docs/concepts.md",
            staged_path="docs/concepts.md",
            root=self.root,
            doc_sources=self.doc_sources,
        )
        self.assertEqual(errors, [])
        self.assertEqual(anchors, [])
        self.assertIn("[`sandbox/`](../sandbox/index.md)", rewritten)
        self.assertIn(f"[`plan.toml`]({build_docs.REPO_URL}/blob/main/project/plan.toml)", rewritten)

    def test_skips_fenced_code_and_inline_code(self) -> None:
        md = (
            "Inline `[not a link](missing.md)` stays untouched.\n\n"
            "```markdown\n"
            "[also not a link](missing.md)\n"
            "```\n\n"
            "~~~\n"
            "[tilde fence](still-missing.md)\n"
            "~~~\n"
        )
        rewritten, errors, anchors = build_docs.rewrite_markdown(
            md,
            src_repo_path="docs/concepts.md",
            staged_path="docs/concepts.md",
            root=self.root,
            doc_sources=self.doc_sources,
        )
        self.assertEqual(errors, [])
        self.assertEqual(anchors, [])
        self.assertEqual(rewritten, md)

    def test_decodes_amp_entity_in_mermaid_blocks_only(self) -> None:
        md = (
            "Prose keeps A &amp; B.\n\n"
            "```mermaid\n"
            "sequenceDiagram\n"
            "    A->>B: Revoke &amp; delete\n"
            "```\n\n"
            "```html\n"
            "<p>A &amp; B</p>\n"
            "```\n"
        )
        rewritten, errors, _ = build_docs.rewrite_markdown(
            md,
            src_repo_path="docs/concepts.md",
            staged_path="docs/concepts.md",
            root=self.root,
            doc_sources=self.doc_sources,
        )
        self.assertEqual(errors, [])
        self.assertIn("Prose keeps A &amp; B.", rewritten)
        self.assertIn("A->>B: Revoke & delete", rewritten)
        self.assertIn("<p>A &amp; B</p>", rewritten)

    def test_reports_broken_link(self) -> None:
        _, errors, _ = build_docs.rewrite_markdown(
            "Broken [link](does-not-exist.md).\n",
            src_repo_path="docs/concepts.md",
            staged_path="docs/concepts.md",
            root=self.root,
            doc_sources=self.doc_sources,
        )
        self.assertEqual(len(errors), 1)
        self.assertIn("broken link", errors[0])

    def test_reports_broken_anchor(self) -> None:
        (self.root / "docs" / "concepts.md").write_text(
            "# Concepts\n\nSee [missing](spec/sandbox.md#no-such-heading).\n",
            encoding="utf-8",
        )
        (self.root / "docs-site").mkdir(parents=True)
        config = self.root / "mkdocs.yml"
        config.write_text(
            "nav:\n"
            "  - Overview: overview.md\n"
            "  - Concepts: docs/concepts.md\n"
            "  - Sandbox spec: docs/spec/sandbox.md\n"
            "  - Sandbox: sandbox/index.md\n",
            encoding="utf-8",
        )
        errors = build_docs.validate_docs(
            root=self.root,
            doc_sources=self.doc_sources,
            config_path=config,
            assets_root=self.root / "docs-site",
        )
        self.assertTrue(any("broken anchor #no-such-heading" in e for e in errors), errors)


class TestSlugAndRepoValidation(unittest.TestCase):
    def test_slugify_headings(self) -> None:
        self.assertEqual(build_docs.slugify_heading("Platform (C1)"), "platform-c1")
        self.assertEqual(
            build_docs.slugify_heading("Tier 1: Python only (no Docker or Isabelle)"),
            "tier-1-python-only-no-docker-or-isabelle",
        )
        self.assertEqual(
            build_docs.slugify_heading("Revocation clean-up protocol (C2)"),
            "revocation-clean-up-protocol-c2",
        )
        self.assertEqual(
            build_docs.slugify_heading("Checking `monitor.h`"),
            "checking-monitorh",
        )

    def test_repository_docs_validate(self) -> None:
        errors = build_docs.validate_docs()
        self.assertEqual(errors, [])


class TestPrimerVideos(unittest.TestCase):
    def test_every_listed_video_has_captions_a_poster_and_a_player(self) -> None:
        sums = (hooks.VIDEO_DIR / "SHA256SUMS").read_text(encoding="utf-8")
        names = [line.split()[1].removesuffix(".mp4") for line in sums.splitlines()]
        self.assertEqual(sorted(names), sorted(p.stem for p in hooks.VIDEO_DIR.glob("*.vtt")))
        self.assertEqual(sorted(names), sorted(p.stem for p in hooks.VIDEO_DIR.glob("*.jpg")))
        players = hooks.video_players()
        for name in names:
            self.assertIn(f'src="../assets/videos/{name}.mp4"', players)
        self.assertIn("Part 1: Why agents need a sandbox</figcaption>", players)

    def test_the_page_has_one_marker(self) -> None:
        readme = (build_docs.ROOT / "videos" / "README.md").read_text(encoding="utf-8")
        self.assertEqual(len(hooks.PLAYERS_MARKER.findall(readme)), 1)


if __name__ == "__main__":
    unittest.main()
