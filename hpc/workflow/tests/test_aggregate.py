"""Unit tests for hpc/workflow/scripts/aggregate_reports.py."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / "scripts" / "aggregate_reports.py"


def _write_summary(
    path: Path,
    suite_id: str,
    experiments: list[dict],
    git_sha: str = "abc1234",
) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "suite": {"id": suite_id, "name": f"Suite {suite_id}"},
        "date": "2026-12-20",
        "git_sha": git_sha,
        "experiments": experiments,
    }
    path.write_text(json.dumps(payload), encoding="utf-8")


def _exp(
    name: str,
    solved: int,
    total: int,
    pass1: float,
    pass4: float,
    cost: float,
    diversity: float = 0.5,
    wall_s: float = 1.25,
) -> dict:
    return {
        "name": name,
        "solved": solved,
        "total": total,
        "solve_rate": round(solved / total, 3) if total else 0.0,
        "pass_at_1": pass1,
        "pass_at_4": pass4,
        "total_cost_usd": cost,
        "cost_per_accepted_proof": round(cost / solved, 6) if solved else None,
        "tactic_diversity": diversity,
        "timing_breakdown": {"total_wall_s": wall_s},
    }


class AggregateReportsTest(unittest.TestCase):
    def test_multi_suite_multi_model_and_provenance(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            s1 = root / "eval" / "dev_suite" / "model-a" / "summary.json"
            s2 = root / "eval" / "dev_suite" / "model-b" / "summary.json"
            s3 = root / "eval" / "hard_suite" / "model-a" / "summary.json"

            _write_summary(
                s1,
                "dev-v1",
                [
                    _exp("single_no_rag", 1, 3, 0.333, 0.333, 0.01),
                    _exp("sketcher_parallel_4_rag", 3, 3, 0.8, 1.0, 0.04),
                ],
            )
            (s1.parent / "run_manifest.json").write_text(
                json.dumps(
                    {
                        "git_commit": "deadbeef1234567890",
                        "git_dirty": True,
                        "hostname": "node001.stanage.shef.ac.uk",
                        "isabelle_sif": {"sha256": "0123456789abcdef0123456789abcdef"},
                        "slurm": {"SLURM_JOB_ID": "424242"},
                    }
                ),
                encoding="utf-8",
            )

            _write_summary(
                s2,
                "dev-v1",
                [
                    _exp("single_no_rag", 2, 3, 0.5, 0.5, 0.02),
                    _exp("parallel_4_no_rag", 2, 3, 0.5, 0.75, 0.01),
                ],
                git_sha="cafe000",
            )
            _write_summary(
                s3,
                "hard-v1",
                [_exp("single_no_rag", 0, 2, 0.0, 0.0, 0.05)],
            )

            out_md = root / "reports" / "comparison.md"
            out_json = root / "reports" / "comparison.json"

            proc = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "--output-md",
                    str(out_md),
                    "--output-json",
                    str(out_json),
                    str(s1),
                    str(s2),
                    str(s3),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertTrue(out_md.is_file())
            self.assertTrue(out_json.is_file())

            data = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(len(data["runs"]), 3)
            self.assertEqual(len(data["rows"]), 5)
            self.assertIn("generated_utc", data)

            runs_by_key = {(r["suite"], r["model"]): r for r in data["runs"]}
            prov_a = runs_by_key[("dev_suite", "model-a")]["provenance"]
            self.assertEqual(prov_a["slurm_job_id"], "424242")
            self.assertEqual(prov_a["hostname"], "node001.stanage.shef.ac.uk")
            self.assertTrue(prov_a["git_dirty"])
            self.assertEqual(prov_a["isabelle_sif_sha256"], "0123456789abcdef0123456789abcdef")

            prov_b = runs_by_key[("dev_suite", "model-b")]["provenance"]
            self.assertIsNone(prov_b["manifest_path"])
            self.assertEqual(prov_b["git_commit"], "cafe000")
            self.assertIsNone(prov_b["slurm_job_id"])

            md = out_md.read_text(encoding="utf-8")
            self.assertIn("# Prover evaluation comparison", md)
            self.assertIn("## All experiments", md)
            self.assertIn("## Best experiment per suite and model", md)
            self.assertIn("## Provenance", md)
            self.assertIn("`deadbeef1234` (dirty)", md)
            self.assertIn("`424242`", md)
            self.assertIn("`0123456789ab`", md)
            self.assertIn("`cafe000`", md)
            # For model-b tie on solve_rate and pass@1, lower total cost wins.
            best_section = md.split("## Best experiment per suite and model", 1)[1].split(
                "## Provenance", 1
            )[0]
            self.assertIn("| `dev_suite` | `model-b` | `parallel_4_no_rag` |", best_section)
            self.assertIn("| `dev_suite` | `model-a` | `sketcher_parallel_4_rag` |", best_section)

    def test_missing_summary_exits_nonzero(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            proc = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "--output-md",
                    str(root / "out.md"),
                    "--output-json",
                    str(root / "out.json"),
                    str(root / "does_not_exist.json"),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("error:", proc.stderr)

    def test_invalid_json_exits_nonzero(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bad = root / "dev_suite" / "bad-model" / "summary.json"
            bad.parent.mkdir(parents=True)
            bad.write_text("{not valid json", encoding="utf-8")

            proc = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT),
                    "--output-md",
                    str(root / "out.md"),
                    "--output-json",
                    str(root / "out.json"),
                    str(bad),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("error:", proc.stderr)


if __name__ == "__main__":
    unittest.main()
