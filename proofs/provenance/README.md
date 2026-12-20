# Proof provenance records

Every theorem marked `proved_by = "ai-assisted"` or `proved_by = "ai-auto"` in [`project/plan.toml`](../../project/plan.toml) must reference a TOML provenance file in this directory. This feeds metric **AI5** (percentage of generated proofs with complete provenance).

## Format

Create one file per generated proof, named `<theorem-id>.toml` (for example `thm-02.toml`):

```toml
theorem = "cdt_revocability"      # must match the theorem's `name` or `id`
model = "example-model-id"        # model name or checkpoint identifier
prompt = "Prove cdt_revocability from monitor transition rules"
tool_version = "0.1.0"            # version of the proving harness or agent
date = 2027-02-15                 # TOML date (unquoted YYYY-MM-DD)
cost_usd = 0.42                   # optional; feeds metric AI6
human_minutes = 15                # optional; feeds metric AI3
```

## Required fields

* `theorem`: non-empty string matching the `[[theorem]]` entry’s `name` or `id`.
* `model`: non-empty string identifying the model used.
* `prompt`: non-empty string recording the prompt or prompt summary/hash.
* `tool_version`: non-empty string identifying the proof automation tool and version.
* `date`: TOML date (`YYYY-MM-DD`, unquoted).

`proofs/audit.py` (run by `make audit-proofs` and `make test`) rejects malformed records and any AI-proved theorem missing a valid provenance file.
