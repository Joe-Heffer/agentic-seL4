# Headless Isabelle2025-2 server worker pool

Packages `makarius/isabelle:Isabelle2025-2` with pre-built `Pure`, `HOL`, and `Agentic_seL4` heaps (plus optional AFP `Bounded_Deducibility_Security` and pinned `l4v` sources) so `IsabelleServerBackend` and `IsabelleServerPool` in [`proofs/prover/`](../prover/) can run parallel verification checks in isolated scratch directories.

## Build

From the repository root:

```sh
docker build -f proofs/docker/Dockerfile -t agentic-sel4-isabelle:2025-2 .
```

Optional build arguments:

* `WITH_AFP=1` (with `AFP_VERSION=2026-02-06`): downloads the Archive of Formal Proofs and pre-builds `Bounded_Deducibility_Security` (`THM-08`).
* `WITH_L4V=1` (with `L4V_COMMIT=3f1683ca0e020a137c9c9ab3873eaecb0f8fa75f`): fetches the pinned post–September 2026 `l4v` sources into `/opt/agentic-sel4/l4v`.

## Run a multi-worker pool

```sh
mkdir -p proofs/docker/scratch
export AGENTIC_SCRATCH_DIR="$PWD/proofs/docker/scratch"
export ISABELLE_SERVER_PASSWORD="local-dev-password"
docker compose -f proofs/docker/compose.yml up --build -d
```

Workers expose ports `127.0.0.1:9991` and `127.0.0.1:9992` with read-only containers and pre-built heaps; candidate theory snippets are written on the host under `AGENTIC_SCRATCH_DIR` and mounted read-only at `/scratch`.

If `ISABELLE_SERVER_PASSWORD` is left unset, Isabelle's own random UUID password is printed to each container's stdout (`docker logs`).

## The held-out benchmark

Its lemmas are checked in l4v’s `Lib` session. [`Dockerfile.lib`](Dockerfile.lib) adds that heap to the image above, from the downloaded sources:

```sh
scripts/fetch-proof-sources.sh holdout
docker build -f proofs/docker/Dockerfile.lib -t agentic-sel4-isabelle:2025-2-lib \
  --build-context l4v=workspace/proof-sources/l4v-<commit> proofs/docker
```

Start the workers from this image with the same options as in [`compose.yml`](compose.yml), and pass `--isabelle-session Lib --isabelle-session-dir /opt/agentic-sel4/l4v`.

## Connect from Python

```python
from proofs.prover import IsabelleServerBackend, IsabelleServerPool

pool = IsabelleServerPool([
    IsabelleServerBackend(
        host="127.0.0.1",
        port=9991,
        password="local-dev-password",
        session="Agentic_seL4",
        session_dirs=("/opt/agentic-sel4/theories",),
        scratch_dir="proofs/docker/scratch",
        container_scratch_dir="/scratch",
    ),
    IsabelleServerBackend(
        host="127.0.0.1",
        port=9992,
        password="local-dev-password",
        session="Agentic_seL4",
        session_dirs=("/opt/agentic-sel4/theories",),
        scratch_dir="proofs/docker/scratch",
        container_scratch_dir="/scratch",
    ),
])

res = pool.check_snippet(
    "Scratch",
    'theory Scratch imports Agentic_seL4.Agentic_Model begin\n'
    'lemma admits_none: "o_clearance obj = None \\<Longrightarrow> admits obj lbl"\n'
    '  by (simp add: admits_def)\n'
    'end\n',
)
assert res.ok
```
