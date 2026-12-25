# Getting started

This guide takes you from zero extra dependencies to running the full [seL4](https://sel4.systems/), [Isabelle/HOL](https://isabelle.in.tum.de/) and HPC workflows. Stop at whichever tier matches the task you are working on.

## What you need at each tier

```mermaid
flowchart TD
    T1["Tier 1: Python 3.11+<br/>Tests, reference model, scenarios,<br/>proof auditor &amp; mock prover"]
    T2["Tier 2: + Docker (or native toolchain)<br/>Pinned seL4 tutorials built &amp;<br/>booted in QEMU"]
    T3["Tier 3: + Isabelle2025-2<br/>Machine-checked proofs, snippet<br/>checker &amp; l4v/AFP premise search"]
    T4["Tier 4: + Compose / Snakemake / Slurm<br/>Multi-worker Isabelle pools &amp;<br/>Stanage HPC sweeps"]

    T1 --> T2
    T1 --> T3
    T3 --> T4
```

## Tier 1: Python only (no Docker or Isabelle)

Every core check in `agentic-seL4` uses Python 3.11 or later with **zero third-party packages**.

1. Clone the repository and run the full fast suite:

   ```sh
   make test
   ```

   This validates shell scripts, the Python reference model, all agent-escape scenarios, the safeguarding evaluation gates, the proof auditor, the C header (`monitor.h` if `cc` is installed), the HPC mock pipeline and that [`docs/project/progress.md`](project/progress.md) matches [`project/plan.toml`](../project/plan.toml).

2. Run the agent-escape scenarios and multi-backend scorecard:

   ```sh
   make scenarios   # checks every step against expected outcomes
   make evaluate    # compares model, static-model and unconstrained-model backends
   ```

3. Try the reference model interactively:

   ```sh
   PYTHONPATH=sandbox/model python3 - <<'EOF'
   from agentic_model import Denied, Monitor, Obj

   m = Monitor()
   m.add_object(Obj("vault", "store", label=frozenset({"credentials"}), contents="secret"))
   m.add_object(Obj("web", "tool", server="net", external=True))
   web = m.mint("agent", "web", {"call"}, badge=1)
   m.grant("agent", "vault", {"read"})   # reading confidential data taints the agent and revokes web
   try:
       m.call("agent", web, "secret")
   except Denied as exc:
       print("Blocked as expected:", exc)
   EOF
   ```

4. Audit the Isabelle/HOL theories and run the AI prover orchestrator in offline mock mode:

   ```sh
   make audit-proofs
   python3 -m proofs.prover eval --suite benchmarks/proving/dev_suite.toml --mock
   ```

5. Check the live agent activity log and regenerate the progress report if you edited the register or scenarios:

   ```sh
   make agents
   make progress
   ```

**Read next:** [Core concepts](concepts.md) explains the security model behind what you just ran.

## Tier 2: seL4 tutorials with Docker and QEMU

To build and boot the official [seL4 tutorials](https://docs.sel4.systems/Tutorials/) (`capabilities` and `ipc`) in [QEMU](https://www.qemu.org/), you need Docker (or a dev container / GitHub Codespace using `.devcontainer/`).

```sh
make fetch                        # download pinned seL4 sources into workspace/ (once)
make init TUT=capabilities        # generate tutorial sources and copy editable C files to tutorials/
make check-solution TUT=capabilities  # verify the toolchain with the official solution
# edit tutorials/capabilities/src/main.c
make simulate TUT=capabilities    # build and boot in QEMU (quit with Ctrl-a then x)
make check TUT=capabilities       # build, boot and strictly verify your solution
```

* Set `SEL4_PLAT=zynq7000` to target 32-bit Arm instead of x86-64 (`pc99`).
* See [Running seL4](running-sel4.md) for how the pinned manifest and container image work, cloud session notes (`SEL4_CA_BUNDLE`), and known limits.
* See [Tutorials](../tutorials/README.md) for which files to edit and what each tutorial teaches.
* Work through [Capabilities and the CDT](capabilities-and-cdt.md) while experimenting with `seL4_CNode_*` operations.

## Tier 3: Isabelle/HOL proofs and premise search

### Premise search (no Isabelle required)

Download the pinned [`l4v`](https://github.com/seL4/l4v) and [Archive of Formal Proofs](https://www.isa-afp.org/) sources (about 61 MB) and search them locally:

```sh
scripts/fetch-proof-sources.sh
python3 -m proofs.prover search "equiv_valid bind"
```

### Checking theories and snippets (Docker or local Isabelle2025-2)

```sh
make check-proofs                                       # build the full Agentic_seL4 session
python3 -m proofs.prover check scratch.thy --nitpick --sledgehammer
python3 -m proofs.prover watch Agentic_Preservation     # check a theory after each change, on saved heaps
python3 -m proofs.prover stop-server                    # shut down the reused server when done
```

Set `ISABELLE_NATIVE=1` if [Isabelle2025-2](https://isabelle.in.tum.de/) is installed locally. See [Formal proving work](../proofs/README.md) for options, exit codes and search quality notes.

## Tier 4: Multi-worker pools and HPC sweeps

For parallel proof checking and reproducible multi-model evaluations:

* **Local Docker worker pool:** follow [Headless Isabelle2025-2 server worker pool](../proofs/docker/README.md) to run pre-built heaps behind `IsabelleServerPool`.
* **Local Snakemake mock sweep:** install the optional dependencies and run the DAG offline as documented in [HPC workflow orchestration](../hpc/README.md#local-mock-run).
* **University of Sheffield Stanage HPC:** follow [HPC workflow orchestration](../hpc/README.md#stanage-setup-and-execution) and [Stanage HPC workflows](../hpc/stanage/README.md) for Apptainer staging and Slurm batch jobs.

---

**Navigation:** [Documentation hub](README.md) | Next: [Core concepts](concepts.md) | [External resources](resources.md)
