---
title: Home
hide:
  - navigation
  - toc
---

<div class="agentic-hero">
  <div class="agentic-hero__eyebrow">
    <span class="agentic-pill">Strand 1 · Secure sandbox</span>
    <span class="agentic-pill">Strand 2 · Isabelle/HOL proofs</span>
    <span class="agentic-pill">Unofficial preparation repository</span>
  </div>
  <h1>agentic-seL4</h1>
  <p class="agentic-hero__lead">
    A sandbox for exploring safeguarded AI agents on the <strong>seL4 microkernel</strong>.
    Even if indirect prompt injection compromises an agent, dynamic capabilities, monotonic
    tainting, revocation clean-up and machine-checked Isabelle/HOL proofs bound what it can do.
  </p>
  <p class="agentic-hero__lead">
    <strong>This is not the research project’s website.</strong> I am a collaborator who has not yet
    started work on the project. This site and its repository are my own preparation for it.
  </p>
  <div class="agentic-hero__actions">
    <a class="md-button md-button--primary" href="docs/getting-started/">Get started</a>
    <a class="md-button md-button--secondary" href="docs/">Browse learning path</a>
    <a class="md-button md-button--secondary" href="dashboard/">Project dashboard</a>
    <a class="md-button md-button--secondary" href="https://github.com/Joe-Heffer/agentic-seL4">View on GitHub</a>
  </div>
</div>

## About the research project

This section describes the project I am preparing to join, based on the public announcements linked below.

<div class="agentic-spotlight">
  <div>
    <div class="agentic-video">
      <iframe
        src="https://www.youtube-nocookie.com/embed/D-W5iO245EQ"
        title="Safeguarded AI formal methods sprint team: Sheffield, Surrey + Melbourne introduce Agentic-seL4"
        loading="lazy"
        referrerpolicy="strict-origin-when-cross-origin"
        allow="accelerometer; autoplay; clipboard-write; encrypted-media; gyroscope; picture-in-picture; web-share"
        allowfullscreen></iframe>
    </div>
    <p class="agentic-video-caption">
      <strong>Safeguarded AI formal methods sprint team:</strong> Sheffield, Surrey and Melbourne introduce Agentic-seL4 (ARIA, December 2026).
      <a href="https://www.youtube.com/watch?v=D-W5iO245EQ">Watch on YouTube</a>.
    </p>
  </div>
  <div class="agentic-spotlight__card">
    <h3>Research collaboration</h3>
    <p>
      Agentic-seL4 brings together researchers from the <strong>University of Surrey</strong>,
      <strong>University of Sheffield</strong> and <strong>University of Melbourne</strong>,
      led by Professor Brijesh Dongol (Surrey’s Centre for Cyber Security; Director of VeTSS).
    </p>
    <p>
      The project is funded by a <strong>£3.2 million+ grant</strong> through the TA2 Cybersecurity
      track of <a href="https://www.aria.org.uk/programme-safeguarded-ai/">ARIA’s Safeguarded AI programme</a>,
      led by Programme Director Nora Ammann.
    </p>
    <ul>
      <li><a href="https://www.surrey.ac.uk/news/surrey-leads-ps32m-project-collaboration-sheffield-and-melbourne-develop-provably-secure-sandbox-ai">University of Surrey press release</a> (15 October 2026)</li>
      <li><a href="https://www.youtube.com/watch?v=D-W5iO245EQ">ARIA introduction video on YouTube</a> (December 2026)</li>
      <li><a href="https://www.aria.org.uk/programme-safeguarded-ai/">ARIA Safeguarded AI programme</a></li>
    </ul>
  </div>
</div>

## Progressive learning path

New to the repository? Start with the Python-only checks, learn the capability model in plain English, and then dive into either strand.

<div class="grid cards" markdown>

* **Getting started**

    ---

    Tiered quick start from zero-dependency Python checks to Docker/QEMU seL4 tutorials, Isabelle2025-2 and Stanage HPC sweeps.

    [:octicons-arrow-right-24: Start Tier 1](docs/getting-started.md)

* **Core concepts &amp; CDT**

    ---

    Threat model, object capabilities, badges, the capability derivation tree (CDT), monotonic tainting and revocation clean-up.

    [:octicons-arrow-right-24: Core concepts](docs/concepts.md) · [CDT guide](docs/capabilities-and-cdt.md)

* **Strand 1 · Secure sandbox**

    ---

    Draft capability monitor specification (`I1`–`I8`), Python reference model, C11 control interface and agent-escape suite.

    [:octicons-arrow-right-24: Sandbox spec](docs/spec/sandbox.md) · [Model](sandbox/index.md) · [Evaluation](evaluation/index.md)

* **Strand 2 · Formal proving**

    ---

    Dynamic policy non-interference (`THM-12`), declassification, Isabelle/HOL theories, static proof auditor and AI prover orchestrator.

    [:octicons-arrow-right-24: Proof spec](docs/spec/proofs.md) · [Proofs](proofs/index.md) · [Prover](proofs/prover/index.md)

* **Plan &amp; progress**

    ---

    Objectives (`O1`–`O10`), success criteria (`S1`–`S10`), metrics and the generated progress report driven by `project/plan.toml`.

    [:octicons-arrow-right-24: Progress report](docs/project/progress.md) · [Objectives](docs/project/objectives.md)

* **Research &amp; references**

    ---

    Project overview, earlier research grounding the design, curated external reading on seL4 and Isabelle/HOL, and cluster guides.

    [:octicons-arrow-right-24: Overview](overview.md) · [Related work](docs/related-work.md) · [Resources](docs/resources.md)

</div>

## How the two strands fit together

A single machine-readable register (`project/plan.toml`) ties runtime sandbox engineering to formal verification and generated reporting.

```mermaid
flowchart TB
    Plan["project/plan.toml<br/>Objectives, criteria, metrics &amp; theorems"]

    subgraph S1["Strand 1: Secure sandbox (O1–O5)"]
        Spec1["Sandbox spec<br/>Invariants I1–I8"]
        Model["Python reference model<br/>&amp; monitor.h"]
        Eval["Agent-escape scenarios<br/>&amp; safeguarding gates"]
        Spec1 --> Model --> Eval
    end

    subgraph S2["Strand 2: Formal proving (O6–O10)"]
        Spec2["Proof spec<br/>Dynamic policy &amp; declassification"]
        Theories["Isabelle/HOL theories<br/>&amp; static proof auditor"]
        Prover["Premise search &amp;<br/>AI prover orchestrator"]
        Spec2 --> Theories
        Prover --> Theories
    end

    Plan --> S1
    Plan --> S2
    Model -. "mirrored by" .-> Theories
    Eval -. "cross-checks" .-> Theories
```

## Quick start (Python 3.11+ only)

Every core check runs with standard-library Python—no Docker, Isabelle or seL4 sources required:

```sh
make test          # scripts, reference model, scenarios, proof auditor, docs check & progress
make scenarios     # run agent-escape scenarios against the reference model
make evaluate      # compare model, static-model and unconstrained-model backends
make audit-proofs  # verify theories for axioms, sorries, witnesses and AI provenance
```

Ready to go deeper? Follow [Getting started](docs/getting-started.md) for Docker/QEMU seL4 tutorials, premise search over `l4v` and the Archive of Formal Proofs, and reproducible HPC workflows.
