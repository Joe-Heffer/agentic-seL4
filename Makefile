# Thin wrapper around scripts/sel4.sh. Each target runs inside the seL4 build
# container unless SEL4_NATIVE=1 is set. Example: make check TUT=capabilities

TUT ?= capabilities
SEL4 := scripts/sel4.sh

.PHONY: help shell fetch init solution build simulate check check-start check-solution test-solution sandbox-build sandbox-simulate sandbox-check sandbox-scenarios sandbox-probes container-probes sandbox-agent test lint-c scenarios evaluate community progress audit-proofs check-proofs crosscheck-proofs check-skeleton check-planted statements agents docs docs-serve clean check-citations references

help:
	@$(SEL4) help
	@echo
	@echo "Make targets: shell fetch init solution build simulate check check-start check-solution test-solution sandbox-build sandbox-simulate sandbox-check sandbox-scenarios sandbox-probes container-probes sandbox-agent test lint-c scenarios evaluate community progress audit-proofs check-proofs crosscheck-proofs check-skeleton check-planted statements agents docs docs-serve clean references check-citations"
	@echo "Pick a tutorial with TUT=<name> (default: $(TUT))"

shell:
	@$(SEL4) shell

fetch:
	@$(SEL4) fetch

init:
	@$(SEL4) init $(TUT)

solution:
	@$(SEL4) init $(TUT) --solution

build:
	@$(SEL4) build $(TUT)

simulate:
	@$(SEL4) simulate $(TUT)

check:
	@$(SEL4) check $(TUT)

check-start:
	@$(SEL4) check $(TUT) --start

check-solution:
	@$(SEL4) check $(TUT) --solution

test-solution:
	@$(SEL4) test-solution $(TUT)

# The sandbox image (sandbox/system): monitor, stub supervisor and stub agent.
sandbox-build:
	@$(SEL4) sandbox-build

sandbox-simulate:
	@$(SEL4) sandbox-simulate

sandbox-check:
	@$(SEL4) sandbox-check

# Agent-escape scenarios on the seL4 monitor in QEMU, compared with the recorded
# results. To record them again: make sandbox-scenarios ARGS="--record evaluation/results/sel4-qemu.json"
sandbox-scenarios:
	@$(SEL4) sandbox-scenarios $(ARGS)

# What each sandbox exposes to an agent (evaluation/baselines/README.md): the seL4
# image in QEMU, and containers on this machine's Docker.
sandbox-probes:
	@$(SEL4) sandbox-probes $(ARGS)

container-probes:
	@python3 evaluation/boundary_probes.py container gvisor $(ARGS)

# A language model drives the agent on seL4 (evaluation/README.md). A real one:
# make sandbox-agent ARGS="--model <name on OpenRouter> --runs 5"
sandbox-agent:
	@$(SEL4) sandbox-agent $(ARGS)

# Fast checks of the scripts, the reference model, the scenario suite and the
# progress report; needs neither Docker nor seL4 sources.
test:
	@scripts/test.sh

# Architecture, quality and format of the seL4 C code (sandbox/README.md). Needs GCC
# and pre-commit, which brings its own clang-format and clang-tidy.
lint-c:
	@python3 scripts/check_c.py --compile
	@pre-commit run --all-files clang-format
	@pre-commit run --all-files clang-tidy

# Agent-escape scenarios against the reference model (evaluation/).
scenarios:
	@python3 evaluation/run_scenarios.py

# Multi-backend safeguarding scorecard, coverage audit and policy gates.
evaluate:
	@python3 evaluation/evaluate.py --all-backends --check-gates --strict-expect

# Validate every scenario in community/submissions/. `make test` only warns
# about the ones that a model change has made stale.
community:
	@python3 community/submit.py check

# Compare docs/related-work.md with publishers’ records (needs the network).
check-citations:
	@python3 scripts/citations.py --online

# Rebuild the reference list in docs/related-work.md from docs/references.bib.
references:
	@python3 scripts/citations.py --write

# Regenerate docs/project/progress.md from project/plan.toml.
progress:
	@python3 scripts/progress.py

# Static audit of Isabelle/HOL theories, theorem status, AI provenance and proof style.
audit-proofs:
	@python3 proofs/audit.py
	@python3 proofs/lint.py

# Machine-check the Agentic_seL4 Isabelle/HOL session (Docker or ISABELLE_NATIVE=1).
check-proofs:
	@scripts/isabelle.sh build

# Compare the Isabelle monitor semantics with the reference model (Docker or ISABELLE_NATIVE=1).
crosscheck-proofs:
	@scripts/isabelle.sh crosscheck

# Check the proof skeleton, where sorry is allowed (proofs/theories/skeleton/README.md).
check-skeleton:
	@scripts/isabelle.sh skeleton

# Plant deliberate errors in the model and theories, and check each is caught.
check-planted:
	@python3 proofs/planted.py model
	@python3 proofs/planted.py audit
	@scripts/isabelle.sh planted

# Rewrite proofs/statements/ after a theorem or definition changes on purpose.
statements:
	@python3 proofs/statements.py

# What the agents working on this project are doing (agentlog/README.md).
agents:
	@python3 -m agentlog status

# Build the GitHub Pages documentation site strictly (needs docs-site/requirements.txt).
docs:
	@python3 scripts/build_docs.py build --strict

# Serve the documentation site locally with live reload.
docs-serve:
	@python3 scripts/build_docs.py serve

clean:
	@$(SEL4) clean
