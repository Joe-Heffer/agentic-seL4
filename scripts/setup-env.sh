#!/usr/bin/env bash
#
# Set up a checkout for working on this repository: pre-commit, its Git hook,
# and the linters CI runs. Used by the Claude Code SessionStart hook and the
# devcontainer, and safe for any other agent or person to run, more than once.
# Needs Python 3.11+, Git and network access.

set -euo pipefail

PRE_COMMIT_VERSION=4.7.0

cd "$(dirname "${BASH_SOURCE[0]}")/.."

# The linters AGENTS.md runs by hand. The installer needs root, apt and npm;
# without them the pre-commit hooks still bring their own copies.
if ! command -v shellcheck >/dev/null || ! command -v actionlint >/dev/null ||
    ! command -v markdownlint-cli2 >/dev/null; then
    if [ "$(id -u)" -eq 0 ] && command -v apt-get >/dev/null && command -v npm >/dev/null; then
        scripts/install-linters.sh
    else
        echo "warning: not installing linters (needs root, apt-get and npm)" >&2
    fi
fi

# pre-commit goes in its own virtual environment, away from the system Python.
venv="${XDG_DATA_HOME:-$HOME/.local/share}/agentic-sel4/venv"
if [ "$("$venv/bin/pre-commit" --version 2>/dev/null)" != "pre-commit $PRE_COMMIT_VERSION" ]; then
    python3 -m venv --clear "$venv"
    "$venv/bin/pip" install --quiet --disable-pip-version-check "pre-commit==$PRE_COMMIT_VERSION"
fi
mkdir -p "$HOME/.local/bin"
ln -sf "$venv/bin/pre-commit" "$HOME/.local/bin/pre-commit"

# Install the Git hook and fetch the hook environments now, not on first commit.
"$venv/bin/pre-commit" install --install-hooks
