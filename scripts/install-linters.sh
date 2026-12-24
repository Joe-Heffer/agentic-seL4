#!/usr/bin/env bash
#
# Install the linters .github/workflows/lint.yml runs, at the versions CI uses.
# For Debian or Ubuntu, run as root (as in a Claude Code cloud environment's
# setup script). Needs apt, curl and npm.

set -euo pipefail

# Keep in step with .github/workflows/lint.yml: ACTIONLINT_VERSION is pinned
# there, and MARKDOWNLINT_CLI2_VERSION is the one bundled in the
# markdownlint-cli2-action release it uses. ShellCheck is unpinned in CI, which
# uses the Ubuntu package on the runner image.
ACTIONLINT_VERSION=1.7.7
MARKDOWNLINT_CLI2_VERSION=0.24.2

# An unreachable third-party apt source should not stop the install.
apt-get update || echo "warning: apt-get update reported errors; trying the install anyway" >&2
apt-get install -y --no-install-recommends shellcheck

curl -fsSL "https://raw.githubusercontent.com/rhysd/actionlint/v$ACTIONLINT_VERSION/scripts/download-actionlint.bash" |
    bash -s -- "$ACTIONLINT_VERSION" /usr/local/bin

npm install -g "markdownlint-cli2@$MARKDOWNLINT_CLI2_VERSION"
