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

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
curl -fsSL --retry 5 -o "$tmp/actionlint.tar.gz" \
    "https://github.com/rhysd/actionlint/releases/download/v$ACTIONLINT_VERSION/actionlint_${ACTIONLINT_VERSION}_linux_$(dpkg --print-architecture).tar.gz"
tar -xzf "$tmp/actionlint.tar.gz" -C "$tmp" actionlint
install -m 755 "$tmp/actionlint" /usr/local/bin/actionlint

npm install -g "markdownlint-cli2@$MARKDOWNLINT_CLI2_VERSION"
