#!/usr/bin/env bash
#
# Download the primer videos into docs-site/assets/videos/ for the documentation
# site. The files are kept in a GitHub release, because Git would store every
# version for ever. SHA256SUMS lists the ones the site expects.

set -euo pipefail

VIDEOS_TAG=videos-2026-12
url="https://github.com/Joe-Heffer/agentic-seL4/releases/download/$VIDEOS_TAG"

cd "$(dirname "${BASH_SOURCE[0]}")/../docs-site/assets/videos"
if sha256sum --check --status SHA256SUMS 2>/dev/null; then
    echo "The videos are already up to date"
    exit 0
fi
while read -r _ name; do
    curl -fsSL --retry 5 -o "$name" "$url/$name"
done <SHA256SUMS
sha256sum --check SHA256SUMS
