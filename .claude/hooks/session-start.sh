#!/usr/bin/env bash
#
# Claude Code SessionStart hook: prepare cloud sessions. Local sessions are
# left alone; run scripts/setup-env.sh there by hand.

set -euo pipefail

if [ "${CLAUDE_CODE_REMOTE:-}" != "true" ]; then
    exit 0
fi

"${CLAUDE_PROJECT_DIR:?}/scripts/setup-env.sh"

if [ -n "${CLAUDE_ENV_FILE:-}" ]; then
    echo "export PATH=\"\$HOME/.local/bin:\$PATH\"" >>"$CLAUDE_ENV_FILE"
    # Lets the seL4 container trust the session's proxy.
    if [ -f /root/.ccr/ca-bundle.crt ]; then
        echo "export SEL4_CA_BUNDLE=/root/.ccr/ca-bundle.crt" >>"$CLAUDE_ENV_FILE"
    fi
fi
