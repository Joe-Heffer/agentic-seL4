#!/usr/bin/env bash
#
# Download the l4v and AFP sources that premise search indexes, at the versions
# pinned in proofs/docker/Dockerfile, into workspace/proof-sources/.
#
# Usage: scripts/fetch-proof-sources.sh [l4v] [afp]   (default: both)

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
DOCKERFILE="$ROOT/proofs/docker/Dockerfile"
DEST="${PROOF_SOURCES_DIR:-$ROOT/workspace/proof-sources}"

die() {
    echo "error: $*" >&2
    exit 1
}

usage() {
    sed -n '3,6s/^# \{0,1\}//p' "${BASH_SOURCE[0]}"
}

pin() {
    local value
    value="$(sed -n "s/^ARG $1=\(.*\)$/\1/p" "$DOCKERFILE")"
    [ -n "$value" ] || die "$1 is not set in $DOCKERFILE"
    printf '%s\n' "$value"
}

# fetch <directory name> <url>
# Unpacks beside the destination and renames, so an interrupted download is
# never mistaken for a complete one.
fetch() {
    local target="$DEST/$1" url="$2"
    if [ -d "$target" ]; then
        printf 'ok   already present: %s\n' "$target"
        return
    fi
    mkdir -p "$DEST"
    tmp="$(mktemp -d "$DEST/.fetch.XXXXXX")"
    printf 'step downloading %s\n' "$url"
    curl -fsSL --retry 3 -o "$tmp/archive.tar.gz" "$url" || die "download failed: $url"
    mkdir "$tmp/tree"
    tar -xzf "$tmp/archive.tar.gz" -C "$tmp/tree" --strip-components=1
    mv "$tmp/tree" "$target"
    rm -rf "$tmp"
    printf 'ok   %s\n' "$target"
}

tmp=""
trap '[ -z "$tmp" ] || rm -rf "$tmp"' EXIT

case "${1:-}" in
    help | -h | --help)
        usage
        exit 0
        ;;
esac
[ "$#" -gt 0 ] || set -- l4v afp
for source in "$@"; do
    case "$source" in l4v | afp) ;; *) die "unknown source: $source (expected l4v or afp)" ;; esac
done

l4v_commit="$(pin L4V_COMMIT)"
afp_version="$(pin AFP_VERSION)"
for source in "$@"; do
    case "$source" in
        l4v) fetch "l4v-$l4v_commit" "https://github.com/seL4/l4v/archive/$l4v_commit.tar.gz" ;;
        afp) fetch "afp-$afp_version" "https://www.isa-afp.org/release/afp-$afp_version.tar.gz" ;;
    esac
done
