#!/usr/bin/env bash
#
# Download the l4v and AFP sources that premise search indexes, at the versions
# pinned in proofs/docker/Dockerfile, into workspace/proof-sources/. Only the AFP
# entries named in proofs/prover/library.toml are downloaded.
#
# Usage: scripts/fetch-proof-sources.sh [l4v] [afp] [holdout] [refinement]   (default: l4v afp)
#
# "holdout" downloads the sources of the held-out benchmark instead, at the
# versions pinned in benchmarks/proving/holdout_suite.toml. It reads a 110 MB
# archive and keeps only the entries that the benchmark uses. "refinement"
# downloads the AFP entries that proofs/refinement/ is built on.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
DOCKERFILE="$ROOT/proofs/docker/Dockerfile"
HOLDOUT_SUITE="$ROOT/benchmarks/proving/holdout_suite.toml"
DEST="${PROOF_SOURCES_DIR:-$ROOT/workspace/proof-sources}"

die() {
    echo "error: $*" >&2
    exit 1
}

usage() {
    sed -n '3,12s/^# \{0,1\}//p' "${BASH_SOURCE[0]}"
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
    mkdir -p "$(dirname "$target")"
    mv "$tmp/tree" "$target"
    rm -rf "$tmp"
    printf 'ok   %s\n' "$target"
}

# fetch_entries <directory name> <url> <sha256> <entry>...
# Keeps only the named entries of a whole AFP release, after checking its digest.
fetch_entries() {
    local target="$DEST/$1/thys" url="$2" digest="$3" entry top missing=()
    shift 3
    for entry in "$@"; do
        [ -d "$target/$entry" ] || missing+=("$entry")
    done
    if [ "${#missing[@]}" -eq 0 ]; then
        printf 'ok   already present: %s\n' "$target"
        return
    fi
    mkdir -p "$target"
    tmp="$(mktemp -d "$DEST/.fetch.XXXXXX")"
    printf 'step downloading %s\n' "$url"
    curl -fsSL --retry 3 -o "$tmp/archive.tar.gz" "$url" || die "download failed: $url"
    printf '%s  %s\n' "$digest" "$tmp/archive.tar.gz" | sha256sum --check --quiet - || die "wrong digest: $url"
    mkdir "$tmp/tree"
    top="$(basename "$url" .tar.gz)"
    tar -xzf "$tmp/archive.tar.gz" -C "$tmp/tree" --strip-components=2 "${missing[@]/#/$top/thys/}"
    for entry in "${missing[@]}"; do
        mv "$tmp/tree/$entry" "$target/$entry"
    done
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
    case "$source" in l4v | afp | holdout | refinement) ;; *) die "unknown source: $source (expected l4v, afp, holdout or refinement)" ;; esac
done

l4v_commit="$(pin L4V_COMMIT)"
afp_version="$(pin AFP_VERSION)"
afp_entries="$(python3 - "$ROOT/proofs/prover/library.toml" <<'PY'
import sys, tomllib
with open(sys.argv[1], "rb") as handle:
    sources = tomllib.load(handle)["source"]
print(*(entry for source in sources if source["id"] == "afp" for entry in source["entries"]))
PY
)"
holdout_pins="$(python3 - "$HOLDOUT_SUITE" <<'PY'
import sys, tomllib
with open(sys.argv[1], "rb") as handle:
    source = tomllib.load(handle)["source"]
print(source["l4v"]["commit"], source["afp"]["version"], source["afp"]["sha256"], *source["afp"]["entries"])
PY
)"
for source in "$@"; do
    case "$source" in
        holdout)
            read -r commit version digest entries <<<"$holdout_pins"
            fetch "l4v-$commit" "https://github.com/seL4/l4v/archive/$commit.tar.gz"
            # shellcheck disable=SC2086 # entry names contain no spaces
            fetch_entries "afp-$version" "https://www.isa-afp.org/release/afp-$version.tar.gz" "$digest" $entries
            ;;
        refinement)
            # AutoCorres2 has no archive of its own at this release.
            fetch_entries "afp-$afp_version" "https://www.isa-afp.org/release/afp-$afp_version.tar.gz" \
                "$(pin AFP_SHA256)" AutoCorres2 Simpl Word_Lib
            ;;
        l4v) fetch "l4v-$l4v_commit" "https://github.com/seL4/l4v/archive/$l4v_commit.tar.gz" ;;
        afp)
            # Each entry is a few kilobytes; the whole archive is 100 MB.
            for entry in $afp_entries; do
                fetch "afp-$afp_version/thys/$entry" \
                    "https://www.isa-afp.org/release/afp-$entry-$afp_version.tar.gz"
            done
            ;;
    esac
done
