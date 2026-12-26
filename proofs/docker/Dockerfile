# Containerised headless Isabelle2025-2 server worker with pre-built heaps.
# Build from the repository root:
#   docker build -f proofs/docker/Dockerfile -t agentic-sel4-isabelle:2025-2 .
FROM makarius/isabelle:Isabelle2025-2

ARG WITH_AFP=0
# AFP releases are named by date; this is the last one for Isabelle2025-2.
ARG AFP_VERSION=2026-02-06
# Digest of the whole release archive, checked by scripts/fetch-proof-sources.sh.
ARG AFP_SHA256=b059edd46073479ee8dde45004c2346a7365e5d94cded49d27257cfea66c8879
ARG WITH_L4V=0
ARG L4V_COMMIT=3f1683ca0e020a137c9c9ab3873eaecb0f8fa75f

ENV ISABELLE_BIN=/home/isabelle/Isabelle/bin/isabelle \
    ISABELLE_SERVER_NAME=agentic \
    ISABELLE_SERVER_PORT=9999 \
    ISABELLE_INTERNAL_PORT=9998

USER root
RUN mkdir -p /opt/agentic-sel4/theories /scratch \
    && chown -R isabelle:isabelle /opt/agentic-sel4 /scratch

COPY --chown=isabelle:isabelle proofs/theories/ /opt/agentic-sel4/theories/
COPY proofs/docker/entrypoint.sh /usr/local/bin/entrypoint.sh
RUN chmod 0755 /usr/local/bin/entrypoint.sh

USER isabelle

# Pre-build Agentic_seL4 heap into system heaps alongside Pure and HOL so
# runtime containers can stay read-only with a fresh tmpfs for ~/.isabelle.
RUN "${ISABELLE_BIN}" build -b -v -D /opt/agentic-sel4/theories -o quick_and_dirty=false -o system_heaps Agentic_seL4

# Optional: fetch AFP and pre-build Bounded_Deducibility_Security (THM-08).
RUN if [ "${WITH_AFP}" = "1" ]; then \
        mkdir -p /opt/agentic-sel4/afp \
        && curl -fsSL "https://www.isa-afp.org/release/afp-${AFP_VERSION}.tar.gz" \
            | tar -xz -C /opt/agentic-sel4/afp --strip-components=1 \
        && "${ISABELLE_BIN}" build -b -v -d /opt/agentic-sel4/afp/thys -o quick_and_dirty=false -o system_heaps Bounded_Deducibility_Security; \
    fi

# Optional: fetch pinned post-September-2026 l4v sources for downstream refinement builds.
RUN if [ "${WITH_L4V}" = "1" ]; then \
        mkdir -p /opt/agentic-sel4/l4v \
        && curl -fsSL "https://github.com/seL4/l4v/archive/${L4V_COMMIT}.tar.gz" \
            | tar -xz -C /opt/agentic-sel4/l4v --strip-components=1; \
    fi

EXPOSE 9999
ENTRYPOINT ["/usr/local/bin/entrypoint.sh"]
