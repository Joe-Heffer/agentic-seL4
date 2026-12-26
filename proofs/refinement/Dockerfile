# Container image for checking proofs/refinement/ with AutoCorres2.
# Adds only the C preprocessor/compiler and standard C headers on top of the
# pinned Isabelle2025-2 image (proofs/docker/Dockerfile stays unchanged).
FROM makarius/isabelle:Isabelle2025-2

USER root
RUN apt-get update \
    && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
        gcc \
        libc6-dev \
    && rm -rf /var/lib/apt/lists/*
USER isabelle

# AutoCorres2 otherwise assumes 32-bit ARM, which would cut the 64-bit labels in half.
ENV L4V_ARCH=ARM64
