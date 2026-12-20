# agentic-seL4

A sandbox for exploring safeguarded AI agents in environments based on the seL4 microkernel.

The first strand of work is the official [seL4 tutorials](https://github.com/seL4/sel4-tutorials), starting with **capabilities** and **IPC**, built and booted in QEMU.

## How seL4 runs in this repository

Everything runs inside the official seL4 build image, `trustworthysystems/camkes`, which has the cross-compilers, CMake, Ninja, QEMU, Google’s `repo` tool and the capDL tool. The seL4 sources are fetched from a pinned manifest into `workspace/`, which is not committed. The manifest is vendored from upstream under its own BSD-2-Clause header; the rest of the repository is under the licence in `LICENSE`.

There are three ways to use it. See [docs/running-sel4.md](docs/running-sel4.md) for the reasoning.

* **GitHub Actions** (`.github/workflows/sel4-tutorials.yml`) runs on every push. For each tutorial it builds and boots the official solution, then builds and boots your own solution from `tutorials/<name>/` (or the starting code, if you have not started yet).
* **Docker on your machine**: `make` targets wrap `docker run` for you.
* **Dev container or GitHub Codespaces**: `.devcontainer/` uses the same image.

## Quick start (local Docker)

```sh
make fetch                      # download the pinned seL4 sources (once)
make init TUT=capabilities      # generate the tutorial; copies src/main.c into tutorials/capabilities/
# edit tutorials/capabilities/src/main.c
make simulate TUT=capabilities  # build and boot in QEMU (quit with Ctrl-a then x)
make check TUT=capabilities     # build, boot and compare against the expected output
```

Other useful targets:

* `make solution TUT=ipc` puts the official solution in `workspace/ipc/` for reference. Your copy in `tutorials/ipc/` is not touched.
* `make test-solution TUT=ipc` runs the upstream test of the official solution.
* `make shell` opens a shell in the build container.
* `make test` runs quick checks of the scripts. They need no Docker or seL4 sources.

`scripts/sel4.sh help` lists every command. Set `SEL4_PLAT=zynq7000` to target 32-bit Arm instead of x86-64 (`pc99`).

## Repository layout

| Path | Purpose |
| --- | --- |
| `sel4/tutorials-manifest.xml` | Pinned `repo` manifest for the tutorial sources |
| `scripts/sel4.sh` | Fetch, generate, build, simulate and check |
| `scripts/test.sh` | Fast checks of `sel4.sh` that need no Docker |
| `tutorials/<name>/` | Your tutorial solutions, copied over the generated tutorial before each build |
| `docs/` | Notes on running seL4 and on capabilities |
| `workspace/` | Downloaded sources and build output (ignored by git) |

## Notes

* The container runs as root, but `scripts/sel4.sh` hands `workspace/` and `tutorials/` back to your user when each command ends. If a run is killed part-way, some files may stay root-owned; `make clean` removes the generated ones.
* The image is amd64 only. On Apple Silicon it runs under emulation and builds are slow; GitHub Actions or Codespaces may be quicker.
