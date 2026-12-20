# agentic-seL4

A sandbox for exploring safeguarded AI agents in environments based on the seL4 microkernel.

The first strand of work is the official [seL4 tutorials](https://github.com/seL4/sel4-tutorials), starting with **capabilities** and **IPC**, built and booted in QEMU.

## How it runs

Everything runs inside the official seL4 build image, `trustworthysystems/camkes` (cross-compilers, CMake, Ninja, QEMU, `repo`, capDL tool). Sources are fetched from a pinned manifest into `workspace/`, which is not committed. The manifest is vendored from upstream under its own BSD-2-Clause header; the rest of the repository is under the licence in `LICENSE`. See [docs/running-sel4.md](docs/running-sel4.md) for the reasoning.

* **GitHub Actions** (`sel4-tutorials.yml`) runs on pushes and pull requests that touch the scripts, manifest, `tutorials/`, `Makefile` or the workflow itself. It can also be started by hand. For each tutorial it builds and boots the official solution, then your solution from `tutorials/<name>/`. A tutorial whose directory is empty is skipped with a notice. Otherwise the job fails if the expected output never appears, or if the program hits a seL4 fault, a failed assertion or a fatal log message, including after the expected output.
* **Docker locally**: `make` targets wrap `docker run`.
* **Dev container or Codespaces**: `.devcontainer/` uses the same image.

## Quick start

```sh
make fetch                      # download the pinned seL4 sources (once)
make init TUT=capabilities      # generate the tutorial; copies src/main.c into tutorials/capabilities/
# edit tutorials/capabilities/src/main.c
make simulate TUT=capabilities  # build and boot in QEMU (quit with Ctrl-a then x)
make check TUT=capabilities     # build, boot and compare against the expected output
```

Other targets:

* `make check-start TUT=ipc` checks the unmodified starting code, which is meant to fail, so only its expected output is compared.
* `make check-solution TUT=ipc` runs the strict check against the official solution.
* `make solution TUT=ipc` puts the official solution in `workspace/ipc/`. Your copy is not touched.
* `make test-solution TUT=ipc` runs the upstream test of the official solution.
* `make shell` opens a shell in the build container.
* `make test` runs quick script checks, including that the Makefile and `sel4.sh` offer the same commands. No Docker or seL4 sources needed.

`scripts/sel4.sh help` lists every command. Set `SEL4_PLAT=zynq7000` for 32-bit Arm instead of x86-64 (`pc99`).

## Layout

| Path | Purpose |
| --- | --- |
| `sel4/tutorials-manifest.xml` | Pinned `repo` manifest for the tutorial sources |
| `scripts/sel4.sh` | Fetch, generate, build, simulate and check |
| `scripts/check_run.py` | Boots a built tutorial and decides pass or fail (stricter than upstream’s `check`) |
| `scripts/test.sh` | Fast checks of `sel4.sh` and `check_run.py` |
| `tutorials/<name>/` | Your solutions, copied over the generated tutorial before each build |
| `docs/` | Notes on running seL4 and on capabilities |
| `.github/workflows/` | Tutorial builds, Markdown and script linting, Dependabot auto-merge |
| `workspace/` | Downloaded sources and build output (git-ignored) |

## Notes

* The container runs as root, but `scripts/sel4.sh` returns ownership of `workspace/` and `tutorials/` to your user when each command ends. If a run is killed, some files may stay root-owned; `make clean` removes the generated ones.
* The image is amd64 only. On Apple Silicon it runs under emulation and is slow; Actions or Codespaces may be quicker.
