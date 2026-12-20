# Running seL4 for this project

## What the tutorials need

The tutorials are generated from templates, configured with CMake, built with Ninja and booted in QEMU. Building needs:

* a cross toolchain for the target (x86-64 for `pc99`, 32-bit Arm for `zynq7000`)
* CMake, Ninja, Python 3 and a set of Python packages (`sh`, `pexpect`, `jinja2`, `pyelftools` and others)
* the Haskell capDL tool, because the capabilities and IPC tutorials describe their initial state as a capDL specification
* Google’s `repo` tool to fetch the 16 repositories in the tutorials manifest
* `qemu-system-x86_64` or `qemu-system-arm`

The seL4 project publishes Docker images with all of this from [seL4-CAmkES-L4v-dockerfiles](https://github.com/seL4/seL4-CAmkES-L4v-dockerfiles). `trustworthysystems/sel4` covers plain seL4; `trustworthysystems/camkes` adds the capDL tool and CAmkES. The upstream tutorials CI uses an image built on `trustworthysystems/camkes`, so this repository uses that too.

## Options considered

| Option | Verdict |
| --- | --- |
| GitHub Actions, job running in `trustworthysystems/camkes` | Chosen for automated tests. This is how upstream tests the tutorials. QEMU uses software emulation (TCG), which is fast enough for these small images, and no KVM is needed. |
| Docker on your own machine | Chosen for interactive work. Same image, same scripts. |
| Dev container / GitHub Codespaces | Supported through `.devcontainer/`. Useful on Apple Silicon, where the amd64-only image runs slowly under emulation. |
| Installing the toolchain natively | Possible on Debian or Ubuntu, but it means reproducing the Docker image by hand, including a Haskell build of the capDL tool. Not worth it at this stage. |
| Claude Code cloud sessions | Not usable for building or booting in their current configuration: there is no Docker daemon, no QEMU and no package registry access. Code can be written there and tested by pushing to GitHub Actions. |
| Real hardware | Out of scope for now. The `zynq7000` and `pc99` targets both simulate in QEMU. |

## How the pieces fit

1. `scripts/sel4.sh fetch` runs `repo init` against the upstream [sel4-tutorials-manifest](https://github.com/seL4/sel4-tutorials-manifest), then switches to the copy in `sel4/tutorials-manifest.xml`. Every project in that file is pinned to a commit, so a build today and a build in six months use the same sources. To upgrade, copy a newer `default.xml` from upstream over it.
2. `scripts/sel4.sh init <tut>` calls the tutorials’ own `init` script, which writes `workspace/<tut>/` (sources) and `workspace/<tut>_build/` (CMake build directory, `simulate` and `check` scripts). On the first run the generated C files are copied to `tutorials/<tut>/`.
3. `build`, `simulate` and `check` copy any changed C files from `tutorials/<tut>/` into `workspace/<tut>/` and run Ninja. `check` boots the image in QEMU and waits for the tutorial’s completion text, failing on a timeout or a known failure message.
4. In CI, `test-solution` runs upstream `test.py`, which builds and boots the official solution for every task in the tutorial. This confirms the toolchain and sources work before your own code is judged.

## Pinning the image

The workflow and scripts use `trustworthysystems/camkes:latest`, so the manifest pins the sources but not the toolchain. If an image update breaks a build, pin it by digest, for example `trustworthysystems/camkes@sha256:…`, in `.github/workflows/sel4-tutorials.yml`, `.devcontainer/devcontainer.json` and the `SEL4_IMAGE` default in `scripts/sel4.sh`. `scripts/test.sh` fails if the three disagree.

## Known limits

* `fetch` runs `repo init` against upstream `master` to obtain the remote definitions, then switches to the vendored manifest. It needs network access to GitHub, and every project is still pinned.
* Only `.c` and `.h` files in `tutorials/<name>/` are copied over the generated tutorial. Later tutorials that need CAmkES or capDL files will need the pattern in `list_sources` widened.
* `zynq7000` can be selected with `SEL4_PLAT` but is not in the CI matrix, so it is untested.
* The tutorial list lives in the workflow matrix and in `tutorials/README.md`; keep them in step.
