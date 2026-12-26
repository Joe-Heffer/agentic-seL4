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
| Claude Code cloud sessions | Supported for building, booting and proof checking, with the same images and scripts. The Docker daemon has to be started in each session; see [Claude Code cloud sessions](#claude-code-cloud-sessions). |
| Real hardware | Needed only for the performance figures P1 and P2. They will use a [Raspberry Pi 4](proposals/performance-hardware.md), which is not set up yet. The `zynq7000` and `pc99` targets both simulate in QEMU. |

## How the pieces fit

1. `scripts/sel4.sh fetch` runs `repo init` against the upstream [sel4-tutorials-manifest](https://github.com/seL4/sel4-tutorials-manifest), then switches to the copy in `sel4/tutorials-manifest.xml`. Every project in that file is pinned to a commit, so a build today and a build in six months use the same sources. To upgrade, copy a newer `default.xml` from upstream over it.
2. `scripts/sel4.sh init <tut>` calls the tutorials’ own `init` script, which writes `workspace/<tut>/` (sources) and `workspace/<tut>_build/` (CMake build directory, `simulate` and `check` scripts). On the first run the generated C files are copied to `tutorials/<tut>/`.
3. `build`, `simulate` and `check` copy any changed C files from `tutorials/<tut>/` into `workspace/<tut>/` and run Ninja. `check` boots the image in QEMU and waits for the tutorial’s completion text, failing on a timeout or a known failure message.
4. `test-solution` runs upstream `test.py`, which builds and boots the official solution for every task in the tutorial. CI runs only a smoke test: `check capabilities --solution`, which builds and boots one official solution.

## Claude Code cloud sessions

Docker is installed in cloud sessions but its daemon is not running. An environment’s setup script runs before the session and cannot leave a background process behind, so start the daemon once per session, as root:

```sh
nohup dockerd >/tmp/dockerd.log 2>&1 &
timeout 30 sh -c 'until docker info >/dev/null 2>&1; do sleep 1; done'
```

`make check-proofs` then works as it is. The seL4 targets download sources from inside the container, and the session’s network proxy re-signs TLS with its own certificate authority, so `make fetch` fails with `CERTIFICATE_VERIFY_FAILED` unless the container is given that authority:

```sh
export SEL4_CA_BUNDLE=/root/.ccr/ca-bundle.crt
make fetch
make check-solution TUT=capabilities
```

When `SEL4_CA_BUNDLE` is set, `scripts/sel4.sh` mounts the file read-only and points Python, git and curl at it. If `HTTPS_PROXY` is also set, the container uses the host’s network, because the proxy listens on the loopback address. TLS verification stays on.

`make check TUT=capabilities` checks your own solution, so it fails until the exercise is solved. Use `check-solution` or `check-start` to test the set-up.

Measured on 2026-12-24 in a session with 4 CPUs and 15 GB of memory:

| Step | Time | Disk |
| --- | --- | --- |
| Pull `trustworthysystems/camkes` | 73 s | 9.2 GB |
| `make fetch` | 9 s | 167 MB |
| `make check TUT=capabilities` (first build and boot, unsolved exercise) | 14 s | about 50 MB with the row below |
| `make check-solution TUT=capabilities` (clean build and boot) | 19 s | included above |
| `make check-proofs`, including pulling `makarius/isabelle` | 74 s | 6.4 GB |

Images and `workspace/` are lost when the session’s container is reclaimed.

The SessionStart hook in `.claude/settings.json` runs `scripts/setup-env.sh`, which installs `pre-commit`, its Git hook and any missing linters. It also sets `SEL4_CA_BUNDLE`, so the `export` above is only needed where the hook has not run. The Docker daemon still has to be started by hand.

## The sandbox image

`make sandbox-check` builds the project’s own system from [`sandbox/`](../sandbox/README.md#the-sandbox-image) with the same container and pinned sources, boots it in QEMU and checks its output against `sandbox/system/check_texts.py`. `make sandbox-simulate` boots it interactively. Build output is in `workspace/sandbox_build/`.

`make sandbox-scenarios` builds a second image in `workspace/sandbox-scenarios_build/`, with the same monitor, and runs the [escape scenarios](../evaluation/README.md#results-on-sel4) on it. Once built, all of them take about 4 s with 4 CPUs.

`make sandbox-probes` uses the same image to report [what an agent can reach](../evaluation/baselines/README.md#boundary-probes) beyond its grants.

`make sandbox-agent` builds a third image in `workspace/sandbox-agent_build/` and lets a [language model drive the agent](../sandbox/README.md#the-agent-image). With a fixed script as the model it takes about 15 s, including the first build after the sources are fetched. With a hosted model in a cloud session, set `SEL4_CA_BUNDLE` as above, so that the container can reach the proxy.

### On AArch64

`SEL4_PLAT=bcm2711` builds the same three images for the board of the [reference design](spec/sandbox.md#kernel-configuration), a Raspberry Pi 4, and boots them on QEMU’s `raspi4b` machine:

```sh
SEL4_PLAT=bcm2711 make sandbox-check
SEL4_PLAT=bcm2711 make sandbox-scenarios
SEL4_PLAT=bcm2711 make sandbox-agent
```

The expected output and the recorded scenario results are the same files as for `pc99`. Build output is in `workspace/sandbox-bcm2711_build/` and so on. CI runs both platforms.

* **Kernel.** It has the board and hypervisor setting of `AARCH64_bcm2711_verified.cmake`. It is a debug kernel for 2 GB of memory, which is what QEMU’s machine has, so the seL4 proofs do not cover it.
* **Interrupts.** QEMU needs `-global arm_gic.has-security-extensions=on`. With hypervisor support, seL4 puts every interrupt in group 1 of the interrupt controller and sets the lowest enable bit. For a non-secure kernel on a controller with security extensions, that bit enables group 1. QEMU’s `raspi4b` has no such extensions, so the bit enables group 0 and no interrupt arrives, not even the timer’s.
* **Serial ports.** The kernel’s console is the board’s second UART. The line out of the system is the first, a PL011.

Nothing here has run on a board.

## Pinning the image

The workflow and scripts use `trustworthysystems/camkes:latest`, so the manifest pins the sources but not the toolchain. If an image update breaks a build, pin it by digest, for example `trustworthysystems/camkes@sha256:…`, in `.github/workflows/sel4-smoke.yml`, `.devcontainer/devcontainer.json` and the `SEL4_IMAGE` default in `scripts/sel4.sh`. `scripts/test.sh` fails if the three disagree.

## Known limits

* `fetch` runs `repo init` against upstream `master` to obtain the remote definitions, then switches to the vendored manifest. It needs network access to GitHub, and every project is still pinned.
* Only `.c` and `.h` files in `tutorials/<name>/` are copied over the generated tutorial. Later tutorials that need CAmkES or capDL files will need the pattern in `list_sources` widened.
* `zynq7000` can be selected with `SEL4_PLAT` but CI only covers `pc99`, so it is untested.
