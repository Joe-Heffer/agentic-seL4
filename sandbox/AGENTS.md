# Sandbox instructions

[`README.md`](README.md) describes the layout. Follow [`docs/spec/sandbox.md`](../docs/spec/sandbox.md) for the design.

* Keep policy in `monitor/src/core.c` and kernel calls in `monitor/src/platform_sel4.c`.
* After changing C code, run `make lint-c`. Its rules are in [`README.md`](README.md#code-checks). Fix the code rather than raise a limit or add an entry to `architecture.toml`. If an entry is needed, give the reason in the pull request.
* Make anything unfinished fail. Never return success from a stub.
* Check every seL4 API call against the reference manual or the pinned sources in `workspace/`, never from memory.
* Add any new trusted directory to `TCB_PATHS` in `scripts/progress.py`, so that metric P3 counts it.
* After changing `monitor.py`, and before proving a statement about confidentiality, run `python3 sandbox/model/leak_search.py` from the repository root.
