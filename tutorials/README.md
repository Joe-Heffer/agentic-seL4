# Tutorial solutions

Each directory here holds your work on one seL4 tutorial: the C sources you edit. They are copied over the generated tutorial in `workspace/<name>/` before every build.

* `make init TUT=<name>` creates `tutorials/<name>/` from the tutorial’s starting state if it does not exist yet.
* Edit the files here, not in `workspace/`, which is disposable.
* `make check TUT=<name>` passes once the program prints the tutorial’s final completion text and nothing in the output signals an error: no unhandled fault, failed assertion, `ZF_LOGF` or other `ZF_LOG` message from your code, before or for a few seconds after the completion text. Kernel debug messages such as `<<seL4(CPU 0) ...>>` are allowed, because correct solutions print some.
* CI runs the same check for `capabilities` and `ipc`, once their directory contains a `.c` or `.h` file. Until then CI skips them with a notice. Add other tutorials to the matrix in `.github/workflows/sel4-tutorials.yml`.

Other files, such as notes in Markdown, can sit alongside the sources and are ignored by the build.

| Tutorial | Files to edit | Topics |
| --- | --- | --- |
| `capabilities` | `src/main.c` | CSpace, CNodes, `seL4_CNode_Copy`, `Delete`, `Revoke`, invoking caps |
| `ipc` | the client and server sources | Endpoints, badges via `seL4_CNode_Mint`, `Call`/`ReplyRecv`, message registers, cap transfer |
