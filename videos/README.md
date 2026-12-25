# Primer videos

Six short videos that explain the ideas behind this repository and how it applies them. They are for people who know roughly what an AI agent is and nothing about seL4 or formal proof. Together they last under nine minutes.

Each video answers one question and ends where the next begins, so they work best in order.

<!-- players -->[Watch them on the documentation site](https://joe-heffer.github.io/agentic-seL4/videos/).<!-- /players -->

| Part | Title | Question | Ideas introduced | Read next | Length |
| --- | --- | --- | --- | --- | --- |
| 1 | Why agents need a sandbox | What goes wrong? | Indirect prompt injection; assume the agent is hijacked | [Why seL4 for AI agents?](../docs/concepts.md#why-sel4-for-ai-agents) | 1:15 |
| 2 | Keys, not trust | What can hold a hijacked agent? | Microkernel, protection domain, capability, derivation tree | [Capabilities and the CDT](../docs/capabilities-and-cdt.md) | 1:22 |
| 3 | The keeper of the keys | How can permissions change while it runs? | Capability monitor, supervisor, the six operations, what is trusted | [Operations](../docs/spec/sandbox.md#operations) | 1:29 |
| 4 | You cannot unread a secret | What if it has already read something? | Taint, clearance, cut-off, sanitiser | [Dynamic permissions and taint](../docs/concepts.md#dynamic-permissions-monotonic-taint-and-sanitisation) | 1:27 |
| 5 | Taking a key back | What does revoking leave behind? | Clean-up protocol, badges, failing safely | [Clean-up protocol](../docs/spec/sandbox.md#revocation-clean-up-protocol-c2) | 1:27 |
| 6 | How do we know? | Why believe any of it? | Reference model, scenarios, Isabelle, non-interference, current status | [Progress report](../docs/project/progress.md) | 1:52 |

## Visual language

The same picture always means the same thing.

| Picture | Meaning |
| --- | --- |
| Yellow circle | The agent. It frowns when hijacked and closes its eyes when suspended |
| Pale room | A protection domain |
| Key | A capability. A number on its ring is a badge |
| Green slab | The seL4 kernel |
| Green square with a row of keys | The capability monitor |
| Lilac triangle | The supervisor |
| Magenta | Confidential data, and the taint it leaves on the agent. It also marks a hijacked agent’s attempts and any leak |

## What is left out

* Parts 1 to 5 describe the design. Only part 6 says how much of it is built and proved.
* “Key” hides the difference between tools and shared memory. On seL4 the agent gets a mapping of a buffer and no capability to it.
* Part 6 says “under stated conditions”. These are in the [proof specification](../docs/spec/proofs.md#permissions-that-change-after-boot-thm-12): among others, the schedule and the supervisor’s requests are the same in both systems, and timing is not covered.

## Changing a video

The narration and the drawing for each part are together in [`episodes/`](episodes/). Each beat has the words (`say`) and a function that draws them, timed by phrase: `b.at('cuts off')` is the moment that phrase is spoken. If the words change, the timing follows.

Part 6 quotes figures from [`progress.md`](../docs/project/progress.md) as of December 2026. Nothing checks them automatically. Update `episodes/6.js` when the number of scenarios or proved theorems changes.

```sh
./setup.sh                                                      # once: font, Python packages and offline voice
node build.mjs narration                                        # collect the words
build/venv/bin/python voice.py build/narration.json build       # time them against the recording (see below)
node build.mjs sheet 4                                          # contact sheet of part 4, to check the drawing
node build.mjs render 4                                         # build/out/4-….mp4, with captions
```

This needs Node.js, Python 3.11 or later, `ffmpeg`, and Playwright with Chromium where Node.js can find it. `voice.py` uses third-party packages, so it is kept out of `make test`.

### Voice and music

The recordings and music are not committed.

* **Narration** is a synthetic voice, “Alice” from [ElevenLabs](https://elevenlabs.io/) (model `eleven_v4`). Generate one recording for each part from the text in `build/narration.json`, with a blank line between beats and “S E L four” for seL4. Save it as `build/recorded/<n>.mp3`. Transcribe it with word timings (`eleven_scribe_v1`) and save the list of words as `build/recorded/<n>.words.json`. `voice.py` prints any difference between the script and what was heard.
* **Music** is an instrumental track made with [Suno](https://suno.com/), mixed quietly under the voice. Any file at `build/music.mp3` is used, and none is needed.
* **Without either account**, add `--local` to the `voice.py` command. [Kokoro-82M](https://huggingface.co/hexgrad/Kokoro-82M) (Apache-2.0) then speaks on your own machine.

### Putting a new version on the site

The videos are files in a [GitHub release](https://github.com/Joe-Heffer/agentic-seL4/releases), so that Git does not keep every version. The site build downloads them with `scripts/fetch-videos.sh`, which compares them with `SHA256SUMS`, and serves its own copy.

1. Copy the `.mp4` and `.vtt` files from `build/out/` to `docs-site/assets/videos/`, with a still from each as a `.jpg` of the same name. Git ignores the `.mp4` files there.
2. In that directory, run `sha256sum *.mp4 > SHA256SUMS`.
3. Create a release with a new tag, attach the six `.mp4` files, and set `VIDEOS_TAG` in `scripts/fetch-videos.sh`. Do this before merging, or the site build fails.
