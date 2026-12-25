# Agent activity log

Shows what the AI agents working on this project are doing: which are running, which have stopped or need a person, and what they have spent. Prover runs and coding agents share one log. It is unrelated to the capability monitor in [`sandbox/`](../sandbox/), which controls agents running on seL4.

## Watching agents

```sh
make agents                              # agents active in the last day
python3 -m agentlog show <agent>         # one agent’s details and recent events
python3 -m agentlog status --check       # exit 1 if any listed agent needs attention
watch -n 5 make agents                   # live view
```

`status --json` gives the same data to other tools.

| State | Meaning | Needs attention |
| --- | --- | --- |
| `running` | Logged an event recently | No |
| `succeeded` | Finished normally | No |
| `waiting` | Its last event asked for a person | Yes |
| `silent` | No event for 10 minutes (change with `--silent-after`); it may be stuck, or killed on another machine | Yes |
| `died` | Its process on this machine ended without logging a result | Yes |
| `failed` | Finished with an error | Yes |
| `unreadable` | Its log has no valid events | Yes |

Agents whose last event is over a day old are hidden, and do not affect `--check`, unless they are waiting or unreadable. `--all` includes them.

## Recording activity

`python3 -m proofs.prover eval` logs itself. The whole run is one agent, and each parallel proof attempt is an event with its strategy, result, tokens and cost. An obligation that the run could not prove is logged as needing a human.

A coding agent records its own work:

```sh
python3 -m agentlog start --task "issue #24"               # prints the agent’s id
python3 -m agentlog note <agent> "stated THM-01"
python3 -m agentlog note <agent> "THM-01 looks false" --needs-human
python3 -m agentlog finish <agent> "opened a pull request"  # add --failed if it did not work
```

Python code that runs agents uses `AgentLog`:

```python
with AgentLog.start(kind="prover", task="...", pid=os.getpid()) as log:
    log.emit("progress", done=1, total=9)
```

## Where logs are kept

Each agent has one JSON Lines file in `workspace/agents/`, which git ignores. Worktrees of one checkout share the directory. Set `AGENTLOG_DIR` to use another, such as a shared filesystem. Nothing deletes old logs; remove the files when they are no longer needed.

## Limits

* Agents on machines with no shared filesystem, including separate cloud sessions, do not appear together.
* Coding agents appear only if they follow the instructions in [`AGENTS.md`](../AGENTS.md). The log is a record of what agents report and can be edited by them, so it is not a security control.
* Costs are zero unless the model’s prices are given to `eval` (`--llm-input-cost`, `--llm-output-cost`). The log reports spending and does not limit it.
* Messages are cut to 500 characters. Prompts and proof texts are not logged here; `eval --output` keeps the proof texts.
