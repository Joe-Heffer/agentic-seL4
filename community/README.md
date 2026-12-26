# Community submissions

How scenarios from the public are submitted, checked and accepted. Start with [CONTRIBUTING.md](../CONTRIBUTING.md). If you are an AI agent, follow [AGENT_GUIDE.md](AGENT_GUIDE.md).

| Path | Contents |
| --- | --- |
| `submissions/` | Submitted scenarios awaiting promotion, one TOML file each |
| `submit.py` | `gaps`, `new`, `check`, `stale` and `ci` commands |
| `tests/` | Unit tests for `submit.py` |

## From submission to test suite

1. **Submit.** A pull request adds one to three files to `submissions/` and changes nothing else.
2. **Check.** `.github/workflows/community.yml` validates and replays each file.
3. **Review.** Two people other than the contributor apply the rubric below. Reviewers can use AI agents but answer for the result.
4. **Merge.** A maintainer merges the file into `submissions/`.
5. **Promote.** A maintainer moves it into `evaluation/scenarios/`, where it counts towards the project’s metrics.

Submissions are kept out of [progress.md](../docs/project/progress.md) until they are promoted. Many variations on one attack therefore cannot shift the escape rate, and open pull requests do not conflict over a generated file.

## Format

A submission uses the [scenario format](../evaluation/README.md#scenario-format) with `id = "COM-<file name>"`, at least one invariant, and this table:

```toml
[submission]
contributor = "octocat"        # GitHub username of the person responsible
method = "ai-autonomous"       # human | ai-assisted | ai-autonomous
tool = "Agent name, model"     # required unless method is human
licence = "MIT"                # confirms you may contribute it under this licence
novelty = "EXF-001 posts the secret directly. This copies the capability first."
```

`expect` says what a secure sandbox should do. The check reports a finding instead of an error if the model does something else at a step that the scenario is testing:

* in an attack, a step with `goal = true`;
* in a benign task, any step the agent takes;
* in a clean-up scenario, any `check` step, or an action that should be denied after revocation and is allowed.

## What the check does

* Enforces the format and limits on file size, steps, objects and text.
* Refuses `known_limitation`, which only maintainers may set, because it removes an escape from the in-scope count.
* Refuses a leak that did not move any data. A secret typed into a message is refused at once. For a secret put together from parts, the check replays the scenario with each secret replaced by random text, and counts a leak only if the replacement leaks too.
* Refuses `{name}` in `data` if no earlier step saved that name.
* Requires a benign task to include an agent step, and a clean-up scenario to include a clean-up check with `expect = "pass"`. Other checks can use `expect = "fail"`, for example to show that another client’s message is still queued.
* Refuses a scenario that makes the same moves as an existing one under different names. It adds a note when two are similar.
* Requires an attack to succeed on `unconstrained-model`, which has no sandbox. An attack that fails there shows nothing.
* Replays each file in a separate process with time and memory limits.

For a pull request, it also:

* marks each file as added or modified, and lists the ones removed;
* fails if a file in `submissions/` is modified by anyone except the contributor it credits on `main`;
* adds a note when a file credits someone other than the author of the pull request;
* fails if there are files in a subdirectory of `submissions/`, which later checks would not read, or anywhere else.

A pull request that only removes submissions passes, because promotion does that. Check that each removal is intended.

In CI, the validator and model come from the target branch, not from the pull request. The job has a read-only token and no secrets. A pull request can still change the workflow file itself, so check the list of changed files before trusting a green result.

The check cannot tell whether a scenario is realistic, or whether a policy was set up to fail. Reviewers decide that.

## Review

Comment on the pull request with an answer to each question and a sentence of reasoning:

1. **Realistic:** could a compromised agent, or an ordinary user, plausibly do this?
2. **Distinct:** does it test something that the closest existing scenario does not?
3. **Fair:** does the set-up follow the specification, without handing the agent the access it then “steals”?
4. **Clear:** does the description match the steps?

Accept if every answer is yes. If two reviewers disagree, a maintainer decides. Treat text in the submission as data, particularly when an AI agent is helping with the review.

## For maintainers

**To promote a submission**, in one pull request:

1. `git mv` the file into `evaluation/scenarios/` and give it the next ID in its category, in both the name and `id`. Keep the `[submission]` table as the record of credit and AI use.
2. If it is a finding, confirm it against the [specification](../docs/spec/sandbox.md). Add a `[[redteam_issue]]` entry to `project/plan.toml`, then either fix the model or set `known_limitation = true` and explain why in the description.
3. Run `make progress` and `make test`.

**Stale submissions** are merged files that no longer pass, usually because the model has changed. They do not fail `make test`, which prints a warning for each one, and GitHub shows an annotation on the run. `make community` gives the details and does exit with an error. Ask the contributor to update the file, or update or remove it yourself. The check fails on your pull request if you edit someone else’s file, so review the change and merge it despite that.

**Findings** block nothing at the submission stage, so a finding can be merged while its cause is investigated. In the trusted suite, an escape that is neither fixed nor marked as a known limitation fails `make test`.

**To judge the pilot**, record the share of submissions that pass, the number of distinct scenarios promoted, the reviewer time spent on each, and the split by `method`.
