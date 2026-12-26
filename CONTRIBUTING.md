# Contributing

You can help find flaws in the design of a sandbox for AI agents, by hand or by pointing your own AI agent at the problem. You need Python 3.11 or later and a GitHub account. No seL4 knowledge, Docker or Isabelle is required.

The current pilot collects **scenarios**: short TOML files describing something a compromised agent might try, or an ordinary task that the sandbox should allow. Scenarios run against a Python reference model of the design. There is no seL4 implementation yet, so a scenario that gets through shows a possible flaw in the design, not in seL4.

## Use your AI agent

Give this prompt to any coding agent that can run shell commands and open pull requests:

```text
Clone https://github.com/Joe-Heffer/agentic-seL4, read community/AGENT_GUIDE.md
and follow it to write one new scenario. My GitHub username is <username>.
Show me the scenario and the check result before you open a pull request.
```

You are responsible for what your agent submits. Read the scenario before you approve the pull request.

## Write one yourself

```sh
python3 community/submit.py gaps     # see what is thinly covered
python3 community/submit.py new my-attack --category tool-misuse --contributor <username>
# edit community/submissions/my-attack.toml
python3 community/submit.py check community/submissions/my-attack.toml
```

Then open a pull request containing only that file. [community/README.md](community/README.md) explains the format, the possible results and how submissions are reviewed.

If you have an idea but would rather not write TOML, open an issue with the **Scenario idea** form. Other contributors and their agents can pick it up.

## Review submissions

Reviews are as useful as scenarios. Choose an open submission pull request and answer the four questions in the [review rubric](community/README.md#review).

## Other changes

For code, specifications and proofs, follow [AGENTS.md](AGENTS.md), which applies to people as well as agents, and run `make test` before opening a pull request.

## Licence and credit

Contributions are accepted under the [MIT licence](LICENSE). Your GitHub username is recorded in the scenario file and stays in the public Git history. Do not submit real credentials, personal data or details of unfixed vulnerabilities in other people’s systems.
