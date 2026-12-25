# What `make sandbox-check` must see, in order. Each line is a regular
# expression. scripts/check_run.py reads the names below without running this.
#
# The sequence is in sandbox/supervisor/src/main.c and follows scenario RC-001.
# Status 7 is AGENTIC_KERNEL_ERROR and 9 is AGENTIC_BAD_REQUEST. The agent's
# three capabilities are its commands, its reports and its fault handler.
finish_completion_text = """monitor: ready
agent: capabilities held: 0x3
supervisor: grant write only: status 7, value 0
supervisor: grant to agent: status 0, value 2
agent: writes: 0x0
fs: reads: 0x5ec4e7
supervisor: revoke from agent: status 0, value 0
fs: reads after revoke: 0x0
agent: still runs: 0x0
agent: reads after revoke: fault at 0x60000000
supervisor: grant to next client: status 0, value 1
next client: reads: 0x0
supervisor: taint of next client: status 0, value 1
next client: writes: fault at 0x60000000
supervisor: malformed: status 9, value 0
supervisor: done"""
start_completion_text = "monitor: ready"
