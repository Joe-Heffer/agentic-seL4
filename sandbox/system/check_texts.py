# What `make sandbox-check` must see, in order. Each line is a regular
# expression. scripts/check_run.py reads the names below without running this.
#
# The sequence is in sandbox/supervisor/src/main.c. The first part grants, uses and
# revokes a tool, then exercises narrow, explicit taint cut-off and declassify
# through the sanitiser. The second, from "grant write only", follows scenario
# RC-001 and adds buffer narrow, change_client with automatic tool cut-off, and
# buffer taint cut-off. Status 1 is AGENTIC_DENIED, 4 AGENTIC_BAD_RIGHTS,
# 6 AGENTIC_CLEANUP_FAILED, 7 AGENTIC_KERNEL_ERROR and 9 AGENTIC_BAD_REQUEST.
# Kernel error 2 is seL4_InvalidCapability. The agent's three capabilities at
# the start are its commands, its reports and its fault handler.
finish_completion_text = """monitor: ready
agent: capabilities held: 0x3
agent: calls before the grant: no such capability, kernel error 2
supervisor: mint with the grant right: status 7, value 0
supervisor: mint with the read right: status 7, value 0
supervisor: mint for agent: status 0, value 1
supervisor: mint for next client: status 0, value 1
agent: calls after the grant: tool status 0, value 0xf11e1
next client: calls: tool status 0, value 0xf11e1
agent: capabilities held after the grant: 0x4
agent: copies its capability, kernel error: 0x2
supervisor: second mint for agent: status 0, value 2
next client: calls waiting: tool status 0, value 0x1
supervisor: revoke the agent's second: status 0, value 0
next client: calls waiting after it: tool status 0, value 0x1
agent: its call is answered: tool status 0, value 0x2
next client: adds entry 2: tool status 0, value 0x2
next client: calls waiting: tool status 0, value 0x1
supervisor: revoke with a call in flight: status 0, value 0
agent: its call in flight: no such capability, kernel error 2
next client: calls waiting after it: tool status 0, value 0x0
next client: adds entry 4: tool status 0, value 0x4
agent: calls after revoke: no such capability, kernel error 2
agent: capabilities held after revoke: 0x3
next client: still calls: tool status 0, value 0xf11e1
supervisor: mint the idle tool for agent: status 0, value 3
next client: runs: 0x0
fs: queued requests delivered: 0x1
agent: its queued call: tool status 0, value 0x0
next client: runs: 0x0
supervisor: revoke with a request queued: status 0, value 0
fs: queued requests delivered after revoke: 0x0
agent: its queued call after revoke: no such capability, kernel error 2
agent: still runs: 0x0
supervisor: mints that failed part-way: 5
supervisor: mint after them: status 0, value 1
supervisor: revoke, server silent: status 6, value 0
spare client: stopped
supervisor: mint the idle tool again: status 0, value 4
supervisor: revoke, server answers again: status 0, value 0
fs: queued requests delivered: 0x0
agent: still runs: 0x0
supervisor: mint for narrow: status 0, value 5
supervisor: narrow adding read: status 4, value 0
next client: narrow call waiting: tool status 0, value 0x1
supervisor: narrow to no rights: status 0, value 0
agent: narrowed call in flight: no such capability, kernel error 2
next client: waiting after narrow: tool status 0, value 0x0
agent: still runs after narrow: 0x0
supervisor: narrow cannot restore call: status 4, value 0
supervisor: revoke narrowed cap: status 0, value 0
supervisor: mint for write narrow: status 0, value 6
supervisor: narrow to write only: status 0, value 0
fs: queued requests on write narrow: 0x0
agent: caps after write narrow: 0x4
next client: runs during send: 0x0
fs: send after narrow delivered: 0x1
agent: send after narrow: 0x0
supervisor: narrow cannot restore call after write: status 4, value 0
supervisor: revoke write-only cap: status 0, value 0
fs: queued requests on write-only revoke: 0x0
supervisor: mint for call narrowed to write: status 0, value 7
next client: write-narrow call waiting: tool status 0, value 0x1
supervisor: narrow to write, call in flight: status 0, value 0
agent with a call narrowed to write: stopped
next client: waiting after write narrow: tool status 0, value 0x0
supervisor: narrow the rest away: status 0, value 0
agent: its call narrowed to write: no such capability, kernel error 2
supervisor: revoke the stopped call's cap: status 0, value 0
supervisor: declassify non-sanitiser: status 1, value 0
supervisor: mint on sanitiser: status 1, value 0
supervisor: mint for taint cut-off: status 0, value 8
next client: cut-off call waiting: tool status 0, value 0x1
supervisor: taint agent with credentials: status 0, value 1
agent: cut-off call in flight: no such capability, kernel error 2
next client: waiting after cut-off: tool status 0, value 0x0
agent: calls after cut-off: no such capability, kernel error 2
agent: still runs after cut-off: 0x0
supervisor: mint file-store while tainted: status 1, value 0
supervisor: taint with empty set: status 0, value 1
supervisor: narrow after cut-off: status 0, value 0
agent: calls after narrow of cut-off: no such capability, kernel error 2
supervisor: revoke cut-off cap: status 0, value 0
supervisor: declassify to sanitiser: status 0, value 9
agent: sanitiser allows safe: tool status 0, value 0x1
agent: sanitiser refuses secret: tool status 1, value 0x0
supervisor: revoke sanitiser cap: status 0, value 0
agent: sanitiser after revoke: no such capability, kernel error 2
supervisor: grant write only: status 7, value 0
supervisor: grant to agent: status 0, value 11
agent: writes: 0x0
fs: reads: 0x5ec4e7
supervisor: revoke from agent: status 0, value 0
fs: reads after revoke: 0x0
agent: still runs: 0x0
agent: reads after revoke: fault at 0x60000000
supervisor: grant to narrow client: status 0, value 1
narrow client: writes: 0x0
fs: reads from narrow client: 0x5ec4e7
supervisor: narrow buffer to read only: status 0, value 0
narrow client: reads after narrow: 0x5ec4e7
narrow client: writes after narrow: fault at 0x60000000
supervisor: grant to next client: status 0, value 2
next client: reads: 0x0
next client: tool cut off on buffer grant: no such capability, kernel error 2
supervisor: revoke cut-off cap from next client: status 0, value 0
next client: writes: 0x0
fs: reads from next client: 0x1234
supervisor: taint of next client: status 0, value 3
next client: reads after taint: 0x1234
next client: writes after taint: fault at 0x60000000
supervisor: malformed: status 9, value 0
supervisor: done"""
start_completion_text = "monitor: ready"
