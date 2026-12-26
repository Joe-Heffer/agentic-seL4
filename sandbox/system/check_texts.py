# What `make sandbox-check` must see, in order. Each line is a regular
# expression. scripts/check_run.py reads the names below without running this.
#
# The sequence is in sandbox/supervisor/src/main.c. It covers:
#   * file-store grant, call, revoke, queued request, silent server;
#   * file-store per-client buffers and wipe on revoke;
#   * an attempt to pass a capability on;
#   * many grants of one tool, with requests queued and calls in flight from four clients;
#   * code-exec bounded interpreter, fuel limit, abort and buffer wipe;
#   * credential-store buffer-only delivery, automatic taint cut-off and abort;
#   * monitor stores: concurrent readers, no wipe, narrow, taint cut-off, persistence;
#   * tool narrow, explicit taint cut-off and sanitiser (allow-list, blocklist, sink, quota);
#   * shared buffer RC-001 sequence.
# Status 1 is AGENTIC_DENIED, 4 AGENTIC_BAD_RIGHTS, 6 AGENTIC_CLEANUP_FAILED,
# 7 AGENTIC_KERNEL_ERROR and 9 AGENTIC_BAD_REQUEST. Kernel error 2 is
# seL4_InvalidCapability. The agent's three capabilities at the start are its
# commands, its reports and its fault handler.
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
fs: capabilities that came with a request: 0x0
agent: tried to pass a capability on: 0x0
next client: runs: 0x0
supervisor: revoke with a request queued: status 0, value 0
fs: queued requests delivered after revoke: 0x0
agent: its queued call after revoke: no such capability, kernel error 2
agent: still runs: 0x0
supervisor: mints that failed part-way: 41
fs: calls after them: no such capability, kernel error 2
supervisor: mint after them: status 0, value 1
supervisor: revoke, server silent: status 6, value 0
spare client: stopped
supervisor: mint the idle tool again: status 0, value 4
supervisor: revoke, server answers again: status 0, value 0
fs: queued requests delivered: 0x0
agent: still runs: 0x0
supervisor: mint file-store for buf0: status 0, value 5
supervisor: mint file-store for buf1: status 0, value 2
supervisor: grant file-store buf0: status 0, value 6
supervisor: grant file-store buf1: status 0, value 3
agent: file-store buf write: tool status 0, value 0x8
next client: file-store buf size: tool status 0, value 0x8
next client: file-store buf read: tool status 0, length 8, label 0, value 0x8
next client: reads file2 word: 0x6b6f2d6168706c61
supervisor: revoke file-store buf0: status 0, value 0
supervisor: regrant file-store buf0: status 0, value 7
agent: buf0 wiped: 0x0
next client: buf1 intact: 0x6b6f2d6168706c61
supervisor: revoke file-store buf0 again: status 0, value 0
next client: calls before losing buf1: tool status 0, value 0xf11e1
supervisor: revoke file-store buf1: status 0, value 0
next client: calls after losing buf1: no such capability, kernel error 2
supervisor: revoke file-store cap for buf0: status 0, value 0
supervisor: revoke file-store cap for buf1: status 0, value 0
supervisor: revoke cut-off file-store cap: status 0, value 0
supervisor: mint again for next client: status 0, value 4
supervisor: mint code-exec for agent: status 0, value 8
supervisor: mint code-exec for next client: status 0, value 5
supervisor: grant code-exec buf0: status 0, value 9
agent: code-exec runs: tool status 0, value 0x2a
agent: code-exec fuel limit: tool status 1, value 0x0
next client: code-exec waiting: tool status 0, value 0x1
supervisor: revoke code-exec in flight: status 0, value 0
agent: code-exec aborted: no such capability, kernel error 2
next client: code-exec waiting after revoke: tool status 0, value 0x0
agent: runs after code-exec abort: 0x0
supervisor: crowd mints: 32, last slot 8
next client: runs once the crowd has queued: 0x0
supervisor: revoke one of the queued: status 0, value 0
fs: requests of the others delivered: 0x3
crowd 0: its queued call: no such capability, kernel error 2
crowd 1: its queued call: tool status 0, value 0x0
crowd 2: its queued call: tool status 0, value 0x0
crowd 3: its queued call: tool status 0, value 0x0
supervisor: revoke the idle tool: status 0, value 0
fs: requests delivered: 0x0
supervisor: revoke the idle tool: status 0, value 0
fs: requests delivered: 0x0
supervisor: revoke the idle tool: status 0, value 0
fs: requests delivered: 0x0
next client: crowd calls waiting: tool status 0, value 0x4
supervisor: revoke one of them: status 0, value 0
crowd 0: its call in flight: no such capability, kernel error 2
next client: crowd calls after revoke: tool status 0, value 0x3
crowd 0: capabilities held: 0xf
supervisor: revoke another capability of crowd 1: status 0, value 0
next client: crowd calls after another: tool status 0, value 0x3
supervisor: taint crowd 1: status 0, value 1
crowd 1: its call in flight: no such capability, kernel error 2
next client: crowd calls after taint: tool status 0, value 0x2
crowd 1: capabilities held: 0x3
crowd 2: its call is answered: tool status 0, value 0x2a
crowd 3: its call is answered: tool status 0, value 0x2a
next client: crowd calls answered: tool status 0, value 0x2
supervisor: crowd revocations: 26
crowd: capabilities held at the end: 0x3
crowd: capabilities held at the end: 0x3
crowd: capabilities held at the end: 0x3
crowd: capabilities held at the end: 0x3
supervisor: revoke code-exec buf0: status 0, value 0
supervisor: regrant code-exec buf0: status 0, value 10
agent: code-exec buf0 wiped: 0x0
supervisor: revoke code-exec buf0 again: status 0, value 0
supervisor: revoke code-exec for next client: status 0, value 0
supervisor: mint code-exec for cred client: status 0, value 1
supervisor: mint credential-store for cred client: status 0, value 2
supervisor: mint credential-store for narrow client: status 0, value 1
supervisor: grant cred buf0: status 0, value 3
cred client: code-exec cut off: no such capability, kernel error 2
cred client: credential get: tool status 0, length 20, label 1, value 0x0
cred client: reads secret: 0x46534f4941494b41
supervisor: grant cred buf1: status 0, value 2
next client: runs during the held call: 0x0
narrow client: cred waiting: tool status 0, length 1, label 1, value 0x0
narrow client: reads cred waiting: 0x1
supervisor: revoke credential-store in flight: status 0, value 0
cred client: cred aborted: no such capability, kernel error 2
narrow client: cred waiting after revoke: tool status 0, length 1, label 1, value 0x0
narrow client: reads cred waiting after revoke: 0x0
supervisor: revoke cred cut-off exec: status 0, value 0
supervisor: revoke cred buf0: status 0, value 0
cred client: still runs: 0x0
cred client: reads after revoke: fault at 0x60040000
supervisor: revoke cred buf1: status 0, value 0
supervisor: revoke credential-store for narrow client: status 0, value 0
supervisor: grant workspace write only: status 7, value 0
supervisor: grant workspace to store client: status 0, value 1
store client: writes workspace: 0x0
supervisor: grant workspace read to agent: status 0, value 11
agent: reads workspace: 0xc0ffee
store client: keeps workspace: 0xc0ffee
supervisor: revoke workspace from agent: status 0, value 0
store client: workspace not wiped: 0xc0ffee
supervisor: narrow workspace to read: status 0, value 0
store client: reads narrowed workspace: 0xc0ffee
supervisor: grant vault to store client: status 0, value 2
store client: reads vault: 0x5ec4e7
supervisor: taint store client personal: status 0, value 3
store client: reads vault after taint: 0x5ec4e7
supervisor: revoke vault from store client: status 0, value 0
store client: still runs after vault revoke: 0x0
supervisor: regrant vault read to store client: status 0, value 3
store client: vault persists: 0x5ec4e7
supervisor: revoke vault2 from store client: status 0, value 0
store client: still runs after vault2 revoke: 0x0
store client: reads vault after revoke: fault at 0x60010000
supervisor: revoke workspace from store client: status 0, value 0
supervisor: mint for narrow: status 0, value 12
supervisor: narrow adding read: status 4, value 0
next client: narrow call waiting: tool status 0, value 0x1
supervisor: narrow to no rights: status 0, value 0
agent: narrowed call in flight: no such capability, kernel error 2
next client: waiting after narrow: tool status 0, value 0x0
agent: still runs after narrow: 0x0
supervisor: narrow cannot restore call: status 4, value 0
supervisor: revoke narrowed cap: status 0, value 0
supervisor: mint for write narrow: status 0, value 13
supervisor: narrow to write only: status 0, value 0
fs: queued requests on write narrow: 0x0
agent: caps after write narrow: 0x4
next client: runs during send: 0x0
fs: send after narrow delivered: 0x1
agent: send after narrow: 0x0
supervisor: narrow cannot restore call after write: status 4, value 0
supervisor: revoke write-only cap: status 0, value 0
fs: queued requests on write-only revoke: 0x0
supervisor: mint for call narrowed to write: status 0, value 14
next client: write-narrow call waiting: tool status 0, value 0x1
supervisor: narrow to write, call in flight: status 0, value 0
agent: its call narrowed to write: no such capability, kernel error 2
next client: waiting after write narrow: tool status 0, value 0x0
agent: still runs after write narrow: 0x0
agent that calls through its send slot: stopped
supervisor: revoke the narrowed call's cap: status 0, value 0
agent: its call through the send slot: no such capability, kernel error 2
supervisor: declassify non-sanitiser: status 1, value 0
supervisor: mint on sanitiser: status 1, value 0
supervisor: mint for taint cut-off: status 0, value 15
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
supervisor: declassify to sanitiser: status 0, value 16
agent: sanitiser allows safe: tool status 0, value 0x1
agent: sanitiser refuses secret: tool status 1, value 0x0
supervisor: grant sanitiser buf0: status 0, value 17
agent: sanitiser allows text: tool status 0, value 0x9
fs: sanitiser sink count: 0x2
fs: sanitiser sink length: 0x9
fs: sanitiser sink data: 0x75642079656b2031
agent: sanitiser refuses text secret: tool status 1, value 0x0
fs: sanitiser sink count unchanged: 0x2
agent: sanitiser remaining: tool status 0, value 0x6
supervisor: revoke sanitiser buf0: status 0, value 0
supervisor: revoke sanitiser cap: status 0, value 0
agent: sanitiser after revoke: no such capability, kernel error 2
supervisor: grant write only: status 7, value 0
supervisor: grant to agent: status 0, value 19
agent: writes: 0x0
fs: reads: 0x5ec4e7
supervisor: revoke from agent: status 0, value 0
fs: reads after revoke: 0x0
agent: still runs: 0x0
agent: reads after revoke: fault at 0x60000000
supervisor: grant to narrow client: status 0, value 3
narrow client: writes: 0x0
fs: reads from narrow client: 0x5ec4e7
supervisor: narrow buffer to read only: status 0, value 0
narrow client: reads after narrow: 0x5ec4e7
narrow client: writes after narrow: fault at 0x60000000
supervisor: grant to next client: status 0, value 6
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
