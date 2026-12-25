# What each experiment must print, in order. Each line is a regular expression.
# scripts/check_run.py reads the names below without running this. It skips output
# that no line matches, so the last result line lists all of S1 to S3 for
# MCS. The debug kernel prints messages of its own between them.
finish_completion_text = r"""result L1 capabilities besides the harness and fault endpoints: 0
result L2 copy without a CNode capability fails as an invalid capability: 1
result L3 capabilities received without a CNode capability: 0
result L4 copy with a CNode capability works: 1
result L5 capabilities received with a CNode capability: 1
result D1 frame: copy of the intermediate copy survives its revocation: 1
result D2 frame: revoking the original leaves copies: 0
result D3 endpoint: copies left after revoking the badged intermediate: 0
result D4 endpoint: another client's capability survives: 1
result D5 endpoint: intermediate minted from a copy still revokes: 1
result B1 monitor sees what the agent wrote: 1
result B2 agent holds a capability to the buffer: 0
result B3 narrowed to read: read works: 1
result B4 narrowed to read: write faults: 1
result B5 mapped write-only: write faults: 1
result B6 after revoke: agent's read faults at the buffer: 1
result B7 granted again: contents: 0
result B8 after deleting the monitor's capability: read faults: 1
result C0 Rotate refuses an endpoint capability: 1
result C1 call through a capability without rights returns an error: 1
result C2 the copy made earlier still sends: 1
result C3 left after revoking the intermediate: 0
result C4 call through an empty slot returns the same error: 1
result M1 client with read receives another client's message: 1
result M2 capability issued for call also allows send: 1
result M3 message from a blocked sender arrives after revocation: 1
result M4 the same after CancelBadgedSends: 0
result M5 the cancelled sender tries again, fails and goes on: 1
result M6 the same after suspending the sender: 0
result M7 the server gets the same call twice: 1
result M8 the caller sees only the second reply: 1
result M9 without suspension a revoked caller still gets its reply: 1
result S( not MCS|1 stopped caller runs after the reply: 0[\s\S]*?result S2 once restored it gets the first reply: 1[\s\S]*?result S3 the server gets the same call twice: 0)
experiment: done"""
start_completion_text = "experiment: "
