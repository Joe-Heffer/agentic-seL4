# What each experiment must print, in order. Each line is a regular expression.
# scripts/check_run.py reads the names below without running this.
finish_completion_text = """result L1 capabilities besides the harness and fault endpoints: 0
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
result T1 frame sent over IPC survives revoking the copy it came from: 1
result T2 frame sent over IPC survives revoking the original: 0
result T3 badged endpoint sent over IPC survives revoking the intermediate: 0
result T4 revoking the original removes a mapping in use: 1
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
result W1 (at equal priority a domain runs between the monitor's calls: 1|not tested)
result W2 (steps it takes during five times as many calls at the top priority: 0|not tested)
result W3 (steps it takes while the monitor yields one priority above it: 0|not tested)
result W4 (yielding to a thread that never blocks gives the processor back: 1|not tested)
result W5 (buffer revoked without suspension: next access faults, the wipe holds: 1|not tested)
result W6 without suspension the caller gets the first reply: 1
result W7 and the server gets the call again: 0
result W8 a repeated call carries the same request number: 1
result N1 with only a separate CNode, copying its own capability fails: 1
result N2 control: it can receive one there if the sender has the grant right: 1
result S1 (stopped caller runs after the reply: 0|not MCS)
result S2 (once restored it gets the first reply: 1|not MCS)
result S3 (the server gets the same call twice: 0|not MCS)
result S4 (a held call can be answered after its reply object is used to receive: 0|not MCS)
result R1 (caller of a passive server runs after suspend and resume: 0|not MCS)
result R2 (the server had its scheduling context; given back, the caller goes on: 1|not MCS)
result R3 (deleting the reply object lets the caller run at once: 0|not MCS)
result R4 (but its context is back, so after suspend and resume it goes on: 1|not MCS)
experiment: done"""
start_completion_text = "experiment: "
