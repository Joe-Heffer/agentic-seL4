# Capabilities and the capability derivation tree

Working notes for the capabilities and IPC tutorials. See the [seL4 Documentation Hub](https://docs.sel4.systems/) and [seL4 Tutorials](https://docs.sel4.systems/Tutorials/) for background, and check details against the [seL4 reference manual](https://sel4.systems/Info/Docs/seL4-manual-latest.pdf), chapter 3 (capability spaces), before relying on them.

## The CNode operations

All take a CNode capability to operate on, a slot index and a depth (the number of bits to resolve; `seL4_WordBits` for the root CNode in the tutorials).

| Call | Effect on the destination slot | Effect on the CDT |
| --- | --- | --- |
| `seL4_CNode_Copy(dest_root, dest_index, dest_depth, src_root, src_index, src_depth, rights)` | New capability to the same object, rights masked by `rights` | Derived from the source if the source is the original capability, untyped memory, or the capability on which an endpoint or notification badge was first set. A copy of any other copy is its sibling |
| `seL4_CNode_Mint(…, rights, badge)` | As Copy, and sets a badge on an endpoint or notification capability | Derived from the source |
| `seL4_CNode_Move` / `Mutate` | Capability moves to the new slot (`Mutate` takes no rights and refuses endpoint capabilities) | Position in the tree moves with it |
| `seL4_CNode_Delete(root, index, depth)` | Slot becomes empty | Removes that one capability; deleting the last capability to an object destroys the object |
| `seL4_CNode_Revoke(root, index, depth)` | The named capability stays | Deletes every capability derived from it |

## Why the CDT matters for agent safeguards

A supervisor that holds the original capability can hand an agent component a derived, rights-reduced and badged capability (via a per-grant intermediate slot the monitor keeps), and later call `Revoke` on the intermediate copy to remove the agent’s access—including any copies the agent made of it—while keeping its own original intact. This works for badged endpoint capabilities. Copies of a frame capability are siblings, so for shared buffers the monitor keeps every frame capability and gives the agent only a mapping ([sandbox specification](spec/sandbox.md#state-the-monitor-keeps)). The badge tells a server which client sent a message. Both properties are enforced by the kernel rather than by the agent’s cooperation.

```mermaid
flowchart TD
    Orig["Monitor original capability<br/>(full rights, unbadged)"] -->|"seL4_CNode_Copy<br/>(per-grant slot)"| Inter["Monitor intermediate copy<br/>(revoke target)"]
    Inter -. "seL4_CNode_Revoke deletes subtree" .-> AgentCap["Agent capability<br/>(badged, reduced rights)"]
    AgentCap -->|"seL4_CNode_Copy<br/>(by agent)"| Derived["Agent’s derived copy<br/>(also deleted on revoke)"]
```

## Experiments to try

1. In the capabilities tutorial, Copy the TCB capability into a free slot, then Copy that copy. Revoke the first copy and check with `seL4_TCB_SetPriority` (or by reading the error from another Copy into the same slot) which slots are now empty.
2. Mint two badged copies of an endpoint, give one to each of two clients and confirm the server sees the different badges. Revoke the unbadged original and observe what happens to the clients’ next `seL4_Call`.
3. Copy with reduced rights (for example without `seL4_CanWrite` on an endpoint) and confirm the kernel refuses the operation the right would have allowed.

---

**Navigation:** Previous: [Core concepts](concepts.md) | [Documentation hub](README.md) | Next: [Sandbox specification](spec/sandbox.md) | [Tutorials](../tutorials/README.md)
