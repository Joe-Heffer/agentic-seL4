(*
 * SKELETON, never checked by Isabelle. First step towards THM-11: read the
 * monitor's C core into Isabelle and abstract it with AutoCorres.
 *
 * Still to come:
 *  1. An abstraction from the C state to monitor_state (Agentic_Semantics).
 *  2. For each operation, a proof that the C function does what the abstract
 *     step does, assuming that each function in platform.h meets its comment.
 *  3. An interpretation of monitor_implementation (Agentic_Refinement), which
 *     turns those proofs into THM-11.
 *)

theory Agentic_C_Monitor
  imports "AutoCorres.AutoCorres"
begin

external_file "../../sandbox/monitor/include/agentic/monitor.h"
external_file "../../sandbox/monitor/include/agentic/core.h"
external_file "../../sandbox/monitor/include/agentic/platform.h"
external_file "../../sandbox/monitor/src/core.c"

new_C_include_dir "../../sandbox/monitor/include"

install_C_file "../../sandbox/monitor/src/core.c"

autocorres "../../sandbox/monitor/src/core.c"

end
