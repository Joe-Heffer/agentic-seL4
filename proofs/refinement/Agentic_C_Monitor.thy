(*
 * Parse and abstract sandbox/monitor/src/core.c with AutoCorres2, and declare
 * specifications for the ten platform.h boundary functions over plat_state.
 *)

theory Agentic_C_Monitor
  imports
    Agentic_C_Plat
begin

include_C_file "c-include/stdbool.h" for "core.c"
include_C_file "c-include/stdint.h" for "core.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "core.c"
include_C_file "../../sandbox/monitor/include/agentic/core.h" for "core.c"
include_C_file "../../sandbox/monitor/include/agentic/platform.h" for "core.c"

setup \<open>
let
  open AstDatatype
  val deps = prototype_pure_dependencies
    |> map_read (map_global_vars (K (Symuset.make [phantom_machine_state])))
    |> map_write (map_global_vars (K (Symuset.make [phantom_machine_state])))
in
  fold (fn name => IsarInstall.add_prototype_dependencies "core.c" (name, deps))
    ["agentic_plat_suspend",
     "agentic_plat_resume",
     "agentic_plat_install",
     "agentic_plat_revoke",
     "agentic_plat_narrow",
     "agentic_plat_cut_off",
     "agentic_plat_map",
     "agentic_plat_unmap",
     "agentic_plat_wipe",
     "agentic_plat_ask_server"]
end
\<close>

new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "c-include"

install_C_file "../../sandbox/monitor/src/core.c" [machinety=plat_state]

init-autocorres [
  addressable_fields = agentic_monitor_C.pds_C agentic_monitor_C.objects_C agentic_pd_C.caps_C
] "core.c"

(* Platform boundary specifications (sandbox/monitor/include/agentic/platform.h). *)

overloading agentic_plat_suspend_body \<equiv> agentic_plat_suspend_body
begin
definition
  "agentic_plat_suspend_body \<equiv>
    exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
      (\<lambda>s. clookup 0 (locals s))
      (\<lambda>(pd::32 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>ps. plat_outcome ps (plat_do_suspend pd ps)))
      (\<lambda>upd. locals_update (cupdate 1 upd))"
end
declare_prototype agentic_plat_suspend_body_def by read_write_confined

overloading agentic_plat_resume_body \<equiv> agentic_plat_resume_body
begin
definition
  "agentic_plat_resume_body \<equiv>
    exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
      (\<lambda>s. clookup 0 (locals s))
      (\<lambda>(pd::32 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>ps. plat_outcome ps (plat_do_resume pd ps)))
      (\<lambda>upd. locals_update (cupdate 1 upd))"
end
declare_prototype agentic_plat_resume_body_def by read_write_confined

overloading agentic_plat_install_body \<equiv> agentic_plat_install_body
begin
definition
  "agentic_plat_install_body \<equiv>
    exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
      (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s),
            clookup 3 (locals s), clookup 4 (locals s)))
      (\<lambda>(holder::32 word, slot::32 word, obj::32 word, rights::32 word, badge::32 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>ps. plat_outcome ps ps))
      (\<lambda>upd. locals_update (cupdate 5 upd))"
end
declare_prototype agentic_plat_install_body_def by read_write_confined

overloading agentic_plat_revoke_body \<equiv> agentic_plat_revoke_body
begin
definition
  "agentic_plat_revoke_body \<equiv>
    exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
      (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
      (\<lambda>(holder::32 word, slot::32 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>ps. plat_outcome ps ps))
      (\<lambda>upd. locals_update (cupdate 2 upd))"
end
declare_prototype agentic_plat_revoke_body_def by (read_write_confined?)

overloading agentic_plat_narrow_body \<equiv> agentic_plat_narrow_body
begin
definition
  "agentic_plat_narrow_body \<equiv>
    exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
      (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
      (\<lambda>(holder::32 word, slot::32 word, rights::32 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>ps. plat_outcome ps ps))
      (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype agentic_plat_narrow_body_def by (read_write_confined?)

overloading agentic_plat_cut_off_body \<equiv> agentic_plat_cut_off_body
begin
definition
  "agentic_plat_cut_off_body \<equiv>
    exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
      (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
      (\<lambda>(holder::32 word, slot::32 word, rights::32 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>ps. plat_outcome ps ps))
      (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype agentic_plat_cut_off_body_def by read_write_confined

overloading agentic_plat_map_body \<equiv> agentic_plat_map_body
begin
definition
  "agentic_plat_map_body \<equiv>
    exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
      (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
      (\<lambda>(pd::32 word, obj::32 word, rights::32 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>ps. plat_outcome ps (plat_do_map pd obj rights ps)))
      (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype agentic_plat_map_body_def by read_write_confined

overloading agentic_plat_unmap_body \<equiv> agentic_plat_unmap_body
begin
definition
  "agentic_plat_unmap_body \<equiv>
    exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
      (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
      (\<lambda>(pd::32 word, obj::32 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>ps. plat_outcome ps (plat_do_unmap pd obj ps)))
      (\<lambda>upd. locals_update (cupdate 2 upd))"
end
declare_prototype agentic_plat_unmap_body_def by read_write_confined

overloading agentic_plat_wipe_body \<equiv> agentic_plat_wipe_body
begin
definition
  "agentic_plat_wipe_body \<equiv>
    exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
      (\<lambda>s. clookup 0 (locals s))
      (\<lambda>(obj::32 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>ps. plat_outcome ps (plat_do_wipe obj ps)))
      (\<lambda>upd. locals_update (cupdate 1 upd))"
end
declare_prototype agentic_plat_wipe_body_def by read_write_confined

overloading agentic_plat_ask_server_body \<equiv> agentic_plat_ask_server_body
begin
definition
  "agentic_plat_ask_server_body \<equiv>
    exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
      (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s),
            clookup 3 (locals s)))
      (\<lambda>(ep::32 word, badge::32 word, drain::8 word, abort::8 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>ps. plat_outcome ps (plat_do_ask_server ep badge (drain \<noteq> 0) (abort \<noteq> 0) ps)))
      (\<lambda>upd. locals_update (cupdate 4 upd))"
end
declare_prototype agentic_plat_ask_server_body_def by read_write_confined

autocorres [ts_rules = nondet] "core.c"

end
