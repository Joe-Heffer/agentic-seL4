(*
 * Platform state specification behind sandbox/monitor/include/agentic/platform.h.
 * Mirrors sandbox/tests/fake_platform.c and the kernel/server state abstracted
 * in Agentic_seL4.Agentic_Semantics.
 *)

theory Agentic_C_Plat
  imports
    AutoCorres2_Main.AutoCorres_Main
    Agentic_seL4.Agentic_Model
begin

text \<open>Fails unless AutoCorres2 was built for a 64-bit target (L4V\_ARCH=ARM64).\<close>

lemma target_is_64_bit: "LENGTH(addr_bitsize) = 64"
  by simp

record plat_state =
  plat_ok       :: bool
  plat_running  :: "32 word \<Rightarrow> bool"
  plat_contents :: "32 word \<Rightarrow> string"
  plat_queue    :: "32 word \<Rightarrow> (nat \<times> pd_id \<times> string) list"
  plat_inflight :: "32 word \<Rightarrow> (nat \<times> pd_id \<times> string) list"
  plat_access   :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word"

definition plat_do_suspend :: "32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_suspend pd ps = ps\<lparr>plat_running := (plat_running ps)(pd := False)\<rparr>"

definition plat_do_resume :: "32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_resume pd ps = ps\<lparr>plat_running := (plat_running ps)(pd := True)\<rparr>"

definition plat_do_map :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_map pd obj rights ps =
    ps\<lparr>plat_access := (plat_access ps)(obj := (plat_access ps obj)(pd := rights))\<rparr>"

definition plat_do_unmap :: "32 word \<Rightarrow> 32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_unmap pd obj ps =
    ps\<lparr>plat_access := (plat_access ps)(obj := (plat_access ps obj)(pd := 0))\<rparr>"

definition plat_do_wipe :: "32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_wipe obj ps =
    ps\<lparr>plat_contents := (plat_contents ps)(obj := '''')\<rparr>"

definition plat_do_ask_server ::
  "32 word \<Rightarrow> 32 word \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_ask_server ep badge drain abort ps =
    ps\<lparr>plat_queue := (plat_queue ps)(ep :=
         if drain then filter (\<lambda>(b', _, _). b' \<noteq> unat badge) (plat_queue ps ep)
         else plat_queue ps ep),
       plat_inflight := (plat_inflight ps)(ep :=
         if abort then filter (\<lambda>(b', _, _). b' \<noteq> unat badge) (plat_inflight ps ep)
         else plat_inflight ps ep)\<rparr>"

text \<open>
  Each platform call succeeds (returning 1 with the updated platform state) when
  plat_ok holds, and otherwise may either succeed or fail without modifying
  platform state (returning 0), matching platform.h.
\<close>
definition plat_outcome :: "plat_state \<Rightarrow> plat_state \<Rightarrow> (8 word \<times> plat_state) set" where
  "plat_outcome ps ps' \<equiv> if plat_ok ps then {(1, ps')} else {(1, ps'), (0, ps)}"

end
