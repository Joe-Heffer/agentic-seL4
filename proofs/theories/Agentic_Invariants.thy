(*
 * Invariant predicates corresponding to I2-I6 in docs/spec/sandbox.md.
 * Session Agentic_seL4 is checked with Isabelle2025-2 (quick_and_dirty=false).
 * THM-01 to THM-07 are proved in Agentic_Preservation.thy, and THM-12 in
 * Agentic_Dynamic_Flow.thy. THM-08 to THM-10, THM-13 and THM-14 use
 * Agentic_Flow_System.thy. The directory skeleton/ holds the start of THM-11.
 *)

theory Agentic_Invariants
  imports Agentic_Model
begin

section \<open>Capability derivation helpers\<close>

inductive descends :: "monitor_state \<Rightarrow> cap_id \<Rightarrow> cap_id \<Rightarrow> bool"
  for s :: monitor_state where
  descends_refl:
    "m_caps s cid = Some c \<Longrightarrow> descends s cid cid"
| descends_step:
    "\<lbrakk> m_caps s cid = Some c; c_parent c = Some pid; descends s pid root \<rbrakk>
     \<Longrightarrow> descends s cid root"

section \<open>Invariant predicates (I2 to I6)\<close>

(* I2: Every non-monitor capability descends from the monitor's original. *)
definition inv_cdt_revocable :: "monitor_state \<Rightarrow> bool" where
  "inv_cdt_revocable s \<equiv>
    \<forall>cid c. m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<longrightarrow>
      (\<exists>orig. m_originals s (c_obj c) = Some orig \<and> descends s cid orig)"

(* I3: No two live capabilities to the same object share a badge unless they
   descend from the same direct child of the monitor's original. *)
definition same_subtree :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> cap_id \<Rightarrow> cap_id \<Rightarrow> bool" where
  "same_subtree s oid a b \<equiv>
    \<exists>root r orig.
      m_originals s oid = Some orig \<and>
      m_caps s root = Some r \<and>
      c_parent r = Some orig \<and>
      descends s a root \<and>
      descends s b root"

definition inv_badge_unique :: "monitor_state \<Rightarrow> bool" where
  "inv_badge_unique s \<equiv>
    \<forall>id1 c1 id2 c2 b.
      m_caps s id1 = Some c1 \<and> m_caps s id2 = Some c2 \<and>
      c_obj c1 = c_obj c2 \<and>
      c_badge c1 = Some b \<and> c_badge c2 = Some b \<longrightarrow>
        id1 = id2 \<or> same_subtree s (c_obj c1) id1 id2"

(* I4: A capability never holds more rights than it was issued with, and is never
   issued with more than its parent was. *)
definition inv_rights_derived :: "monitor_state \<Rightarrow> bool" where
  "inv_rights_derived s \<equiv>
    (\<forall>cid c. m_caps s cid = Some c \<longrightarrow> c_rights c \<subseteq> c_issued c) \<and>
    (\<forall>cid c pid p.
      m_caps s cid = Some c \<and> c_parent c = Some pid \<and> m_caps s pid = Some p \<longrightarrow>
        c_issued c \<subseteq> c_issued p)"

(* Used by the frozen benchmark. The monitor does not maintain it: after a cut-off
   a copy in another domain may hold more than the capability it came from. *)
definition inv_rights_monotonic :: "monitor_state \<Rightarrow> bool" where
  "inv_rights_monotonic s \<equiv>
    \<forall>cid c pid p.
      m_caps s cid = Some c \<and> c_parent c = Some pid \<and> m_caps s pid = Some p \<longrightarrow>
        c_rights c \<subseteq> c_rights p"

(* I5: A non-monitor domain holds Write or Call only if its taint is admitted
   by the target object's clearance. *)
definition inv_flow_admissible :: "monitor_state \<Rightarrow> bool" where
  "inv_flow_admissible s \<equiv>
    \<forall>cid c obj pd.
      m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
      m_objects s (c_obj c) = Some obj \<and>
      m_pds s (c_holder c) = Some pd \<and>
      (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<longrightarrow>
        admits obj (p_taint pd)"

(* I6: Domain taint never decreases across a transition from s to s'. *)
definition inv_taint_monotonic :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "inv_taint_monotonic s s' \<equiv>
    \<forall>pd_name p. m_pds s pd_name = Some p \<longrightarrow>
      (\<exists>p'. m_pds s' pd_name = Some p' \<and> p_taint p \<subseteq> p_taint p')"

end
