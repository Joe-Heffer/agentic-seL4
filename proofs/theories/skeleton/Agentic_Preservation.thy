(*
 * SKELETON. THM-01 to THM-07: the monitor's invariants hold in every state it
 * can reach. Each sorry is a leaf to be proved. The theorems at the end are
 * already derived from the leaves.
 *)

theory Agentic_Preservation
  imports Agentic_seL4.Agentic_Semantics Agentic_seL4.Agentic_Invariants
begin

section \<open>Reachable states\<close>

text \<open>The static system description registers objects. Operations follow.\<close>

inductive booted :: "monitor_state \<Rightarrow> bool" where
  booted_init: "booted init_state"
| booted_add: "\<lbrakk> booted s; add_object ob s = Some s' \<rbrakk> \<Longrightarrow> booted s'"

definition reachable :: "monitor_state \<Rightarrow> bool" where
  "reachable s \<equiv> \<exists>b. booted b \<and> steps b s"

section \<open>The invariant that is carried through every step\<close>

text \<open>
  I5 for the rights a domain can use. Call has no meaning on a buffer or store,
  so only Write counts there. The predicate inv_flow_admissible counts Call on
  memory as well, and call_on_memory_breaks_I5 below shows that the monitor does
  not maintain that version.
\<close>

definition usable_outbound :: "obj_state \<Rightarrow> cap \<Rightarrow> bool" where
  "usable_outbound ob c \<equiv>
    if o_kind ob = Buffer \<or> o_kind ob = Store then Write \<in> c_rights c
    else Write \<in> c_rights c \<or> Call \<in> c_rights c"

definition inv_outbound_admissible :: "monitor_state \<Rightarrow> bool" where
  "inv_outbound_admissible s \<equiv>
    \<forall>cid c ob pd.
      m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
      m_objects s (c_obj c) = Some ob \<and> m_pds s (c_holder c) = Some pd \<and>
      usable_outbound ob c \<longrightarrow> admits ob (p_taint pd)"

definition inv_buffer_mapped :: "monitor_state \<Rightarrow> bool" where
  "inv_buffer_mapped s \<equiv>
    \<forall>oid ob p.
      m_objects s oid = Some ob \<and> o_kind ob = Buffer \<and> p \<in> o_mapped ob \<and>
      p \<noteq> monitor_pd \<and> p \<notin> server_set ob \<longrightarrow> has_rw_cap s p oid"

definition core_inv :: "monitor_state \<Rightarrow> bool" where
  "core_inv s \<equiv>
    wf_state s \<and> inv_cdt_revocable s \<and> inv_badge_unique s \<and>
    inv_rights_monotonic s \<and> inv_outbound_admissible s \<and> inv_buffer_mapped s"

section \<open>Leaves: helper functions\<close>

lemma ensure_pd_core: "core_inv s \<Longrightarrow> core_inv (ensure_pd p s)"
  sorry

lemma revoke_tree_core:
  "\<lbrakk> core_inv s; m_caps s cid = Some c; c_holder c \<noteq> monitor_pd \<rbrakk> \<Longrightarrow> core_inv (revoke_tree cid s)"
  sorry

lemma narrow_cap_core:
  "\<lbrakk> core_inv s; m_caps s (c_id c) = Some c; c_holder c \<noteq> monitor_pd; rs \<subseteq> c_rights c \<rbrakk>
   \<Longrightarrow> core_inv (narrow_cap c rs s)"
  sorry

text \<open>I5 fails while the cut-off loop runs and holds again when it ends.\<close>

lemma do_taint_core: "core_inv s \<Longrightarrow> core_inv (do_taint p l s)"
  sorry

section \<open>Leaves: one lemma for each action\<close>

lemma booted_core_init: "core_inv init_state"
  sorry

lemma booted_core_add: "\<lbrakk> core_inv s; add_object ob s = Some s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma grant_core: "\<lbrakk> core_inv s; step s (OpGrant r h x rs) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma mint_core: "\<lbrakk> core_inv s; step s (OpMint r h x rs b) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma declassify_core: "\<lbrakk> core_inv s; step s (OpDeclassify r h x b) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma narrow_core: "\<lbrakk> core_inv s; step s (OpNarrow r cid rs) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma revoke_core:
  assumes "core_inv s" "step s (OpRevoke r cid) s'"
  shows "core_inv s'"
  using assms revoke_tree_core
  by (auto simp: step_def exec_action_def split: if_splits option.splits)

lemma taint_core:
  assumes "core_inv s" "step s (OpTaint r h l) s'"
  shows "core_inv s'"
  using assms do_taint_core
  by (auto simp: step_def exec_action_def Let_def split: if_splits option.splits)

lemma read_core:
  assumes "core_inv s" "step s (ActRead h cid) s'"
  shows "core_inv s'"
  using assms do_taint_core
  by (auto simp: step_def exec_action_def split: if_splits option.splits)

lemma write_core: "\<lbrakk> core_inv s; step s (ActWrite h cid d) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma call_core: "\<lbrakk> core_inv s; step s (ActCall h cid d hold) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma send_core: "\<lbrakk> core_inv s; step s (ActSend h cid d) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma copy_core: "\<lbrakk> core_inv s; step s (ActCopy h cid rs) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma transfer_core: "\<lbrakk> core_inv s; step s (ActTransfer h cid via q) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma process_core: "\<lbrakk> core_inv s; step s (SrvProcess x) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma reply_core: "\<lbrakk> core_inv s; step s (SrvReply x) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  sorry

lemma step_grows_taint: "step s a s' \<Longrightarrow> inv_taint_monotonic s s'"
  sorry

section \<open>Clean-up after lost rights (I7)\<close>

text \<open>
  This covers revoke, narrow and the cut-off when a taint rises, because it speaks of
  every capability that lost rights in a step, whatever the reason.
\<close>

definition lost :: "cap \<Rightarrow> monitor_state \<Rightarrow> right set" where
  "lost c s' \<equiv> c_rights c - (case m_caps s' (c_id c) of None \<Rightarrow> {} | Some c' \<Rightarrow> c_rights c')"

definition cleaned :: "cap \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "cleaned c s' \<equiv> \<forall>ob. m_objects s' (c_obj c) = Some ob \<longrightarrow>
    (o_kind ob = Buffer \<and> lost c s' \<inter> {Read, Write} \<noteq> {} \<longrightarrow>
       (has_rw_cap s' (c_holder c) (c_obj c) \<or> c_holder c \<notin> o_mapped ob) \<and>
       (o_mapped ob \<subseteq> server_set ob \<longrightarrow> o_contents ob = '''')) \<and>
    (o_kind ob \<in> {Tool, Sanitiser} \<longrightarrow> (\<forall>b. c_badge c = Some b \<longrightarrow>
       (Write \<in> lost c s' \<and> \<not> has_badge_right s' (c_obj c) b Write \<longrightarrow>
          b \<notin> fst ` set (o_queue ob)) \<and>
       (Call \<in> lost c s' \<and> \<not> has_badge_right s' (c_obj c) b Call \<longrightarrow>
          b \<notin> fst ` set (o_inflight ob))))"

lemma step_cleans:
  "\<lbrakk> core_inv s; step s a s'; m_caps s cid = Some c \<rbrakk> \<Longrightarrow> cleaned c s'"
  sorry

text \<open>A revoked capability and everything derived from it are gone.\<close>

lemma revoke_removes_tree:
  "\<lbrakk> core_inv s; step s (OpRevoke r cid) s'; descends s c cid \<rbrakk> \<Longrightarrow> m_caps s' c = None"
  sorry

section \<open>Derived: the invariant holds in every reachable state\<close>

lemma booted_core: "booted s \<Longrightarrow> core_inv s"
  by (induction rule: booted.induct) (auto intro: booted_core_init booted_core_add)

lemma step_core:
  assumes "core_inv s" "step s a s'"
  shows "core_inv s'"
  using assms
  by (cases a)
    (auto intro: grant_core mint_core narrow_core revoke_core taint_core declassify_core
      read_core write_core call_core send_core copy_core transfer_core process_core reply_core)

lemma steps_core: "steps s s' \<Longrightarrow> core_inv s \<Longrightarrow> core_inv s'"
  by (induction rule: rtranclp_induct) (auto intro: step_core)

lemma reachable_core: "reachable s \<Longrightarrow> core_inv s"
  unfolding reachable_def using booted_core steps_core by blast

lemma reachable_steps: "reachable s \<Longrightarrow> steps s s' \<Longrightarrow> reachable s'"
  unfolding reachable_def by (blast intro: rtranclp_trans)

section \<open>THM-01 to THM-07\<close>

definition uses :: "action \<Rightarrow> (pd_id \<times> cap_id) set" where
  "uses a \<equiv> case a of
      ActRead h c \<Rightarrow> {(h, c)} | ActWrite h c _ \<Rightarrow> {(h, c)} | ActCall h c _ _ \<Rightarrow> {(h, c)}
    | ActSend h c _ \<Rightarrow> {(h, c)} | ActCopy h c _ \<Rightarrow> {(h, c)}
    | ActTransfer h c via _ \<Rightarrow> {(h, c), (h, via)} | _ \<Rightarrow> {}"

theorem cspace_confinement:
  assumes "step s a s'" "(h, cid) \<in> uses a"
  shows "\<exists>c. m_caps s cid = Some c \<and> c_holder c = h"
  using assms unfolding step_def uses_def exec_action_def
  by (cases a) (auto split: if_splits option.splits)

theorem cdt_revocability: "reachable s \<Longrightarrow> inv_cdt_revocable s"
  using reachable_core core_inv_def by blast

theorem badge_uniqueness: "reachable s \<Longrightarrow> inv_badge_unique s"
  using reachable_core core_inv_def by blast

theorem rights_monotonic: "reachable s \<Longrightarrow> inv_rights_monotonic s"
  using reachable_core core_inv_def by blast

text \<open>THM-05, restricted to usable rights. See usable_outbound.\<close>

theorem outbound_admissibility: "reachable s \<Longrightarrow> inv_outbound_admissible s"
  using reachable_core core_inv_def by blast

theorem taint_monotonic: "steps s s' \<Longrightarrow> inv_taint_monotonic s s'"
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by (simp add: inv_taint_monotonic_def)
next
  case (step y z)
  from step.hyps(2) have "inv_taint_monotonic y z" using step_grows_taint by blast
  with step.IH show ?case unfolding inv_taint_monotonic_def by (meson subset_trans)
qed

theorem revocation_cleanup:
  assumes "reachable s" "step s a s'"
  shows "m_caps s cid = Some c \<Longrightarrow> cleaned c s'"
    and "a = OpRevoke r cid \<Longrightarrow> descends s d cid \<Longrightarrow> m_caps s' d = None"
  using assms reachable_core step_cleans revoke_removes_tree by blast+

section \<open>THM-05 as the specification words it is false\<close>

definition a_store :: obj_state where
  "a_store \<equiv> \<lparr>o_name = ''store'', o_kind = Store, o_label = {}, o_clearance = None,
    o_external = False, o_contents = '''', o_response = '''', o_server = None, o_sink = None,
    o_filter = \<lambda>_. True, o_mapped = {}, o_queue = [], o_inflight = [], o_received = []\<rparr>"

lemma steps_exec: "exec_action a s = Some (v, s') \<Longrightarrow> steps s' t \<Longrightarrow> steps s t"
  by (rule converse_rtranclp_into_rtranclp) (auto simp: step_def)

lemma reachable_exec: "reachable s \<Longrightarrow> exec_action a s = Some (v, s') \<Longrightarrow> reachable s'"
  using reachable_steps steps_exec by blast

lemma call_on_memory_breaks_I5: "\<exists>s. reachable s \<and> \<not> inv_flow_admissible s"
proof -
  let ?s0 = "the (add_object a_store init_state)"
  let ?s1 = "snd (the (exec_action (OpTaint monitor_pd ''p'' {''a''}) ?s0))"
  let ?s2 = "snd (the (exec_action (OpGrant monitor_pd ''p'' ''store'' {Call}) ?s1))"
  note defs = add_object_def a_store_def init_state_def exec_action_def do_taint_def ensure_pd_def
    monitor_pd_def new_cap_def map_buffer_if_rw_def taint_cut_one_def Let_def
  have 0: "add_object a_store init_state = Some ?s0" by (simp add: defs)
  have "reachable ?s0"
    unfolding reachable_def using booted_add[OF booted_init 0] by blast
  moreover have 1: "exec_action (OpTaint monitor_pd ''p'' {''a''}) ?s0 = Some (RetLabel {''a''}, ?s1)"
    by (simp add: defs)
  moreover have 2: "exec_action (OpGrant monitor_pd ''p'' ''store'' {Call}) ?s1 = Some (RetCap 2, ?s2)"
    by (simp add: defs)
  ultimately have "reachable ?s2" using reachable_exec by blast
  moreover have "\<not> inv_flow_admissible ?s2"
    unfolding inv_flow_admissible_def not_all
    by (rule exI[of _ 2]) (simp add: defs admits_def eff_clearance_def)
  ultimately show ?thesis by blast
qed

section \<open>Non-vacuity witnesses\<close>

text \<open>
  One run serves all three. A domain gets a tool capability, queues a message, is
  tainted but keeps the capability because the tool admits every label, and then
  has it revoked.
\<close>

definition a_tool :: obj_state where
  "a_tool \<equiv> a_store\<lparr>o_name := ''tool'', o_kind := Tool\<rparr>"

definition n0 :: monitor_state where "n0 \<equiv> the (add_object a_tool init_state)"


definition n_tool :: "(badge \<times> pd_id \<times> string) list \<Rightarrow> obj_state" where
  "n_tool q \<equiv> a_tool\<lparr>o_queue := q\<rparr>"

definition n_caps :: "cap_id \<rightharpoonup> cap" where
  "n_caps \<equiv> [1 \<mapsto> \<lparr>c_id = 1, c_holder = monitor_pd, c_obj = ''tool'', c_rights = UNIV, c_badge = None, c_parent = None\<rparr>]"

definition n_cap :: cap where
  "n_cap \<equiv> \<lparr>c_id = 2, c_holder = ''p'', c_obj = ''tool'', c_rights = {Write}, c_badge = Some 7, c_parent = Some 1\<rparr>"

definition n_state :: "(badge \<times> pd_id \<times> string) list \<Rightarrow> label \<Rightarrow> monitor_state" where
  "n_state q l \<equiv> \<lparr>m_objects = [''tool'' \<mapsto> n_tool q],
    m_pds = [monitor_pd \<mapsto> \<lparr>p_name = monitor_pd, p_taint = {}, p_running = True\<rparr>,
             ''p'' \<mapsto> \<lparr>p_name = ''p'', p_taint = l, p_running = True\<rparr>],
    m_caps = n_caps(2 \<mapsto> n_cap), m_originals = [''tool'' \<mapsto> 1], m_next_id = 3\<rparr>"

lemmas n_defs = n_state_def n_tool_def n_caps_def n_cap_def a_tool_def a_store_def monitor_pd_def

lemma n0_reachable: "reachable n0"
proof -
  have "add_object a_tool init_state = Some n0"
    by (simp add: n0_def add_object_def a_tool_def a_store_def init_state_def Let_def)
  then show ?thesis unfolding reachable_def using booted_add[OF booted_init] by blast
qed

lemma n1: "exec_action (OpMint monitor_pd ''p'' ''tool'' {Write} 7) n0 = Some (RetCap 2, n_state [] {})"
  by (simp add: n0_def add_object_def init_state_def exec_action_def ensure_pd_def new_cap_def
      badge_free_def live_caps_def admits_def eff_clearance_def Let_def n_defs map_filter_simps
      upt_rec numeral_2_eq_2 numeral_3_eq_3)

lemma n2: "exec_action (ActSend ''p'' 2 ''hello'') (n_state [] {}) = Some (RetUnit, n_state [(7, ''p'', ''hello'')] {})"
  by (simp add: exec_action_def admits_def eff_clearance_def n_defs)

lemma n3: "exec_action (OpTaint monitor_pd ''p'' {''a''}) (n_state q {}) = Some (RetLabel {''a''}, n_state q {''a''})"
  by (simp add: exec_action_def do_taint_def ensure_pd_def taint_cut_one_def admits_def
      eff_clearance_def Let_def n_defs upt_rec fun_eq_iff)

lemma n_reachable: "reachable (n_state [(7, ''p'', ''hello'')] {})"
  using reachable_exec[OF reachable_exec[OF n0_reachable n1] n2] .

lemma n_reachable_tainted: "reachable (n_state [(7, ''p'', ''hello'')] {''a''})"
  using reachable_exec[OF n_reachable n3] .

lemma n_look: "m_caps (n_state q l) 2 = Some n_cap" "m_objects (n_state q l) ''tool'' = Some (n_tool q)"
  "m_pds (n_state q l) ''p'' = Some \<lparr>p_name = ''p'', p_taint = l, p_running = True\<rparr>"
  by (simp_all add: n_defs)

lemma outbound_admissibility_nonvacuous:
  "\<exists>s cid c ob pd. reachable s \<and> m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
     m_objects s (c_obj c) = Some ob \<and> m_pds s (c_holder c) = Some pd \<and>
     usable_outbound ob c \<and> p_taint pd \<noteq> {}"
  using n_reachable_tainted
  by (intro exI[of _ "n_state [(7, ''p'', ''hello'')] {''a''}"] exI[of _ 2] exI[of _ n_cap]
      exI[of _ "n_tool [(7, ''p'', ''hello'')]"]
      exI[of _ "\<lparr>p_name = ''p'', p_taint = {''a''}, p_running = True\<rparr>"])
    (simp add: n_defs usable_outbound_def)

lemma taint_monotonic_nonvacuous:
  "\<exists>s s' p pd pd'. reachable s \<and> steps s s' \<and> m_pds s p = Some pd \<and> m_pds s' p = Some pd' \<and>
     p_taint pd \<subset> p_taint pd'"
  by (intro exI conjI, rule n_reachable, rule steps_exec[OF n3 rtranclp.rtrancl_refl],
      rule n_look(3), rule n_look(3)) auto

lemma revocation_cleanup_nonvacuous:
  "\<exists>s s' a cid c ob. reachable s \<and> step s a s' \<and> m_caps s cid = Some c \<and>
     m_objects s (c_obj c) = Some ob \<and> o_queue ob \<noteq> [] \<and> Write \<in> lost c s'"
proof -
  let ?s = "n_state [(7, ''p'', ''hello'')] {''a''}"
  have exec: "exec_action (OpRevoke monitor_pd 2) ?s = Some (RetUnit, revoke_tree 2 ?s)"
    by (simp add: exec_action_def n_defs)
  then have "step ?s (OpRevoke monitor_pd 2) (revoke_tree 2 ?s)"
    unfolding step_def by blast
  moreover have "descends ?s 2 2" using n_look(1) by (rule descends_refl)
  ultimately have "m_caps (revoke_tree 2 ?s) 2 = None"
    using revoke_removes_tree reachable_core[OF n_reachable_tainted] by blast
  then have "Write \<in> lost n_cap (revoke_tree 2 ?s)"
    by (simp add: lost_def n_cap_def)
  then show ?thesis
    using n_reachable_tainted \<open>step ?s _ _\<close> n_look(1)
    by (intro exI[of _ ?s] exI[of _ "revoke_tree 2 ?s"] exI[of _ "OpRevoke monitor_pd 2"]
        exI[of _ 2] exI[of _ n_cap] exI[of _ "n_tool [(7, ''p'', ''hello'')]"])
      (simp add: n_defs)
qed

end
