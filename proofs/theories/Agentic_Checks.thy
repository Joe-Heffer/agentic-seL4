(*
 * Restates every proved theorem in project/plan.toml, and its witness, in full.
 * Each is proved from the original alone, so the session fails if the original
 * gains an assumption or loses part of its conclusion.
 *
 * Each needed_<hypothesis> lemma says that the theorem is false without that
 * hypothesis. check_statement compares it with the theorem as Isabelle parsed it.
 *
 * proofs/audit.py requires all of these for each theorem. Write the statements
 * from docs/spec/, and change them only with human review.
 *)

theory Agentic_Checks
  imports Agentic_Dynamic_Flow Agentic_Confidentiality Agentic_Preservation
begin

section \<open>THM-01 to THM-07\<close>

text \<open>
  A state that no monitor reaches. It breaks every invariant, and no capability in it
  counts as live, so a revocation leaves them all in place.

  Some \<open>needed\<close> lemmas below bind a variable \<open>n\<close> that they do not use. Without it,
  Isabelle shortens \<open>\<forall>s. P s\<close> to \<open>All P\<close>, which \<open>check_statement\<close> does not recognise.
\<close>

definition bad_cap :: "cap_id \<Rightarrow> cap" where
  "bad_cap i \<equiv> \<lparr>c_id = i, c_slot = 1, c_holder = ''p'', c_obj = ''tool'', c_rights = {Write},
    c_issued = {}, c_badge = Some 7, c_parent = None\<rparr>"

definition bad_state :: monitor_state where
  "bad_state \<equiv> \<lparr>m_objects = [''tool'' \<mapsto> a_tool\<lparr>o_clearance := Some {}\<rparr>],
    m_pds = [''p'' \<mapsto> \<lparr>p_name = ''p'', p_taint = {''a''}, p_running = True, p_slots = 2\<rparr>],
    m_caps = [1 \<mapsto> bad_cap 1, 2 \<mapsto> bad_cap 2], m_originals = Map.empty, m_next_id = 0\<rparr>"

text \<open>A buffer that was registered with contents and never given to a client.\<close>

definition full_buffer :: obj_state where
  "full_buffer \<equiv> a_store\<lparr>o_name := ''buffer'', o_kind := Buffer, o_contents := ''x''\<rparr>"

definition full_state :: monitor_state where
  "full_state \<equiv> the (add_object full_buffer init_state)"

lemma full_reachable: "reachable full_state"
proof -
  have "add_object full_buffer init_state = Some full_state"
    by (simp add: full_state_def full_buffer_def add_object_def a_store_def init_state_def Let_def)
  then show ?thesis unfolding reachable_def by (auto intro: booted_add[OF booted_init])
qed

lemma full_look:
  "m_objects full_state ''buffer'' = Some full_buffer" "m_caps full_state 9 = None"
  by (simp_all add: full_state_def full_buffer_def add_object_def a_store_def init_state_def
      use_slot_def monitor_pd_def Let_def)

lemma full_step: "Agentic_Semantics.step full_state (OpTaint monitor_pd ''p'' {}) (ensure_pd ''p'' full_state)"
  by (auto simp: step_def exec_action_def do_taint_def ensure_pd_def monitor_pd_def Let_def
      split: option.split)

lemma check_cspace_confinement:
  fixes s s' :: monitor_state and a :: action and h :: pd_id and cid :: cap_id
  assumes "step s a s'" and "(h, cid) \<in> uses a"
  shows "\<exists>c. m_caps s cid = Some c \<and> c_holder c = h"
  by (fact cspace_confinement[OF assms])

lemma needed_step_confinement:
  "\<not> (\<forall>(s :: monitor_state) a h cid. ((h, cid) \<in> uses a) \<longrightarrow> (\<exists>c. m_caps s cid = Some c \<and> c_holder c = h))"
proof
  assume "\<forall>(s :: monitor_state) a h cid. (h, cid) \<in> uses a \<longrightarrow> (\<exists>c. m_caps s cid = Some c \<and> c_holder c = h)"
  from this[rule_format, of "''p''" 9 "ActRead ''p'' 9" full_state] show False
    by (simp add: uses_def full_look)
qed

lemma needed_uses_confinement:
  "\<not> (\<forall>s a s' h cid. step s a s' \<longrightarrow> (\<exists>c. m_caps s cid = Some c \<and> c_holder c = h))"
proof
  assume "\<forall>s a s' h cid. step s a s' \<longrightarrow> (\<exists>c. m_caps s cid = Some c \<and> c_holder c = h)"
  then have "\<exists>c. m_caps full_state 9 = Some c \<and> c_holder c = ''p''" using full_step by blast
  then show False by (simp add: full_look)
qed

lemma check_cdt_revocability:
  fixes s :: monitor_state
  assumes "reachable s"
  shows "inv_cdt_revocable s"
  by (fact cdt_revocability[OF assms])

lemma needed_reachable_cdt: "\<not> (\<forall>s (n :: nat). inv_cdt_revocable s)"
proof -
  have "\<not> inv_cdt_revocable bad_state"
    unfolding inv_cdt_revocable_def
    by (auto simp: bad_state_def bad_cap_def monitor_pd_def intro!: exI[of _ 1])
  then show ?thesis by blast
qed

lemma check_badge_uniqueness:
  fixes s :: monitor_state
  assumes "reachable s"
  shows "inv_badge_unique s"
  by (fact badge_uniqueness[OF assms])

lemma needed_reachable_badge: "\<not> (\<forall>s (n :: nat). inv_badge_unique s)"
proof
  assume "\<forall>s (n :: nat). inv_badge_unique s"
  then have "inv_badge_unique bad_state" by blast
  then have "(1 :: cap_id) = 2 \<or> same_subtree bad_state ''tool'' 1 2"
    unfolding inv_badge_unique_def
    by (elim allE[of _ 1] allE[of _ "bad_cap 1"] allE[of _ 2] allE[of _ "bad_cap 2"] allE[of _ 7])
      (simp add: bad_state_def bad_cap_def)
  then show False by (simp add: same_subtree_def bad_state_def)
qed

lemma check_rights_monotonic:
  fixes s :: monitor_state
  assumes "reachable s"
  shows "inv_rights_derived s"
  by (fact rights_monotonic[OF assms])

lemma needed_reachable_rights: "\<not> (\<forall>s (n :: nat). inv_rights_derived s)"
proof -
  have "m_caps bad_state 1 = Some (bad_cap 1)" "\<not> c_rights (bad_cap 1) \<subseteq> c_issued (bad_cap 1)"
    by (simp_all add: bad_state_def bad_cap_def)
  then have "\<not> inv_rights_derived bad_state" unfolding inv_rights_derived_def by blast
  then show ?thesis by blast
qed

lemma check_flow_admissibility:
  fixes s :: monitor_state
  assumes "reachable s"
  shows "inv_flow_admissible s"
  by (fact flow_admissibility[OF assms])

lemma check_flow_admissibility_nonvacuous:
  "\<exists>s cid c ob pd. reachable s \<and> m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
     m_objects s (c_obj c) = Some ob \<and> m_pds s (c_holder c) = Some pd \<and>
     (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and> p_taint pd \<noteq> {}"
  by (fact flow_admissibility_nonvacuous)

lemma needed_reachable_flow: "\<not> (\<forall>s (n :: nat). inv_flow_admissible s)"
proof -
  have "\<not> inv_flow_admissible bad_state"
    unfolding inv_flow_admissible_def
    by (auto simp: bad_state_def bad_cap_def monitor_pd_def a_tool_def a_store_def admits_def
        eff_clearance_def intro!: exI[of _ 1])
  then show ?thesis by blast
qed

lemma check_taint_monotonic:
  fixes s s' :: monitor_state
  assumes "steps s s'"
  shows "inv_taint_monotonic s s'"
  by (fact taint_monotonic[OF assms])

lemma check_taint_monotonic_nonvacuous:
  "\<exists>s s' p pd pd'. reachable s \<and> steps s s' \<and> m_pds s p = Some pd \<and> m_pds s' p = Some pd' \<and>
     p_taint pd \<subset> p_taint pd'"
  by (fact taint_monotonic_nonvacuous)

lemma needed_steps_taint: "\<not> (\<forall>s s' (n :: nat). inv_taint_monotonic s s')"
proof -
  have "\<not> inv_taint_monotonic init_state (init_state\<lparr>m_pds := Map.empty\<rparr>)"
    by (simp add: inv_taint_monotonic_def init_state_def)
  then show ?thesis by blast
qed

lemma check_revocation_cleanup:
  fixes s s' :: monitor_state and a :: action and cid :: cap_id and c :: cap
  assumes "reachable s" and "step s a s'" and "m_caps s cid = Some c"
  shows "cleaned c s'" and "revoked s a \<inter> dom (m_caps s') = {}"
  by (fact revocation_cleanup[OF assms])+

lemma check_revocation_cleanup_nonvacuous:
  "\<exists>s s' a cid c ob. reachable s \<and> step s a s' \<and> m_caps s cid = Some c \<and>
     m_objects s (c_obj c) = Some ob \<and> o_queue ob \<noteq> [] \<and> Write \<in> lost c s'"
  by (fact revocation_cleanup_nonvacuous)

lemma needed_reachable_cleanup:
  "\<not> (\<forall>s a s' cid c. step s a s' \<and> (m_caps s cid = Some c) \<longrightarrow>
     (cleaned c s' \<and> (revoked s a \<inter> dom (m_caps s') = {})))"
proof -
  let ?a = "OpRevoke monitor_pd 1"
  have cap: "m_caps bad_state 1 = Some (bad_cap 1)" by (simp add: bad_state_def)
  have "revoke_tree 1 bad_state = bad_state"
    by (simp add: revoke_tree_def delete_caps_def delete_map_keys_def live_caps_def bad_state_def
        map_filter_simps)
  then have "Agentic_Semantics.step bad_state ?a bad_state"
    using cap by (simp add: step_def exec_action_def bad_cap_def monitor_pd_def del: One_nat_def)
  moreover have "1 \<in> revoked bad_state ?a \<inter> dom (m_caps bad_state)"
    using descends_refl[OF cap] cap by (simp add: revoked_def domI del: One_nat_def)
  ultimately show ?thesis using cap by blast
qed

lemma needed_step_cleanup:
  "\<not> (\<forall>s a s' cid c. reachable s \<and> (m_caps s cid = Some c) \<longrightarrow>
     (cleaned c s' \<and> (revoked s a \<inter> dom (m_caps s') = {})))"
proof -
  let ?s = "n_state [(7, ''p'', ''hello'')] {}"
  have "2 \<in> revoked ?s (OpRevoke monitor_pd 2) \<inter> dom (m_caps ?s)"
    using descends_refl[OF n_look(1)] n_look(1) by (auto simp: revoked_def)
  then show ?thesis using n_reachable n_look(1) by blast
qed

lemma needed_live_cleanup:
  "\<not> (\<forall>s a s' c. reachable s \<and> step s a s' \<longrightarrow>
     (cleaned c s' \<and> (revoked s a \<inter> dom (m_caps s') = {})))"
proof -
  let ?c = "(bad_cap 9)\<lparr>c_holder := ''q'', c_obj := ''buffer'', c_rights := {Read}\<rparr>"
  let ?t = "ensure_pd ''p'' full_state"
  have same: "m_objects ?t = m_objects full_state" "m_caps ?t = m_caps full_state"
    by (simp_all add: ensure_pd_def split: option.split)
  have "taint_of ?t ''q'' = {}"
    by (simp add: taint_of_def ensure_pd_def full_state_def full_buffer_def add_object_def
        a_store_def init_state_def use_slot_def monitor_pd_def Let_def)
  then have "\<not> cleaned ?c ?t"
    by (simp add: cleaned_def lost_def same full_look bad_cap_def)
      (simp add: full_buffer_def a_store_def server_set_def)
  then show ?thesis using full_reachable full_step by blast
qed

section \<open>THM-08\<close>

lemma check_sanitised_declassification:
  assumes "sys_ok g s" and "sole_caller s" and "tight_config g" and "\<not> y_taint s p \<subseteq> L"
    and "\<not> ylow g L s (ystep g prog (Go p) s)"
  shows "\<exists>snk d x ok.
    release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
    ylow g L (put snk d s) (ystep g prog (Go p) s)"
  by (fact sanitised_declassification[OF assms])

lemma check_sanitised_declassification_nonvacuous:
  "sys_ok x_config (yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. '''')))"
  "sole_caller (yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. '''')))"
  "tight_config x_config"
  "\<not> y_taint (yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. ''''))) ''agent'' \<subseteq> {}"
  "\<not> ylow x_config {} (yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. '''')))
     (ystep x_config x_agent (Go ''agent'') (yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. ''''))))"
  by (fact sanitised_declassification_nonvacuous)+

text \<open>
  A store within the observer's view, a store above it, and a tool that takes label a.
  Domain p always does the same thing, and none of these systems has a sanitiser.
\<close>

definition d_config :: "label option \<Rightarrow> config" where
  "d_config C \<equiv> \<lparr>g_kind = [''low'' \<mapsto> Store, ''high'' \<mapsto> Store, ''tool'' \<mapsto> Tool],
    g_label = \<lambda>x. if x = ''low'' then {} else if x = ''high'' then {''b''} else {''a''},
    g_clear = \<lambda>x. if x = ''low'' then C else if x = ''high'' then Some {''b''} else Some {''a''},
    g_server = \<lambda>_. None, g_san = \<lambda>_. None, g_answer = \<lambda>_ _ _. []\<rparr>"

definition d_state :: "(nat \<Rightarrow> kcap option) \<Rightarrow> message list \<Rightarrow> sys" where
  "d_state caps calls \<equiv> (yboot (\<lambda>_. '''') (\<lambda>_. ''''))\<lparr>
    y_taint := \<lambda>q. if q = ''p'' then {''a''} else {}, y_caps := \<lambda>q. if q = ''p'' then caps else Map.empty,
    y_next := \<lambda>_. 3, y_calls := \<lambda>x. if x = ''tool'' then calls else []\<rparr>"

definition d_cap :: "obj_id \<Rightarrow> right \<Rightarrow> badge option \<Rightarrow> kcap" where
  "d_cap x r b \<equiv> \<lparr>k_obj = x, k_rights = {r}, k_issued = {r}, k_badge = b, k_line = []\<rparr>"

lemma d_tight: "tight_config (d_config (Some {}))"
  by (simp add: tight_config_def open_sanitisers_def d_config_def)

lemma d_no_release: "release (d_config C) prog e s = None"
  by (simp add: release_def d_config_def split: sys_event.split dom_action.split option.split)

lemmas d_defs = d_config_def d_state_def d_cap_def yboot_def

lemma d_ok:
  "sys_ok (d_config None) (d_state [1 \<mapsto> d_cap ''low'' Write None] [])"
  "sys_ok (d_config C) (d_state Map.empty [])"
  "sys_ok (d_config C) (d_state [1 \<mapsto> d_cap ''tool'' Call (Some 7), 2 \<mapsto> d_cap ''high'' Read None] [(7, ''r'', ''m'')])"
  by (auto simp: d_defs sys_ok_def caps_ok_def messages_ok_def lines_ok_def one_client_def client_def
      holds_def outbound_def clears_def monitor_pd_def split: if_split_asm)

lemma d_sole: "sole_caller (d_state caps [])"
  by (simp add: sole_caller_def d_state_def yboot_def)

lemma d_high: "\<not> y_taint (d_state caps calls) ''p'' \<subseteq> {}"
  by (simp add: d_state_def)

lemma d_write:
  "\<not> ylow (d_config C) {} (d_state [1 \<mapsto> d_cap ''low'' Write None] [])
     (ystep (d_config C) (\<lambda>_ _ _ _. DWrite 1 ''x'') (Go ''p'') (d_state [1 \<mapsto> d_cap ''low'' Write None] []))"
proof
  assume "ylow (d_config C) {} (d_state [1 \<mapsto> d_cap ''low'' Write None] [])
     (ystep (d_config C) (\<lambda>_ _ _ _. DWrite 1 ''x'') (Go ''p'') (d_state [1 \<mapsto> d_cap ''low'' Write None] []))"
  from ylow_objD[OF this, of "''low''"] show False
    by (simp add: yobj_view_def d_defs is_mem_def tell_def Let_def)
qed

lemma needed_sys_ok_release:
  "\<not> (\<forall>g s p L prog. sole_caller s \<and> tight_config g \<and> (\<not> y_taint s p \<subseteq> L) \<and>
     (\<not> ylow g L s (ystep g prog (Go p) s)) \<longrightarrow>
     (\<exists>snk d x ok. release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
       ylow g L (put snk d s) (ystep g prog (Go p) s)))"
  using d_sole d_tight d_high d_write d_no_release by (metis option.distinct(1))

text \<open>
  Domain p holds a capability with the badge of a call that r has in flight. By reading
  the store above L it loses the capability, and r's call goes with it.
\<close>

lemma needed_sole_caller:
  "\<not> (\<forall>g s p L prog. sys_ok g s \<and> tight_config g \<and> (\<not> y_taint s p \<subseteq> L) \<and>
     (\<not> ylow g L s (ystep g prog (Go p) s)) \<longrightarrow>
     (\<exists>snk d x ok. release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
       ylow g L (put snk d s) (ystep g prog (Go p) s)))"
proof -
  let ?g = "d_config (Some {})" and ?prog = "\<lambda>_ _ _ _. DRead 2"
  let ?s = "d_state [1 \<mapsto> d_cap ''tool'' Call (Some 7), 2 \<mapsto> d_cap ''high'' Read None] [(7, ''r'', ''m'')]"
  have after: "y_calls (ystep ?g ?prog (Go ''p'') ?s) ''tool'' = []"
    by (auto simp: d_defs is_mem_def Let_def raise_def settle_calls tell_def holds_def cut_kcap_def clears_def
        monitor_pd_def split: if_split_asm)
  have low: "y_taint (ystep ?g ?prog (Go ''p'') ?s) ''r'' = {}"
    by (simp add: d_defs is_mem_def Let_def raise_def tell_def monitor_pd_def)
  have before: "y_calls ?s ''tool'' = [(7, ''r'', ''m'')]" "y_taint ?s ''r'' = {}"
    by (simp_all add: d_state_def yboot_def)
  have "\<not> ylow ?g {} ?s (ystep ?g ?prog (Go ''p'') ?s)"
  proof
    assume "ylow ?g {} ?s (ystep ?g ?prog (Go ''p'') ?s)"
    from ylow_domD[OF this, of "''r''"]
    have "(\<lambda>x. filter (\<lambda>m. fst (snd m) = ''r'') (y_calls ?s x)) =
        (\<lambda>x. filter (\<lambda>m. fst (snd m) = ''r'') (y_calls (ystep ?g ?prog (Go ''p'') ?s) x))"
      using low before(2) by (simp add: ydom_view_def del: ystep.simps)
    from fun_cong[OF this, of "''tool''"] show False
      using after before(1) by (simp del: ystep.simps)
  qed
  then show ?thesis using d_ok(3) d_tight d_high d_no_release by (metis option.distinct(1))
qed

lemma needed_tight_config:
  "\<not> (\<forall>g s p L prog. sys_ok g s \<and> sole_caller s \<and> (\<not> y_taint s p \<subseteq> L) \<and>
     (\<not> ylow g L s (ystep g prog (Go p) s)) \<longrightarrow>
     (\<exists>snk d x ok. release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
       ylow g L (put snk d s) (ystep g prog (Go p) s)))"
  using d_ok(1) d_sole d_high d_write d_no_release by (metis option.distinct(1))

lemma needed_high_domain:
  "\<not> (\<forall>g s p L prog. sys_ok g s \<and> sole_caller s \<and> tight_config g \<and>
     (\<not> ylow g L s (ystep g prog (Go p) s)) \<longrightarrow>
     (\<exists>snk d x ok. release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
       ylow g L (put snk d s) (ystep g prog (Go p) s)))"
proof -
  let ?g = "d_config (Some {})" and ?s = "d_state Map.empty []"
  have "\<not> ylow ?g {''a''} ?s (ystep ?g (\<lambda>_ _ _ _. DRead 1) (Go ''p'') ?s)"
  proof
    assume "ylow ?g {''a''} ?s (ystep ?g (\<lambda>_ _ _ _. DRead 1) (Go ''p'') ?s)"
    from ylow_domD[OF this, of "''p''"] show False by (simp add: ydom_view_def d_defs tell_def)
  qed
  then show ?thesis using d_ok(2) d_sole d_tight d_no_release by (metis option.distinct(1))
qed

lemma needed_visible_change:
  "\<not> (\<forall>g s p L prog. sys_ok g s \<and> sole_caller s \<and> tight_config g \<and> (\<not> y_taint s p \<subseteq> L) \<longrightarrow>
     (\<exists>snk d x ok. release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
       ylow g L (put snk d s) (ystep g prog (Go p) s)))"
  using d_ok(2) d_sole d_tight d_high d_no_release by (metis option.distinct(1))

section \<open>THM-09\<close>

lemma check_dynamic_confidentiality:
  assumes "tight_config g" and "sys_ok g s" and "sys_ok g t" and "ylow g L s t"
    and "calls_unshared g prog es s" and "calls_unshared g prog es t"
    and "releases g L prog es s = releases g L prog es t"
  shows "ylow g L (yrun g prog es s) (yrun g prog es t)"
  by (fact dynamic_confidentiality[OF assms])

lemma check_dynamic_confidentiality_nonvacuous:
  "tight_config x_config \<and> sys_ok x_config (yboot (x_data ''0'') (\<lambda>_. '''')) \<and>
   sys_ok x_config (yboot (x_data ''1'') (\<lambda>_. '''')) \<and>
   ylow x_config {} (yboot (x_data ''0'') (\<lambda>_. '''')) (yboot (x_data ''1'') (\<lambda>_. '''')) \<and>
   yboot (x_data ''0'') (\<lambda>_. '''') \<noteq> yboot (x_data ''1'') (\<lambda>_. '''')"
  "calls_unshared x_config x_agent (x_before @ [Go ''agent'']) (yboot (x_data ''0'') (\<lambda>_. '''')) \<and>
   calls_unshared x_config x_agent (x_before @ [Go ''agent'']) (yboot (x_data ''1'') (\<lambda>_. ''''))"
  "releases x_config {} x_agent (x_before @ [Go ''agent'']) (yboot (x_data ''0'') (\<lambda>_. '''')) =
   releases x_config {} x_agent (x_before @ [Go ''agent'']) (yboot (x_data ''1'') (\<lambda>_. ''''))"
  "y_recv (yrun x_config x_agent (x_before @ [Go ''agent'']) (yboot (x_data ''0'') (\<lambda>_. ''''))) ''net'' =
   [''hello'', ''report'']"
  "\<not> holds (yrun x_config x_agent (x_before @ [Go ''agent'']) (yboot (x_data ''0'') (\<lambda>_. ''''))) ''agent'' ''net'' 7 Call"
  by (fact dynamic_confidentiality_nonvacuous)+

lemma yrun_one: "yrun g prog [e] s = ystep g prog e s"
  by (simp add: yrun_def)

lemma unshared_one:
  assumes "sole_caller s" "sole_caller (ystep g prog e s)"
  shows "calls_unshared g prog [e] s"
  unfolding calls_unshared_def
proof
  fix n show "sole_caller (yrun g prog (take n [e]) s)"
    using assms by (cases n) (simp_all add: yrun_def)
qed

lemma no_calls_sole: "y_calls s = (\<lambda>_. []) \<Longrightarrow> sole_caller s"
  by (simp add: sole_caller_def)

text \<open>
  Domain p is above the observer. In one run it can write to the store that the
  observer sees, and in the other it holds nothing.
\<close>

lemma d_differs:
  defines "s \<equiv> d_state [1 \<mapsto> d_cap ''low'' Write None] []" and "t \<equiv> d_state Map.empty []"
    and "prog \<equiv> \<lambda>_ _ _ _. DWrite 1 ''x''"
  shows "ylow (d_config C) {} s t" "calls_unshared (d_config C) prog [Go ''p''] s"
    "calls_unshared (d_config C) prog [Go ''p''] t"
    "releases (d_config C) {} prog [Go ''p''] s = releases (d_config C) {} prog [Go ''p''] t"
    "\<not> ylow (d_config C) {} (yrun (d_config C) prog [Go ''p''] s) (yrun (d_config C) prog [Go ''p''] t)"
proof -
  show "ylow (d_config C) {} s t"
    by (simp add: s_def t_def ylow_def ydom_view_def yobj_view_def d_state_def yboot_def fun_eq_iff)
  show "calls_unshared (d_config C) prog [Go ''p''] s" "calls_unshared (d_config C) prog [Go ''p''] t"
    unfolding s_def t_def prog_def
    by (rule unshared_one; rule no_calls_sole; simp add: d_defs is_mem_def tell_def Let_def)+
  show "releases (d_config C) {} prog [Go ''p''] s = releases (d_config C) {} prog [Go ''p''] t"
    by (simp add: d_no_release)
  have "y_mem (ystep (d_config C) prog (Go ''p'') s) ''low'' \<noteq> y_mem (ystep (d_config C) prog (Go ''p'') t) ''low''"
    by (simp add: s_def t_def prog_def d_defs is_mem_def tell_def Let_def)
  moreover have "g_label (d_config C) ''low'' = {}" by (simp add: d_config_def)
  ultimately show "\<not> ylow (d_config C) {} (yrun (d_config C) prog [Go ''p''] s) (yrun (d_config C) prog [Go ''p''] t)"
    unfolding yrun_one using ylow_objD[of "d_config C" "{}" _ _ "''low''"]
    by (auto simp: yobj_view_def simp del: ystep.simps)
qed

lemma needed_tight_run:
  "\<not> (\<forall>g L prog es s t. sys_ok g s \<and> sys_ok g t \<and> ylow g L s t \<and> calls_unshared g prog es s \<and>
     calls_unshared g prog es t \<and> (releases g L prog es s = releases g L prog es t) \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
  using d_differs d_ok(1,2) by blast

lemma needed_sys_ok_run_s:
  "\<not> (\<forall>g L prog es s t. tight_config g \<and> sys_ok g t \<and> ylow g L s t \<and> calls_unshared g prog es s \<and>
     calls_unshared g prog es t \<and> (releases g L prog es s = releases g L prog es t) \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
  using d_differs d_tight d_ok(2) by blast

lemma needed_sys_ok_run_t:
  "\<not> (\<forall>g L prog es s t. tight_config g \<and> sys_ok g s \<and> ylow g L s t \<and> calls_unshared g prog es s \<and>
     calls_unshared g prog es t \<and> (releases g L prog es s = releases g L prog es t) \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
  using d_differs d_tight d_ok(2) ylow_sym by metis

lemma needed_ylow:
  "\<not> (\<forall>g L prog es s t. tight_config g \<and> sys_ok g s \<and> sys_ok g t \<and> calls_unshared g prog es s \<and>
     calls_unshared g prog es t \<and> (releases g L prog es s = releases g L prog es t) \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
proof -
  let ?g = "d_config (Some {})" and ?s = "\<lambda>v. yboot (\<lambda>_. v) (\<lambda>_. '''')"
  have "\<not> ylow ?g {} (yrun ?g prog [] (?s ''0'')) (yrun ?g prog [] (?s ''1''))" for prog
  proof
    assume "ylow ?g {} (yrun ?g prog [] (?s ''0'')) (yrun ?g prog [] (?s ''1''))"
    from ylow_objD[OF this, of "''low''"] show False
      by (simp add: yrun_def yobj_view_def d_config_def yboot_def)
  qed
  moreover have "calls_unshared ?g prog [] (?s v)" for prog v
    using private_sole[OF private_boot] by (simp add: calls_unshared_def yrun_def)
  moreover have "releases ?g {} prog [] (?s ''0'') = releases ?g {} prog [] (?s ''1'')" for prog by simp
  ultimately show ?thesis using d_tight sys_ok_boot by blast
qed

text \<open>
  Domain r has a call in flight. The supervisor revokes the capability that r called
  with. If p holds a copy, the call survives, and r sees that it does.
\<close>

definition c_state :: "(nat \<Rightarrow> kcap option) \<Rightarrow> sys" where
  "c_state caps \<equiv> (d_state caps [(7, ''r'', ''m'')])\<lparr>y_caps := \<lambda>q. if q = ''p'' then caps
    else if q = ''r'' then [1 \<mapsto> d_cap ''tool'' Call (Some 7)] else Map.empty\<rparr>"

lemma c_differs:
  defines "s \<equiv> c_state [1 \<mapsto> d_cap ''tool'' Call (Some 7)]" and "t \<equiv> c_state Map.empty"
    and "g \<equiv> d_config (Some {})" and "es \<equiv> [Ask (SRevoke (''r'', 1))]"
  shows "sys_ok g s" "sys_ok g t" "ylow g {} s t" "calls_unshared g prog es t"
    "releases g {} prog es s = releases g {} prog es t"
    "\<not> ylow g {} (yrun g prog es s) (yrun g prog es t)"
proof -
  show "sys_ok g s" "sys_ok g t"
    by (auto simp: s_def t_def g_def c_state_def d_defs sys_ok_def caps_ok_def messages_ok_def lines_ok_def
        one_client_def client_def holds_def outbound_def clears_def monitor_pd_def split: if_split_asm)
  show "ylow g {} s t"
    by (simp add: s_def t_def c_state_def ylow_def ydom_view_def yobj_view_def d_state_def yboot_def fun_eq_iff)
  show "releases g {} prog es s = releases g {} prog es t"
    by (simp add: es_def g_def d_no_release)
  have t': "y_calls (ystep g prog (Ask (SRevoke (''r'', 1))) t) = (\<lambda>_. [])"
    by (auto simp: t_def c_state_def d_defs kcap_at_def settle_calls drop_below_def set_kcap_def holds_def
        fun_eq_iff)
  show "calls_unshared g prog es t"
    unfolding es_def
  proof (rule unshared_one[OF _ no_calls_sole[OF t']])
    show "sole_caller t"
      by (auto simp: t_def c_state_def d_state_def yboot_def sole_caller_def holds_def split: if_split_asm)
  qed
  have s': "y_calls (ystep g prog (Ask (SRevoke (''r'', 1))) s) ''tool'' = [(7, ''r'', ''m'')]"
    by (auto simp: s_def c_state_def d_defs kcap_at_def settle_calls drop_below_def set_kcap_def holds_def
        intro!: exI[of _ "''p''"])
  have low: "y_taint (ystep g prog (Ask (SRevoke (''r'', 1))) s) ''r'' \<subseteq> {}"
    by (simp add: s_def c_state_def d_state_def yboot_def kcap_at_def drop_below_def set_kcap_def)
  show "\<not> ylow g {} (yrun g prog es s) (yrun g prog es t)"
    unfolding es_def yrun_one
  proof
    assume "ylow g {} (ystep g prog (Ask (SRevoke (''r'', 1))) s) (ystep g prog (Ask (SRevoke (''r'', 1))) t)"
    from ylow_calls_own[OF this low, of "''tool''"] show False using s' t' by (simp del: ystep.simps)
  qed
qed

lemma needed_unshared_s:
  "\<not> (\<forall>g L prog es s t. tight_config g \<and> sys_ok g s \<and> sys_ok g t \<and> ylow g L s t \<and>
     calls_unshared g prog es t \<and> (releases g L prog es s = releases g L prog es t) \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
  using c_differs d_tight by blast

lemma needed_unshared_t:
  "\<not> (\<forall>g L prog es s t. tight_config g \<and> sys_ok g s \<and> sys_ok g t \<and> ylow g L s t \<and>
     calls_unshared g prog es s \<and> (releases g L prog es s = releases g L prog es t) \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
  using c_differs d_tight ylow_sym by metis

text \<open>In one run the agent holds the capability to the sanitiser, and in the other it does not.\<close>

lemma needed_same_releases:
  "\<not> (\<forall>g L prog es s t. tight_config g \<and> sys_ok g s \<and> sys_ok g t \<and> ylow g L s t \<and>
     calls_unshared g prog es s \<and> calls_unshared g prog es t \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
proof -
  let ?s = "\<lambda>caps. x_state '''' {''cred''} caps 4 [] [] {} {9}"
  let ?with = "?s [3 \<mapsto> x_san]" and ?none = "?s Map.empty"
  let ?prog = "\<lambda>_ _ _ _. DCall 3 ''report'' False"
  have ok: "sys_ok x_config ?with" "sys_ok x_config ?none"
    by (auto simp: x_step_defs sys_ok_def caps_ok_def messages_ok_def lines_ok_def one_client_def
        split: if_split_asm)
  have low: "ylow x_config {} ?with ?none"
    by (simp add: ylow_def ydom_view_def yobj_view_def x_state_def fun_eq_iff)
  have sole: "calls_unshared x_config ?prog [Go ''agent''] ?with" "calls_unshared x_config ?prog [Go ''agent''] ?none"
    by (rule unshared_one; rule no_calls_sole; simp add: x_step_defs)+
  have "y_recv (ystep x_config ?prog (Go ''agent'') ?with) ''net'' \<noteq> y_recv (ystep x_config ?prog (Go ''agent'') ?none) ''net''"
    by (simp add: x_step_defs)
  moreover have "g_label x_config ''net'' = {}" by (simp add: x_config_def)
  ultimately have "\<not> ylow x_config {} (yrun x_config ?prog [Go ''agent''] ?with) (yrun x_config ?prog [Go ''agent''] ?none)"
    unfolding yrun_one using ylow_objD[of x_config "{}" _ _ "''net''"]
    by (auto simp: yobj_view_def simp del: ystep.simps)
  then show ?thesis using x_tight ok low sole by blast
qed

section \<open>THM-12\<close>

lemma check_dynamic_permission_noninterference:
  fixes clr :: clearances and prog :: "pd_id \<Rightarrow> strategy" and es :: "event list"
    and s t :: flow_state and L :: label
  assumes "tight clr (f_label s)" and "flow_ok clr s" and "flow_ok clr t" and "low_equiv L s t"
  shows "low_equiv L (run clr prog es s) (run clr prog es t)"
  by (fact dynamic_permission_noninterference[OF assms])

lemma check_dynamic_permission_noninterference_nonvacuous:
  "tight w_clr (f_label (boot w_label (w_data ''0''))) \<and>
   flow_ok w_clr (boot w_label (w_data ''0'')) \<and>
   flow_ok w_clr (boot w_label (w_data ''1'')) \<and>
   low_equiv {} (boot w_label (w_data ''0'')) (boot w_label (w_data ''1'')) \<and>
   boot w_label (w_data ''0'') \<noteq> boot w_label (w_data ''1'')"
  "Call \<in> f_auth (run w_clr w_agent w_before (boot w_label (w_data ''0''))) ''agent'' ''net''"
  "Call \<notin> f_auth (run w_clr w_agent (w_before @ w_after) (boot w_label (w_data ''0''))) ''agent'' ''net''"
  "f_data (run w_clr w_agent (w_before @ w_after) (boot w_label (w_data ''0''))) ''net'' = [''other'']"
  "f_seen (run w_clr w_agent (w_before @ w_after) (boot w_label (w_data ''0''))) ''agent'' \<noteq>
   f_seen (run w_clr w_agent (w_before @ w_after) (boot w_label (w_data ''1''))) ''agent''"
  "f_data (run w_clr w_agent (w_before @ w_after) (boot w_label (w_data ''1''))) ''net'' = [''other'']"
  by (fact dynamic_permission_noninterference_nonvacuous)+

lemma needed_tight:
  "\<not> (\<forall>clr prog es s t L. flow_ok clr s \<and> flow_ok clr t \<and> low_equiv L s t \<longrightarrow>
     low_equiv L (run clr prog es s) (run clr prog es t))"
proof -
  let ?s = "\<lambda>v. boot w_label (w_data v)"
  let ?t = "\<lambda>v. run leak_clr leak_agents leak_events (?s v)"
  \<comment> \<open>nothing writes to the network, so its label does not change\<close>
  have "leak_agents p h l r \<noteq> Write_Obj ''net'' d" for p h l r d
    by (simp add: leak_agents_def)
  then have "f_label (do_action clr p (leak_agents p h l r) s) ''net'' = f_label s ''net''" for clr p h l r s
    by (cases "leak_agents p h l r") auto
  moreover have "f_label (do_request clr r s) = f_label s" for clr r s
    by (cases r) simp_all
  ultimately have "f_label (Agentic_Dynamic_Flow.step clr leak_agents e s) ''net'' = f_label s ''net''" for clr e s
    by (cases e) simp_all
  then have "f_label (run clr leak_agents es s) ''net'' = f_label s ''net''" for clr es s
    unfolding run_def by (induction es arbitrary: s) simp_all
  then have "f_label (?t ''0'') ''net'' \<subseteq> {}"
    by (simp add: boot_def w_label_def)
  then have "\<not> low_equiv {} (?t ''0'') (?t ''1'')"
    using low_data[of "{}" "?t ''0''" "?t ''1''" "''net''"] label_upgrade_leaks(2,3) by auto
  then show ?thesis using label_upgrade_leaks(1) by blast
qed

lemma needed_flow_ok_s:
  "\<not> (\<forall>clr prog es s t L. tight clr (f_label s) \<and> flow_ok clr t \<and> low_equiv L s t \<longrightarrow>
     low_equiv L (run clr prog es s) (run clr prog es t))"
  using flow_ok_needed(1,2) by blast

lemma needed_flow_ok_t:
  "\<not> (\<forall>clr prog es s t L. tight clr (f_label s) \<and> flow_ok clr s \<and> low_equiv L s t \<longrightarrow>
     low_equiv L (run clr prog es s) (run clr prog es t))"
  using flow_ok_needed(3,4) by blast

lemma needed_low_equiv:
  "\<not> (\<forall>clr prog es s t L. tight clr (f_label s) \<and> flow_ok clr s \<and> flow_ok clr t \<longrightarrow>
     low_equiv L (run clr prog es s) (run clr prog es t))"
  using low_equiv_needed by blast

section \<open>No oracles\<close>

text \<open>
  Fails if any theorem above depends on an oracle, which includes \<open>sorry\<close>. This
  follows the whole derivation, so it also covers the lemmas used by the proofs.
\<close>

ML \<open>
  val checked =
    @{thms check_cspace_confinement needed_step_confinement needed_uses_confinement
      check_cdt_revocability needed_reachable_cdt
      check_badge_uniqueness needed_reachable_badge
      check_rights_monotonic needed_reachable_rights
      check_flow_admissibility check_flow_admissibility_nonvacuous needed_reachable_flow
      check_taint_monotonic check_taint_monotonic_nonvacuous needed_steps_taint
      check_revocation_cleanup check_revocation_cleanup_nonvacuous
      needed_reachable_cleanup needed_step_cleanup needed_live_cleanup
      check_sanitised_declassification check_sanitised_declassification_nonvacuous
      needed_sys_ok_release needed_sole_caller needed_tight_config needed_high_domain
      needed_visible_change
      check_dynamic_confidentiality check_dynamic_confidentiality_nonvacuous
      needed_tight_run needed_sys_ok_run_s needed_sys_ok_run_t needed_ylow needed_unshared_s
      needed_unshared_t needed_same_releases
      check_dynamic_permission_noninterference
      check_dynamic_permission_noninterference_nonvacuous
      needed_tight needed_flow_ok_s needed_flow_ok_t needed_low_equiv};
  val _ =
    (case Thm_Deps.all_oracles checked of
      [] => writeln ("No oracles in " ^ string_of_int (length checked) ^ " checked facts")
    | found => error ("Checked theorems depend on: " ^ commas (map (#1 o #1) found)));
\<close>

section \<open>Statements as Isabelle parsed them\<close>

text \<open>
  \<open>check_statement id theorem witness needed\<close> works on parsed terms, so notation
  and quoting cannot hide anything from it.

  \<^item> It fails unless \<open>needed\<close> has one lemma for each hypothesis, in order, and each
    denies the theorem without that hypothesis. The lemma may deny a special case,
    which is stronger.
  \<^item> It fails if the conclusion is an implication, which would hide a hypothesis, or
    if a type variable is restricted to a class that this session defines.
  \<^item> It fails if any checked theorem, witness or \<open>needed\<close> lemma depends on an oracle,
    or if a witness or \<open>needed\<close> lemma restricts a type variable to a non-default sort.
  \<^item> It exports where each constant and type that the theorem and witness depend on is
    declared. \<open>scripts/isabelle.sh build\<close> checks that \<open>proofs/statements/\<close> shows them all.
\<close>

ML \<open>
  local
    val thy = \<^theory>;
    val project = Long_Name.qualifier (Context.theory_long_name thy) ^ ".";
    val in_project = String.isPrefix project;

    fun entry (Defs.Const, c) = Name_Space.the_entry (Sign.const_space thy) c
      | entry (Defs.Type, c) = Name_Space.the_entry (Sign.type_space thy) c;
    fun is_project item = in_project (#theory_long_name (entry item));

    val add_tycons = Term.fold_subtypes (fn Type (c, _) => insert (op =) c | _ => I);
    fun typ_items T = map (pair Defs.Type) (add_tycons T []);
    fun term_items t =
      map (pair Defs.Const o #1) (Term.add_consts t []) @
      map (pair Defs.Type) (Term.fold_types add_tycons t []);

    (*Each rule says that once all of some items are needed, so are some others. A
      library constant is followed only where the project overloads it for a needed type.*)
    fun rule item ({lhs, rhs, ...}: Defs.spec) =
      let
        val types = maps typ_items lhs;
        val others = maps (fn (i, Ts) => i :: maps typ_items Ts) rhs;
        val overloads = filter is_project types;
      in
        if is_project item then SOME ([item], types @ others)
        else if null overloads then NONE
        else SOME (item :: overloads, others)
      end;
    val rules =
      maps (fn (item, specs) => map_filter (rule item) specs)
        (Defs.all_specifications_of (Theory.defs_of thy));

    fun key (Defs.Const, c) = "const " ^ c
      | key (Defs.Type, c) = "type " ^ c;
    fun dependencies items =
      let
        val add = fold (fn item => Symtab.update (key item, item));
        fun grow seen =
          let
            val needed = forall (Symtab.defined seen o key);
            val seen' = fold (fn (from, to) => if needed from then add to else I) rules seen;
          in if Symtab.size seen' = Symtab.size seen then seen else grow seen' end;
      in map #2 (Symtab.dest (grow (add items Symtab.empty))) end;

    fun declared_at item =
      let val {theory_long_name, pos, ...} = entry item in
        implode_space [Long_Name.base_name theory_long_name,
          string_of_int (the_default 0 (Position.line_of pos)), key item]
      end;

    fun strip_all (Const (\<^const_name>\<open>All\<close>, _) $ (t as Abs _)) = strip_all (#2 (Term.dest_abs_global t))
      | strip_all t = t;
    val contract = Envir.beta_eta_contract;
  in
    fun check_statement id thms witness needed =
      let
        fun err msg = error (id ^ ": " ^ msg);
        val show = Syntax.string_of_term_global thy;
        fun hol t = HOLogic.dest_Trueprop t
          handle TERM _ => err ("not a plain HOL proposition: " ^ show t);
        val props = map (contract o Thm.prop_of) thms;
        val _ = not (null props) orelse err "no theorem given";
        val _ =
          (case Thm_Deps.all_oracles (thms @ witness @ needed) of
            [] => ()
          | found => err ("depends on oracles: " ^ commas (map (#1 o #1) found)));
        val default_sort = Sign.defaultS thy;
        val _ = (witness @ needed) |> List.app (fn th =>
          Term.add_tvars (Thm.prop_of th) [] |> List.app (fn (_, S) =>
            if forall (member (op =) default_sort) S then ()
            else err ("witness or needed lemma restricts a type variable to class(es): " ^ commas S)));
        val hyps = map hol (Logic.strip_imp_prems (hd props));
        val _ =
          forall (fn p => eq_list (op aconv) (map hol (Logic.strip_imp_prems p), hyps)) props
            orelse err "its conclusions have different hypotheses";
        val concls = map (hol o Logic.strip_imp_concl) props;
        val _ = concls |> List.app (fn c =>
          (case strip_all c of
            Const (\<^const_name>\<open>implies\<close>, _) $ _ $ _ =>
              err ("write every hypothesis under 'assumes', not in the conclusion: " ^ show c)
          | _ => ()));
        val classes = maps (fn p => maps #2 (Term.add_tvars p [])) props;
        val _ = classes |> List.app (fn c =>
          if in_project (#theory_long_name (Name_Space.the_entry (Sign.class_space thy) c))
          then err ("class " ^ c ^ " hides a hypothesis") else ());

        val concl = foldr1 HOLogic.mk_conj concls;
        fun without i =
          (case nth_drop i hyps of
            [] => concl
          | rest => HOLogic.mk_imp (foldr1 HOLogic.mk_conj rest, concl));
        val _ =
          length needed = length hyps orelse
            err (string_of_int (length hyps) ^ " hypotheses, but " ^
              string_of_int (length needed) ^ " lemmas that show they are needed");
        val _ = needed |> map_index (fn (i, th) =>
          let
            fun bad () = err ("lemma " ^ string_of_int (i + 1) ^ " must be: not (for all variables) " ^
              show (without i) ^ "\nbut it is: " ^ show (Thm.prop_of th));
          in
            (case try HOLogic.dest_Trueprop (contract (Thm.prop_of th)) of
              SOME (Const (\<^const_name>\<open>Not\<close>, _) $ t) =>
                if Pattern.matches thy (without i, strip_all t) then () else bad ()
            | _ => bad ())
          end);

        val found = dependencies (maps term_items (props @ map Thm.prop_of witness));
        val out = map declared_at (filter is_project found);
        val _ = Export.export thy (Path.binding0 (Path.explode ("statements/" ^ id)))
          [XML.Text (cat_lines (sort_distinct string_ord out) ^ "\n")];
      in writeln (id ^ ": " ^ string_of_int (length hyps) ^ " hypotheses, all needed") end;
  end;
\<close>

ML \<open>
  check_statement "THM-01"
    @{thms cspace_confinement}
    []
    @{thms needed_step_confinement needed_uses_confinement};
  check_statement "THM-02"
    @{thms cdt_revocability}
    []
    @{thms needed_reachable_cdt};
  check_statement "THM-03"
    @{thms badge_uniqueness}
    []
    @{thms needed_reachable_badge};
  check_statement "THM-04"
    @{thms rights_monotonic}
    []
    @{thms needed_reachable_rights};
  check_statement "THM-05"
    @{thms flow_admissibility}
    @{thms flow_admissibility_nonvacuous}
    @{thms needed_reachable_flow};
  check_statement "THM-06"
    @{thms taint_monotonic}
    @{thms taint_monotonic_nonvacuous}
    @{thms needed_steps_taint};
  check_statement "THM-07"
    @{thms revocation_cleanup}
    @{thms revocation_cleanup_nonvacuous}
    @{thms needed_reachable_cleanup needed_step_cleanup needed_live_cleanup};
  check_statement "THM-08"
    @{thms sanitised_declassification}
    @{thms sanitised_declassification_nonvacuous}
    @{thms needed_sys_ok_release needed_sole_caller needed_tight_config needed_high_domain
      needed_visible_change};
  check_statement "THM-09"
    @{thms dynamic_confidentiality}
    @{thms dynamic_confidentiality_nonvacuous}
    @{thms needed_tight_run needed_sys_ok_run_s needed_sys_ok_run_t needed_ylow needed_unshared_s
      needed_unshared_t needed_same_releases};
  check_statement "THM-12"
    @{thms dynamic_permission_noninterference}
    @{thms dynamic_permission_noninterference_nonvacuous}
    @{thms needed_tight needed_flow_ok_s needed_flow_ok_t needed_low_equiv};
\<close>

end
