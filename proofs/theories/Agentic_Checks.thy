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
proof -
  have "raw_step full_state (OpTaint monitor_pd ''p'' {}) (ensure_pd ''p'' full_state)"
    by (auto simp: raw_step_def exec_raw_def do_taint_def ensure_pd_def monitor_pd_def Let_def split: option.split)
  moreover have "leave_servers full_state (ensure_pd ''p'' full_state) = ensure_pd ''p'' full_state"
    by (rule leave_same_caps) simp_all
  ultimately show ?thesis unfolding step_raw by metis
qed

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
  then have "raw_step bad_state ?a bad_state"
    using cap by (simp add: raw_step_def exec_raw_def bad_cap_def monitor_pd_def del: One_nat_def)
  then have "Agentic_Semantics.step bad_state ?a bad_state"
    using leave_same_caps[OF refl refl, of bad_state] unfolding step_raw by metis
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

text \<open>
  One domain p, a tool and a store that carry labels, and a store named out that the
  observer sees. No object is a sanitiser, so nothing is released, and a step that the
  observer notices breaks the theorem.
\<close>

definition d_config :: "label \<Rightarrow> config" where
  "d_config C \<equiv> \<lparr>g_kind = [''tool'' \<mapsto> Tool, ''store'' \<mapsto> Store, ''out'' \<mapsto> Store],
    g_label = \<lambda>x. if x = ''tool'' then {''a''} else if x = ''store'' then {''b''} else {},
    g_clear = \<lambda>x. if x = ''out'' then Some C else if x = ''tool'' then Some {''a''}
      else if x = ''store'' then Some {''b''} else Some {},
    g_server = \<lambda>_. None, g_san = \<lambda>_. None, g_answer = \<lambda>_ r _. [r]\<rparr>"

definition d_cap :: "obj_id \<Rightarrow> right set \<Rightarrow> badge option \<Rightarrow> kcap" where
  "d_cap x R b \<equiv> \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = b, k_line = []\<rparr>"

definition d_state :: "label \<Rightarrow> (nat \<Rightarrow> kcap option) \<Rightarrow> message list \<Rightarrow> sys" where
  "d_state l caps ms \<equiv> (yboot (\<lambda>_. '''') (\<lambda>_. ''''))\<lparr>
    y_taint := \<lambda>q. if q = ''p'' then l else {}, y_caps := \<lambda>q. if q = ''p'' then caps else Map.empty,
    y_next := \<lambda>_. 3, y_calls := \<lambda>x. if x = ''tool'' then ms else []\<rparr>"

lemmas d_defs = d_config_def d_cap_def d_state_def yboot_def sup_step_def dom_step_def leave_parts
  strip_def unserved_def lost_server_def

lemma d_tight: "tight_config (d_config {})"
  by (simp add: tight_config_def open_sanitisers_def d_config_def)

lemma d_sole: "sole_caller (d_state l caps [])"
  by (simp add: sole_caller_def d_state_def)

lemma d_taint: "y_taint (d_state l caps ms) ''p'' = l"
  by (simp add: d_state_def)

lemma d_no_release: "release (d_config C) prog e s \<noteq> Some r"
  by (simp add: release_def d_config_def split: sys_event.split dom_action.split option.split)

lemma d_idle_ok: "sys_ok (d_config {}) (d_state l Map.empty [])"
  by (auto simp: sys_ok_def caps_ok_def messages_ok_def lines_ok_def one_client_def client_def d_defs)

text \<open>A domain that may write to out, although it is tainted.\<close>

definition d_writer :: sys where
  "d_writer \<equiv> d_state {''a''} [1 \<mapsto> d_cap ''out'' {Write} None] []"

lemma d_write:
  "\<not> ylow (d_config C) {} d_writer (ystep (d_config C) (\<lambda>_ _ _ _. DWrite 1 ''x'') (Go ''p'') d_writer)"
proof
  let ?t = "ystep (d_config C) (\<lambda>_ _ _ _. DWrite 1 ''x'') (Go ''p'') d_writer"
  assume "ylow (d_config C) {} d_writer ?t"
  then have "yobj_view (d_config C) {} d_writer ''out'' = yobj_view (d_config C) {} ?t ''out''" by (rule ylow_objD)
  then show False by (simp add: yobj_view_def d_writer_def d_defs is_mem_def tell_def Let_def)
qed

lemma d_writer_ok: "sys_ok (d_config {''a''}) d_writer"
  by (auto simp: sys_ok_def caps_ok_def messages_ok_def lines_ok_def one_client_def client_def d_writer_def d_defs
      clears_def monitor_pd_def split: if_split_asm)

text \<open>
  The call of r is in flight, but only p holds the capability with its badge. When p
  reads the store, p loses that capability, and the call of r is aborted.
\<close>

definition d_shared :: sys where
  "d_shared \<equiv> d_state {''a''} [1 \<mapsto> d_cap ''tool'' {Call} (Some 7), 2 \<mapsto> d_cap ''store'' {Read} None]
    [(7, ''r'', ''hello'')]"

lemma d_shared_ok: "sys_ok (d_config {}) d_shared"
proof -
  have "holds d_shared ''p'' ''tool'' 7 Call"
    unfolding holds_def d_shared_def by (rule exI[of _ 1]) (simp add: d_defs)
  then have "\<exists>q. holds d_shared q ''tool'' 7 Call" by blast
  then have "messages_ok (d_config {}) d_shared"
    unfolding messages_ok_def by (simp add: d_shared_def d_defs monitor_pd_def)
  then show ?thesis
    by (auto simp: sys_ok_def caps_ok_def lines_ok_def one_client_def client_def d_shared_def d_defs
        clears_def outbound_def monitor_pd_def split: if_split_asm)
qed

lemma d_abort: "\<not> ylow (d_config {}) {} d_shared (ystep (d_config {}) (\<lambda>_ _ _ _. DRead 2) (Go ''p'') d_shared)"
proof
  let ?t = "ystep (d_config {}) (\<lambda>_ _ _ _. DRead 2) (Go ''p'') d_shared"
  have t: "y_calls ?t ''tool'' = []" "y_taint ?t ''r'' = {}"
    by (simp_all add: raise_def settle_calls holds_def d_shared_def d_defs is_mem_def tell_def cut_kcap_def
        clears_def monitor_pd_def Let_def)
  have s: "y_calls d_shared ''tool'' = [(7, ''r'', ''hello'')]" "y_taint d_shared ''r'' = {}"
    by (simp_all add: d_shared_def d_state_def)
  assume "ylow (d_config {}) {} d_shared ?t"
  then have "ydom_view {} d_shared ''r'' = ydom_view {} ?t ''r''" by (rule ylow_domD)
  then have "(\<lambda>x. filter (\<lambda>m. fst (snd m) = ''r'') (y_calls d_shared x)) =
      (\<lambda>x. filter (\<lambda>m. fst (snd m) = ''r'') (y_calls ?t x))"
    using s(2) t(2) unfolding ydom_view_def by (simp del: ystep.simps)
  from fun_cong[OF this, of "''tool''"] show False unfolding s(1) t(1) by simp
qed

lemma check_sanitised_declassification:
  fixes g :: config and s :: sys and p :: pd_id and L :: label and prog :: "pd_id \<Rightarrow> program"
  assumes "sys_ok g s" and "sole_caller s" and "tight_config g" and "\<not> y_taint s p \<subseteq> L"
    and "\<not> ylow g L s (ystep g prog (Go p) s)"
  shows "\<exists>snk d x ok.
    release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
    ylow g L (put snk d s) (ystep g prog (Go p) s)"
  by (fact sanitised_declassification[OF assms])

lemma check_sanitised_declassification_nonvacuous:
  fixes v :: string
  shows "sys_ok x_config (yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. '''')))"
    and "sole_caller (yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. '''')))"
    and "tight_config x_config"
    and "\<not> y_taint (yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. ''''))) ''agent'' \<subseteq> {}"
    and "\<not> ylow x_config {} (yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. '''')))
      (ystep x_config x_agent (Go ''agent'') (yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. ''''))))"
  by (fact sanitised_declassification_nonvacuous)+

lemma needed_sys_ok:
  "\<not> (\<forall>g s p L prog. sole_caller s \<and> tight_config g \<and> (\<not> y_taint s p \<subseteq> L) \<and> (\<not> ylow g L s (ystep g prog (Go p) s)) \<longrightarrow>
     (\<exists>snk d x ok. release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
       ylow g L (put snk d s) (ystep g prog (Go p) s)))"
proof -
  have "\<not> y_taint d_writer ''p'' \<subseteq> {}" "sole_caller d_writer" by (simp_all add: d_writer_def d_taint d_sole)
  then show ?thesis using d_tight d_write[of "{}"]
    by - (rule notI, drule spec[of _ "d_config {}"], drule spec[of _ d_writer], drule spec[of _ "''p''"], drule spec[of _ "{}"],
      drule spec[of _ "\<lambda>_ _ _ _. DWrite 1 ''x''"], simp add: d_no_release del: ystep.simps)
qed

lemma needed_sole_caller:
  "\<not> (\<forall>g s p L prog. sys_ok g s \<and> tight_config g \<and> (\<not> y_taint s p \<subseteq> L) \<and> (\<not> ylow g L s (ystep g prog (Go p) s)) \<longrightarrow>
     (\<exists>snk d x ok. release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
       ylow g L (put snk d s) (ystep g prog (Go p) s)))"
proof -
  have "\<not> y_taint d_shared ''p'' \<subseteq> {}" by (simp add: d_shared_def d_taint)
  then show ?thesis using d_shared_ok d_tight d_abort
    by - (rule notI, drule spec[of _ "d_config {}"], drule spec[of _ d_shared], drule spec[of _ "''p''"], drule spec[of _ "{}"],
      drule spec[of _ "\<lambda>_ _ _ _. DRead 2"], simp add: d_no_release del: ystep.simps)
qed

lemma needed_tight_config:
  "\<not> (\<forall>g s p L prog. sys_ok g s \<and> sole_caller s \<and> (\<not> y_taint s p \<subseteq> L) \<and> (\<not> ylow g L s (ystep g prog (Go p) s)) \<longrightarrow>
     (\<exists>snk d x ok. release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
       ylow g L (put snk d s) (ystep g prog (Go p) s)))"
proof -
  have "\<not> y_taint d_writer ''p'' \<subseteq> {}" "sole_caller d_writer" by (simp_all add: d_writer_def d_taint d_sole)
  then show ?thesis using d_writer_ok d_write[of "{''a''}"]
    by - (rule notI, drule spec[of _ "d_config {''a''}"], drule spec[of _ d_writer], drule spec[of _ "''p''"], drule spec[of _ "{}"],
      drule spec[of _ "\<lambda>_ _ _ _. DWrite 1 ''x''"], simp add: d_no_release del: ystep.simps)
qed

lemma needed_above_observer:
  "\<not> (\<forall>g s p L prog. sys_ok g s \<and> sole_caller s \<and> tight_config g \<and> (\<not> ylow g L s (ystep g prog (Go p) s)) \<longrightarrow>
     (\<exists>snk d x ok. release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
       ylow g L (put snk d s) (ystep g prog (Go p) s)))"
proof -
  let ?s = "d_state {} Map.empty []"
  let ?t = "ystep (d_config {}) (\<lambda>_ _ _ _. DRead 1) (Go ''p'') ?s"
  have "ydom_view {} ?s ''p'' \<noteq> ydom_view {} ?t ''p''" by (simp add: ydom_view_def d_defs tell_def)
  then have "\<not> ylow (d_config {}) {} ?s ?t" using ylow_domD by blast
  then show ?thesis using d_idle_ok[of "{}"] d_sole[of "{}" Map.empty] d_tight
    by - (rule notI, drule spec[of _ "d_config {}"], drule spec[of _ "d_state {} Map.empty []"], drule spec[of _ "''p''"], drule spec[of _ "{}"],
      drule spec[of _ "\<lambda>_ _ _ _. DRead 1"], simp add: d_no_release del: ystep.simps)
qed

lemma needed_visible_change:
  "\<not> (\<forall>g s p L prog. sys_ok g s \<and> sole_caller s \<and> tight_config g \<and> (\<not> y_taint s p \<subseteq> L) \<longrightarrow>
     (\<exists>snk d x ok. release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
       ylow g L (put snk d s) (ystep g prog (Go p) s)))"
proof -
  have "\<not> y_taint (d_state {''a''} Map.empty []) ''p'' \<subseteq> {}" by (simp add: d_taint)
  then show ?thesis using d_idle_ok[of "{''a''}"] d_sole[of "{''a''}" Map.empty] d_tight
    by - (rule notI, drule spec[of _ "d_config {}"], drule spec[of _ "d_state {''a''} Map.empty []"], drule spec[of _ "''p''"], drule spec[of _ "{}"],
      drule spec[of _ "\<lambda>_ _ _ _. DIdle"], simp add: d_no_release del: ystep.simps)
qed

section \<open>THM-09\<close>

lemma check_dynamic_confidentiality:
  fixes g :: config and L :: label and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and s t :: sys
  assumes "tight_config g" and "sys_ok g s" and "sys_ok g t" and "ylow g L s t"
    and "calls_unshared g prog es s" and "calls_unshared g prog es t"
    and "releases g L prog es s = releases g L prog es t"
  shows "ylow g L (yrun g prog es s) (yrun g prog es t)"
  by (fact dynamic_confidentiality[OF assms])

lemma check_dynamic_confidentiality_nonvacuous:
  shows "tight_config x_config \<and> sys_ok x_config (yboot (x_data ''0'') (\<lambda>_. '''')) \<and>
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

lemma d_silent: "release (d_config C) prog e s = None"
  using d_no_release[of C prog e s] by (cases "release (d_config C) prog e s") auto

lemma d_none_ok: "sys_ok (d_config C) (d_state l Map.empty [])"
  by (auto simp: sys_ok_def caps_ok_def messages_ok_def lines_ok_def one_client_def client_def d_defs)

lemma d_differs:
  defines "s \<equiv> d_writer" and "t \<equiv> d_state {''a''} Map.empty []"
    and "prog \<equiv> \<lambda>_ _ _ _. DWrite 1 ''x''"
  shows "ylow (d_config C) {} s t" "calls_unshared (d_config C) prog [Go ''p''] s"
    "calls_unshared (d_config C) prog [Go ''p''] t"
    "releases (d_config C) {} prog [Go ''p''] s = releases (d_config C) {} prog [Go ''p''] t"
    "\<not> ylow (d_config C) {} (yrun (d_config C) prog [Go ''p''] s) (yrun (d_config C) prog [Go ''p''] t)"
proof -
  show "ylow (d_config C) {} s t"
    by (simp add: s_def t_def d_writer_def ylow_def ydom_view_def yobj_view_def d_state_def yboot_def fun_eq_iff)
  show "calls_unshared (d_config C) prog [Go ''p''] s" "calls_unshared (d_config C) prog [Go ''p''] t"
    unfolding s_def t_def d_writer_def prog_def
    by (rule unshared_one; rule no_calls_sole; simp add: d_defs is_mem_def tell_def Let_def settle_calls fun_eq_iff)+
  show "releases (d_config C) {} prog [Go ''p''] s = releases (d_config C) {} prog [Go ''p''] t"
    by (simp add: d_silent)
  have "y_mem (ystep (d_config C) prog (Go ''p'') s) ''out'' \<noteq> y_mem (ystep (d_config C) prog (Go ''p'') t) ''out''"
    by (simp add: s_def t_def d_writer_def prog_def d_defs is_mem_def tell_def Let_def)
  moreover have "g_label (d_config C) ''out'' = {}" by (simp add: d_config_def)
  ultimately show "\<not> ylow (d_config C) {} (yrun (d_config C) prog [Go ''p''] s) (yrun (d_config C) prog [Go ''p''] t)"
    unfolding yrun_one using ylow_objD[of "d_config C" "{}" _ _ "''out''"]
    by (auto simp: yobj_view_def simp del: ystep.simps)
qed

lemma needed_tight_run:
  "\<not> (\<forall>g L prog es s t. sys_ok g s \<and> sys_ok g t \<and> ylow g L s t \<and> calls_unshared g prog es s \<and>
     calls_unshared g prog es t \<and> (releases g L prog es s = releases g L prog es t) \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
  using d_differs[of "{''a''}"] d_writer_ok d_none_ok by blast

lemma needed_sys_ok_run_s:
  "\<not> (\<forall>g L prog es s t. tight_config g \<and> sys_ok g t \<and> ylow g L s t \<and> calls_unshared g prog es s \<and>
     calls_unshared g prog es t \<and> (releases g L prog es s = releases g L prog es t) \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
  using d_differs[of "{}"] d_tight d_none_ok by blast

lemma needed_sys_ok_run_t:
  "\<not> (\<forall>g L prog es s t. tight_config g \<and> sys_ok g s \<and> ylow g L s t \<and> calls_unshared g prog es s \<and>
     calls_unshared g prog es t \<and> (releases g L prog es s = releases g L prog es t) \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
  using d_differs[of "{}"] d_tight d_none_ok ylow_sym by metis

lemma needed_ylow:
  "\<not> (\<forall>g L prog es s t. tight_config g \<and> sys_ok g s \<and> sys_ok g t \<and> calls_unshared g prog es s \<and>
     calls_unshared g prog es t \<and> (releases g L prog es s = releases g L prog es t) \<longrightarrow>
     ylow g L (yrun g prog es s) (yrun g prog es t))"
proof -
  let ?g = "d_config {}" and ?s = "\<lambda>v. yboot (\<lambda>_. v) (\<lambda>_. '''')"
  have "\<not> ylow ?g {} (yrun ?g prog [] (?s ''0'')) (yrun ?g prog [] (?s ''1''))" for prog
  proof
    assume "ylow ?g {} (yrun ?g prog [] (?s ''0'')) (yrun ?g prog [] (?s ''1''))"
    from ylow_objD[OF this, of "''out''"] show False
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
  "c_state caps \<equiv> (d_state {''a''} caps [(7, ''r'', ''m'')])\<lparr>y_caps := \<lambda>q. if q = ''p'' then caps
    else if q = ''r'' then [1 \<mapsto> d_cap ''tool'' {Call} (Some 7)] else Map.empty\<rparr>"

lemma c_differs:
  defines "s \<equiv> c_state [1 \<mapsto> d_cap ''tool'' {Call} (Some 7)]" and "t \<equiv> c_state Map.empty"
    and "g \<equiv> d_config {}" and "es \<equiv> [Ask (SRevoke (''r'', 1))]"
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
    by (simp add: es_def g_def d_silent)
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
    by (auto simp: s_def g_def c_state_def d_defs kcap_at_def settle_calls drop_below_def set_kcap_def holds_def
        intro!: exI[of _ "''p''"])
  have low: "y_taint (ystep g prog (Ask (SRevoke (''r'', 1))) s) ''r'' \<subseteq> {}"
    by (simp add: s_def c_state_def d_state_def yboot_def kcap_at_def drop_below_def set_kcap_def sup_step_def leave_parts)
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

section \<open>THM-10\<close>

lemma check_revocation_no_covert_channel:
  fixes g :: config and s t :: sys and L :: label and k :: slot and R :: "right set"
  assumes "tight_config g" and "sys_ok g s" and "sys_ok g t" and "sole_caller s" and "sole_caller t"
    and "ylow g L s t"
  shows "ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t)"
    and "ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)"
  by (fact revocation_no_covert_channel[OF assms])+

lemma check_revocation_no_covert_channel_nonvacuous:
  shows "\<exists>s t. sys_ok x_config s \<and> sys_ok x_config t \<and> sole_caller s \<and> sole_caller t \<and>
     tight_config x_config \<and> ylow x_config {} s t \<and> \<not> y_taint s ''agent'' \<subseteq> {} \<and>
     kcap_at s (''agent'', 1) \<noteq> None \<and> kcap_at t (''agent'', 1) = None \<and>
     (\<forall>p i c. y_taint s p \<subseteq> {} \<and> y_caps s p i = Some c \<longrightarrow> (''agent'', 1) \<notin> fst ` set (k_line c))"
  by (fact revocation_no_covert_channel_nonvacuous)

text \<open>
  A tool that the observer sees has a message from the badge 7 queued. Domain p is above
  the observer and domain r is not.
\<close>

definition m_config :: "label \<Rightarrow> config" where
  "m_config C \<equiv> \<lparr>g_kind = [''net'' \<mapsto> Tool], g_label = \<lambda>_. {}, g_clear = \<lambda>_. Some C,
    g_server = \<lambda>_. None, g_san = \<lambda>_. None, g_answer = \<lambda>_ r _. [r]\<rparr>"

definition m_state :: "bool \<Rightarrow> bool \<Rightarrow> sys" where
  "m_state p r \<equiv> (yboot (\<lambda>_. '''') (\<lambda>_. ''''))\<lparr>
    y_taint := \<lambda>q. if q = ''p'' then {''a''} else {},
    y_caps := \<lambda>q. if q = ''p'' \<and> p \<or> q = ''r'' \<and> r then [1 \<mapsto> d_cap ''net'' {Write} (Some 7)] else Map.empty,
    y_next := \<lambda>_. 3, y_queue := \<lambda>x. if x = ''net'' then [(7, ''r'', ''m'')] else []\<rparr>"

lemmas m_defs = m_config_def m_state_def d_cap_def yboot_def sup_step_def dom_step_def leave_parts
  strip_def unserved_def lost_server_def

lemma m_tight: "tight_config (m_config {})"
  by (simp add: tight_config_def open_sanitisers_def m_config_def)

lemma m_sole: "sole_caller (m_state p r)"
  by (rule no_calls_sole) (simp add: m_defs)

lemma m_high: "\<not> y_taint (m_state p r) ''p'' \<subseteq> {}"
  by (simp add: m_state_def)

lemma m_low: "ylow (m_config C) {} (m_state p r) (m_state q r)"
  by (simp add: ylow_def ydom_view_def yobj_view_def m_state_def yboot_def fun_eq_iff)

lemma m_ok: "p \<or> r \<Longrightarrow> p \<longrightarrow> ''a'' \<in> C \<Longrightarrow> sys_ok (m_config C) (m_state p r)"
  by (auto simp: m_defs sys_ok_def caps_ok_def messages_ok_def lines_ok_def one_client_def client_def
      holds_def outbound_def clears_def monitor_pd_def split: if_split_asm)

lemma m_queue: "y_queue s ''net'' \<noteq> y_queue t ''net'' \<Longrightarrow> \<not> ylow (m_config C) {} s t"
  using ylow_objD[of "m_config C" "{}" s t "''net''"] by (auto simp: yobj_view_def m_config_def)

lemma m_revoke:
  "y_queue (sup_step (m_config C) (SRevoke (''r'', 1)) (m_state True True)) ''net'' = [(7, ''r'', ''m'')]"
  "y_queue (sup_step (m_config C) (SRevoke (''r'', 1)) (m_state False True)) ''net'' = []"
  "y_queue (sup_step (m_config C) (SRevoke (''p'', 1)) (m_state True False)) ''net'' = []"
  by (auto simp: m_defs kcap_at_def settle_queue drop_below_def set_kcap_def holds_def intro!: exI[of _ "''p''"])

text \<open>If p holds a copy of the capability that r loses, the message stays queued.\<close>

lemma m_differs:
  "\<not> ylow (m_config C) {} (sup_step (m_config C) (SRevoke (''r'', 1)) (m_state True True))
     (sup_step (m_config C) (SRevoke (''r'', 1)) (m_state False True))"
  by (rule m_queue) (simp only: m_revoke, simp)

lemma needed_tight_revoke:
  "\<not> (\<forall>g s t L k R. sys_ok g s \<and> sys_ok g t \<and> sole_caller s \<and> sole_caller t \<and> ylow g L s t \<longrightarrow>
     (ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t) \<and>
     ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)))"
  using m_differs[of "{''a''}"] m_ok[of True True "{''a''}"] m_ok[of False True "{''a''}"] m_sole m_low by blast

lemma needed_sys_ok_revoke_s:
  "\<not> (\<forall>g s t L k R. tight_config g \<and> sys_ok g t \<and> sole_caller s \<and> sole_caller t \<and> ylow g L s t \<longrightarrow>
     (ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t) \<and>
     ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)))"
  using m_differs[of "{}"] m_ok[of False True "{}"] m_tight m_sole m_low by blast

lemma needed_sys_ok_revoke_t:
  "\<not> (\<forall>g s t L k R. tight_config g \<and> sys_ok g s \<and> sole_caller s \<and> sole_caller t \<and> ylow g L s t \<longrightarrow>
     (ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t) \<and>
     ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)))"
  using m_differs[of "{}", THEN contrapos_nn, OF ylow_sym] m_ok[of False True "{}"] m_tight m_sole m_low by blast

text \<open>The runs of c_differs, one step at a time.\<close>

lemma c_revoke:
  defines "s \<equiv> c_state [1 \<mapsto> d_cap ''tool'' {Call} (Some 7)]" and "t \<equiv> c_state Map.empty"
  shows "sys_ok (d_config {}) s" "sys_ok (d_config {}) t" "sole_caller t" "ylow (d_config {}) {} s t"
    "\<not> ylow (d_config {}) {} (sup_step (d_config {}) (SRevoke (''r'', 1)) s) (sup_step (d_config {}) (SRevoke (''r'', 1)) t)"
  using c_differs(1-3) c_differs(6)[unfolded yrun_one] calls_unshared_Cons(1)[OF c_differs(4)]
  unfolding s_def t_def by (simp_all only: ystep.simps not_False_eq_True)

lemma needed_sole_revoke_s:
  "\<not> (\<forall>g s t L k R. tight_config g \<and> sys_ok g s \<and> sys_ok g t \<and> sole_caller t \<and> ylow g L s t \<longrightarrow>
     (ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t) \<and>
     ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)))"
  using c_revoke d_tight by blast

lemma needed_sole_revoke_t:
  "\<not> (\<forall>g s t L k R. tight_config g \<and> sys_ok g s \<and> sys_ok g t \<and> sole_caller s \<and> ylow g L s t \<longrightarrow>
     (ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t) \<and>
     ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)))"
  using c_revoke(1-4) c_revoke(5)[THEN contrapos_nn, OF ylow_sym] d_tight ylow_sym by blast

lemma needed_ylow_revoke:
  "\<not> (\<forall>g s t L k R. tight_config g \<and> sys_ok g s \<and> sys_ok g t \<and> sole_caller s \<and> sole_caller t \<longrightarrow>
     (ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t) \<and>
     ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)))"
proof -
  let ?s = "\<lambda>v. yboot (\<lambda>_. v) (\<lambda>_. '''')" and ?r = "sup_step (d_config {}) (SRevoke (''p'', 1))"
  have "\<not> ylow (d_config {}) {} (?r (?s ''0'')) (?r (?s ''1''))"
  proof
    assume "ylow (d_config {}) {} (?r (?s ''0'')) (?r (?s ''1''))"
    from ylow_objD[OF this, of "''out''"] show False
      by (simp add: yobj_view_def d_config_def yboot_def kcap_at_def sup_step_def leave_parts)
  qed
  then show ?thesis using d_tight sys_ok_boot private_sole[OF private_boot] by blast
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

section \<open>THM-13\<close>

lemma check_high_revocation_invisible:
  fixes g :: config and s :: sys and L :: label and k :: slot and R :: "right set"
  assumes "tight_config g" and "sys_ok g s" and "sole_caller s" and "\<not> y_taint s (fst k) \<subseteq> L"
    and "\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> fst ` set (k_line c)"
  shows "ylow g L s (sup_step g (SRevoke k) s)"
    and "ylow g L s (sup_step g (SNarrow k R) s)"
  by (fact high_revocation_invisible[OF assms])+

text \<open>Domain p alone holds the capability behind the queued message, and loses it.\<close>

lemma m_revoke_seen:
  "\<not> ylow (m_config C) {} (m_state True False) (sup_step (m_config C) (SRevoke (''p'', 1)) (m_state True False))"
  by (rule m_queue) (simp only: m_revoke, simp add: m_state_def)

lemma m_no_line: "y_caps (m_state p r) q i = Some c \<Longrightarrow> k_line c = []"
  by (auto simp: m_state_def d_cap_def split: if_split_asm)

lemma needed_tight_high_revoke:
  "\<not> (\<forall>g s L k R. sys_ok g s \<and> sole_caller s \<and> (\<not> y_taint s (fst k) \<subseteq> L) \<and>
     (\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> fst ` set (k_line c)) \<longrightarrow>
     (ylow g L s (sup_step g (SRevoke k) s) \<and> ylow g L s (sup_step g (SNarrow k R) s)))"
  using m_revoke_seen[of "{''a''}"] m_ok[of True False "{''a''}"] m_sole m_high[of True False]
  by - (rule notI, drule spec[of _ "m_config {''a''}"], drule spec[of _ "m_state True False"], drule spec[of _ "{}"],
    drule spec[of _ "(''p'', 1)"], auto dest!: m_no_line)

lemma needed_sys_ok_high_revoke:
  "\<not> (\<forall>g s L k R. tight_config g \<and> sole_caller s \<and> (\<not> y_taint s (fst k) \<subseteq> L) \<and>
     (\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> fst ` set (k_line c)) \<longrightarrow>
     (ylow g L s (sup_step g (SRevoke k) s) \<and> ylow g L s (sup_step g (SNarrow k R) s)))"
  using m_revoke_seen[of "{}"] m_tight m_sole m_high[of True False]
  by - (rule notI, drule spec[of _ "m_config {}"], drule spec[of _ "m_state True False"], drule spec[of _ "{}"],
    drule spec[of _ "(''p'', 1)"], auto dest!: m_no_line)

text \<open>In d_shared, the call of r is backed by the capability of p, so it goes when p loses that.\<close>

lemma d_shared_seen:
  assumes "y_calls t ''tool'' = []" "y_taint t ''r'' = {}"
  shows "\<not> ylow (d_config {}) {} d_shared t"
proof
  assume low: "ylow (d_config {}) {} d_shared t"
  have "y_taint d_shared ''r'' \<subseteq> {}" by (simp add: d_shared_def d_state_def)
  from ylow_calls_own[OF low this, of "''tool''"] show False
    using assms(1) by (simp add: d_shared_def d_state_def)
qed

lemma needed_sole_high_revoke:
  "\<not> (\<forall>g s L k R. tight_config g \<and> sys_ok g s \<and> (\<not> y_taint s (fst k) \<subseteq> L) \<and>
     (\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> fst ` set (k_line c)) \<longrightarrow>
     (ylow g L s (sup_step g (SRevoke k) s) \<and> ylow g L s (sup_step g (SNarrow k R) s)))"
proof -
  have "\<not> ylow (d_config {}) {} d_shared (sup_step (d_config {}) (SRevoke (''p'', 1)) d_shared)"
    by (rule d_shared_seen)
      (auto simp: d_shared_def d_defs kcap_at_def settle_calls drop_below_def set_kcap_def holds_def)
  moreover have "\<not> y_taint d_shared ''p'' \<subseteq> {}" by (simp add: d_shared_def d_taint)
  moreover have "k_line c = []" if "y_caps d_shared q i = Some c" for q i c
    using that by (auto simp: d_shared_def d_state_def d_cap_def split: if_split_asm)
  ultimately show ?thesis using d_shared_ok d_tight
    by - (rule notI, drule spec[of _ "d_config {}"], drule spec[of _ d_shared], drule spec[of _ "{}"],
      drule spec[of _ "(''p'', 1)"], fastforce)
qed

text \<open>
  Domain r is within the observer's view, and holds a capability that p may have passed on.
\<close>

definition l_state :: "(slot \<times> right set) list \<Rightarrow> sys" where
  "l_state line \<equiv> (yboot (\<lambda>_. '''') (\<lambda>_. ''''))\<lparr>
    y_taint := \<lambda>q. if q = ''p'' then {''a''} else {},
    y_caps := \<lambda>q. if q = ''p'' then [1 \<mapsto> d_cap ''out'' {Read} None]
      else if q = ''r'' then [1 \<mapsto> (d_cap ''out'' {Read} None)\<lparr>k_line := line\<rparr>] else Map.empty,
    y_next := \<lambda>_. 3\<rparr>"

lemma l_ok: "line = [] \<or> line = [((''p'', 1), {Read})] \<Longrightarrow> sys_ok (d_config {}) (l_state line)"
  by (auto simp: l_state_def d_defs sys_ok_def caps_ok_def messages_ok_def lines_ok_def one_client_def client_def
      kcap_at_def outbound_def monitor_pd_def split: if_split_asm)

lemma l_sole: "sole_caller (l_state line)"
  by (rule no_calls_sole) (simp add: l_state_def yboot_def)

lemma l_seen:
  assumes "y_caps t ''r'' 1 = None"
  shows "\<not> ylow (d_config {}) {} (l_state line) t"
proof
  assume "ylow (d_config {}) {} (l_state line) t"
  then have "y_caps t ''r'' = y_caps (l_state line) ''r''" by (rule ylow_dom(2)) (simp add: l_state_def)
  then show False using assms by (simp add: l_state_def)
qed

lemma needed_high_revoke:
  "\<not> (\<forall>g s L k R. tight_config g \<and> sys_ok g s \<and> sole_caller s \<and>
     (\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> fst ` set (k_line c)) \<longrightarrow>
     (ylow g L s (sup_step g (SRevoke k) s) \<and> ylow g L s (sup_step g (SNarrow k R) s)))"
proof -
  have "\<not> ylow (d_config {}) {} (l_state []) (sup_step (d_config {}) (SRevoke (''r'', 1)) (l_state []))"
    by (rule l_seen) (simp add: l_state_def d_defs kcap_at_def drop_below_def set_kcap_def)
  moreover have "k_line c = []" if "y_caps (l_state []) q i = Some c" for q i c
    using that by (auto simp: l_state_def d_cap_def split: if_split_asm)
  ultimately show ?thesis using l_ok[of "[]"] l_sole[of "[]"] d_tight
    by - (rule notI, drule spec[of _ "d_config {}"], drule spec[of _ "l_state []"], drule spec[of _ "{}"],
      drule spec[of _ "(''r'', 1)"], fastforce)
qed

lemma needed_no_low_descendant:
  "\<not> (\<forall>g s L k R. tight_config g \<and> sys_ok g s \<and> sole_caller s \<and> (\<not> y_taint s (fst k) \<subseteq> L) \<longrightarrow>
     (ylow g L s (sup_step g (SRevoke k) s) \<and> ylow g L s (sup_step g (SNarrow k R) s)))"
proof -
  let ?s = "l_state [((''p'', 1), {Read})]"
  have "\<not> ylow (d_config {}) {} ?s (sup_step (d_config {}) (SRevoke (''p'', 1)) ?s)"
    by (rule l_seen) (simp add: l_state_def d_defs kcap_at_def drop_below_def set_kcap_def)
  moreover have "\<not> y_taint ?s (fst (''p'', 1 :: nat)) \<subseteq> {}" by (simp add: l_state_def)
  ultimately show ?thesis using l_ok l_sole d_tight by blast
qed

section \<open>THM-14\<close>

lemma check_high_taint_rise_invisible:
  fixes g :: config and s :: sys and p :: pd_id and L l :: label
  assumes "tight_config g" and "sys_ok g s" and "sole_caller s" and "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (sup_step g (STaint p l) s)"
  by (fact high_taint_rise_invisible[OF assms])

lemma m_taint_seen:
  assumes "C \<subseteq> {''a''}"
  shows "\<not> ylow (m_config C) {} (m_state True False) (sup_step (m_config C) (STaint ''p'' {''b''}) (m_state True False))"
proof (rule m_queue)
  have "''b'' \<notin> C" using assms by auto
  then have "y_queue (sup_step (m_config C) (STaint ''p'' {''b''}) (m_state True False)) ''net'' = []"
    by (auto simp: m_defs raise_def settle_queue holds_def cut_kcap_def clears_def monitor_pd_def split: if_split_asm)
  then show "y_queue (m_state True False) ''net'' \<noteq>
      y_queue (sup_step (m_config C) (STaint ''p'' {''b''}) (m_state True False)) ''net''"
    by (simp add: m_state_def)
qed

lemma needed_tight_taint:
  "\<not> (\<forall>g s L p l. sys_ok g s \<and> sole_caller s \<and> (\<not> y_taint s p \<subseteq> L) \<longrightarrow> ylow g L s (sup_step g (STaint p l) s))"
  using m_taint_seen[of "{''a''}"] m_ok[of True False "{''a''}"] m_sole m_high by blast

lemma needed_sys_ok_taint:
  "\<not> (\<forall>g s L p l. tight_config g \<and> sole_caller s \<and> (\<not> y_taint s p \<subseteq> L) \<longrightarrow> ylow g L s (sup_step g (STaint p l) s))"
  using m_taint_seen[of "{}"] m_tight m_sole m_high by blast

lemma needed_sole_taint:
  "\<not> (\<forall>g s L p l. tight_config g \<and> sys_ok g s \<and> (\<not> y_taint s p \<subseteq> L) \<longrightarrow> ylow g L s (sup_step g (STaint p l) s))"
proof -
  have "\<not> ylow (d_config {}) {} d_shared (sup_step (d_config {}) (STaint ''p'' {''b''}) d_shared)"
    by (rule d_shared_seen)
      (auto simp: d_shared_def d_defs raise_def settle_calls holds_def cut_kcap_def clears_def monitor_pd_def)
  moreover have "\<not> y_taint d_shared ''p'' \<subseteq> {}" by (simp add: d_shared_def d_taint)
  ultimately show ?thesis using d_shared_ok d_tight by blast
qed

lemma needed_high_taint:
  "\<not> (\<forall>g s L p l. tight_config g \<and> sys_ok g s \<and> sole_caller s \<longrightarrow> ylow g L s (sup_step g (STaint p l) s))"
proof -
  let ?s = "d_state {} Map.empty []"
  have "\<not> ylow (d_config {}) {} ?s (sup_step (d_config {}) (STaint ''p'' {''b''}) ?s)"
  proof
    assume "ylow (d_config {}) {} ?s (sup_step (d_config {}) (STaint ''p'' {''b''}) ?s)"
    from ylow_dom(1)[OF this, of "''p''"] show False
      by (simp add: d_defs raise_def monitor_pd_def)
  qed
  then show ?thesis using d_idle_ok d_sole d_tight by blast
qed

section \<open>No oracles\<close>

text \<open>
  Fails if any theorem above depends on an oracle, which includes \<open>sorry\<close>. This
  follows the whole derivation, so it also covers the lemmas used by the proofs.
\<close>

ML \<open>
  val checked =
    @{thms lost_buffer_ends_access check_cspace_confinement needed_step_confinement needed_uses_confinement
      check_cdt_revocability needed_reachable_cdt
      check_badge_uniqueness needed_reachable_badge
      check_rights_monotonic needed_reachable_rights
      check_flow_admissibility check_flow_admissibility_nonvacuous needed_reachable_flow
      check_taint_monotonic check_taint_monotonic_nonvacuous needed_steps_taint
      check_revocation_cleanup check_revocation_cleanup_nonvacuous
      needed_reachable_cleanup needed_step_cleanup needed_live_cleanup
      check_sanitised_declassification check_sanitised_declassification_nonvacuous
      needed_sys_ok needed_sole_caller needed_tight_config needed_above_observer needed_visible_change
      check_dynamic_confidentiality check_dynamic_confidentiality_nonvacuous
      needed_tight_run needed_sys_ok_run_s needed_sys_ok_run_t needed_ylow needed_unshared_s
      needed_unshared_t needed_same_releases
      check_revocation_no_covert_channel check_revocation_no_covert_channel_nonvacuous
      needed_tight_revoke needed_sys_ok_revoke_s needed_sys_ok_revoke_t needed_sole_revoke_s
      needed_sole_revoke_t needed_ylow_revoke
      check_high_revocation_invisible
      needed_tight_high_revoke needed_sys_ok_high_revoke needed_sole_high_revoke needed_high_revoke
      needed_no_low_descendant
      check_high_taint_rise_invisible
      needed_tight_taint needed_sys_ok_taint needed_sole_taint needed_high_taint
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
    @{thms needed_sys_ok needed_sole_caller needed_tight_config needed_above_observer needed_visible_change};
  check_statement "THM-09"
    @{thms dynamic_confidentiality}
    @{thms dynamic_confidentiality_nonvacuous}
    @{thms needed_tight_run needed_sys_ok_run_s needed_sys_ok_run_t needed_ylow needed_unshared_s
      needed_unshared_t needed_same_releases};
  check_statement "THM-10"
    @{thms revocation_no_covert_channel}
    @{thms revocation_no_covert_channel_nonvacuous}
    @{thms needed_tight_revoke needed_sys_ok_revoke_s needed_sys_ok_revoke_t needed_sole_revoke_s
      needed_sole_revoke_t needed_ylow_revoke};
  check_statement "THM-13"
    @{thms high_revocation_invisible}
    @{thms revocation_no_covert_channel_nonvacuous}
    @{thms needed_tight_high_revoke needed_sys_ok_high_revoke needed_sole_high_revoke needed_high_revoke
      needed_no_low_descendant};
  check_statement "THM-14"
    @{thms high_taint_rise_invisible}
    @{thms revocation_no_covert_channel_nonvacuous}
    @{thms needed_tight_taint needed_sys_ok_taint needed_sole_taint needed_high_taint};
  check_statement "THM-12"
    @{thms dynamic_permission_noninterference}
    @{thms dynamic_permission_noninterference_nonvacuous}
    @{thms needed_tight needed_flow_ok_s needed_flow_ok_t needed_low_equiv};
\<close>

end
