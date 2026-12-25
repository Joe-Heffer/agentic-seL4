(*
 * SKELETON. THM-08: labelled data leaves only through a sanitiser, and then only
 * the message that the sanitiser accepted.
 *)

theory Agentic_Declassification
  imports Agentic_seL4.Agentic_Flow_Bridge
begin

section \<open>What a sanitiser releases\<close>

definition release ::
  "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> sys \<Rightarrow> (obj_id \<times> string) option" where
  "release g prog e s \<equiv> case e of
     Ask _ \<Rightarrow> None
   | Go p \<Rightarrow> (case prog p (y_seen s p) (y_taint s p) (y_caps s p) of
       DCall k d _ \<Rightarrow> (case y_caps s p k of
         Some c \<Rightarrow> (case g_san g (k_obj c) of
           Some (snk, ok) \<Rightarrow>
             if Call \<in> k_rights c \<and> g_kind g (k_obj c) = Some Sanitiser \<and> ok d then Some (snk, d) else None
         | None \<Rightarrow> None)
       | None \<Rightarrow> None)
     | _ \<Rightarrow> None)"

definition visible :: "config \<Rightarrow> label \<Rightarrow> (obj_id \<times> string) option \<Rightarrow> (obj_id \<times> string) option" where
  "visible g L r \<equiv> case r of
     Some (snk, d) \<Rightarrow> if g_label g snk \<subseteq> L then Some (snk, d) else None | None \<Rightarrow> None"

text \<open>
  The releases that an observer at L sees, with one entry for each event. This is the
  declassification bound: two secrets may be told apart only if these lists differ.
\<close>

fun releases ::
  "config \<Rightarrow> label \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> sys \<Rightarrow> (obj_id \<times> string) option list" where
  "releases g L prog [] s = []"
| "releases g L prog (e # es) s =
     visible g L (release g prog e s) # releases g L prog es (ystep g prog e s)"

lemma release_filtered:
  "release g prog e s = Some (snk, d) \<Longrightarrow> \<exists>x ok. g_san g x = Some (snk, ok) \<and> ok d"
  by (auto simp: release_def split: sys_event.splits dom_action.splits option.splits if_splits) blast

section \<open>Leaves\<close>

text \<open>A domain above L that releases nothing visible changes nothing visible.\<close>

lemma high_silent:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
    and "visible g L (release g prog (Go p) s) = None"
  shows "ylow g L s (ystep g prog (Go p) s)"
  sorry

text \<open>If it does release something, the observer learns that message and no more.\<close>

lemma high_release:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
    and "visible g L (release g prog (Go p) s) = Some (snk, d)"
  shows "ylow g L (put snk d s) (ystep g prog (Go p) s)"
  sorry

section \<open>THM-08\<close>

theorem sanitised_declassification:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
    and changed: "\<not> ylow g L s (ystep g prog (Go p) s)"
  shows "\<exists>snk d x ok.
    release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
    ylow g L (put snk d s) (ystep g prog (Go p) s)"
proof -
  have "visible g L (release g prog (Go p) s) \<noteq> None"
    using high_silent[OF assms(1-4)] changed by blast
  then obtain snk d where v: "visible g L (release g prog (Go p) s) = Some (snk, d)"
    by auto
  then have r: "release g prog (Go p) s = Some (snk, d)"
    by (auto simp: visible_def split: option.splits if_splits)
  show ?thesis
    using r release_filtered[OF r] high_release[OF assms(1-4) v] by blast
qed

section \<open>An example system, also used by the later witnesses\<close>

text \<open>
  An agent uses the network, is then granted the vault, reads it, loses the network,
  and reports through a sanitiser that accepts only the word report.
\<close>

definition x_config :: config where
  "x_config \<equiv> \<lparr>
    g_kind = [''vault'' \<mapsto> Store, ''net'' \<mapsto> Tool, ''san'' \<mapsto> Sanitiser],
    g_label = \<lambda>x. if x = ''vault'' then {''cred''} else {},
    g_clear = \<lambda>x. if x = ''vault'' then Some {''cred''} else if x = ''san'' then None else Some {},
    g_server = \<lambda>_. None,
    g_san = \<lambda>x. if x = ''san'' then Some (''net'', \<lambda>d. d = ''report'') else None,
    g_answer = \<lambda>_ r _. [r]\<rparr>"

definition x_data :: "string \<Rightarrow> obj_id \<Rightarrow> string" where
  "x_data v x \<equiv> if x = ''vault'' then v else ''''"

definition x_agent :: "pd_id \<Rightarrow> program" where
  "x_agent p h l caps \<equiv>
    if p \<noteq> ''agent'' then DIdle
    else if length h = 0 then DCall 1 ''hello'' False
    else if length h = 1 then DRead 2
    else if length h = 2 then DCall 1 ''secret'' False
    else DCall 3 ''report'' False"

definition x_before :: "sys_event list" where
  "x_before \<equiv> [Ask (SMint ''agent'' ''net'' {Call} 7), Go ''agent'',
    Ask (SGrant ''agent'' ''vault'' {Read}), Go ''agent'', Go ''agent'',
    Ask (SDeclassify ''agent'' ''san'' 9)]"

text \<open>The state after each event, so that each step is checked on its own.\<close>

definition x_net :: kcap where
  "x_net \<equiv> \<lparr>k_obj = ''net'', k_rights = {Call}, k_issued = {Call}, k_badge = Some 7, k_line = []\<rparr>"
definition x_lost :: kcap where
  "x_lost \<equiv> \<lparr>k_obj = ''net'', k_rights = {}, k_issued = {Call}, k_badge = Some 7, k_line = []\<rparr>"
definition x_vault :: kcap where
  "x_vault \<equiv> \<lparr>k_obj = ''vault'', k_rights = {Read}, k_issued = {Read}, k_badge = None, k_line = []\<rparr>"
definition x_san :: kcap where
  "x_san \<equiv> \<lparr>k_obj = ''san'', k_rights = {Call}, k_issued = {Call}, k_badge = Some 9, k_line = []\<rparr>"

definition x_state :: "string \<Rightarrow> label \<Rightarrow> (nat \<Rightarrow> kcap option) \<Rightarrow> nat \<Rightarrow> obs list \<Rightarrow> string list \<Rightarrow>
    badge set \<Rightarrow> badge set \<Rightarrow> sys" where
  "x_state v l caps n h net b b' \<equiv> \<lparr>
    y_taint = \<lambda>p. if p = ''agent'' then l else {},
    y_caps = \<lambda>p. if p = ''agent'' then caps else Map.empty,
    y_next = \<lambda>p. if p = ''agent'' then n else 1,
    y_seen = \<lambda>p. if p = ''agent'' then h else [],
    y_mem = \<lambda>x. if x = ''vault'' then v else '''',
    y_recv = \<lambda>x. if x = ''net'' then net else [],
    y_resp = \<lambda>_. '''',
    y_badges = \<lambda>x. if x = ''net'' then b else if x = ''san'' then b' else {},
    y_queue = \<lambda>_. [], y_calls = \<lambda>_. []\<rparr>"

lemmas x_step_defs = x_state_def x_net_def x_lost_def x_vault_def x_san_def x_config_def x_agent_def
  add_kcap_def issue_kcap_def use_kbadge_def unsafe_def is_mem_def raise_def settle_def client_def tell_def
  put_def cut_kcap_def clears_def outbound_def Let_def monitor_pd_def

abbreviation "x_caps1 \<equiv> [1 \<mapsto> x_net]"
abbreviation "x_caps2 \<equiv> [1 \<mapsto> x_lost, 2 \<mapsto> x_vault]"
abbreviation "x_caps3 \<equiv> [1 \<mapsto> x_lost, 2 \<mapsto> x_vault, 3 \<mapsto> x_san]"

lemma x0: "yboot (x_data v) (\<lambda>_. '''') = x_state v {} (Map.empty) 1 [] [] {} {}"
  by (simp add: yboot_def x_state_def x_data_def fun_eq_iff)

lemma x1: "ystep x_config x_agent (Ask (SMint ''agent'' ''net'' {Call} 7))
    (x_state v {} (Map.empty) 1 [] [] {} {}) = x_state v {} x_caps1 2 [] [] {7} {}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x2: "ystep x_config x_agent (Go ''agent'') (x_state v {} x_caps1 2 [] [] {7} {}) =
    x_state v {} x_caps1 2 [Data ['''']] [''hello''] {7} {}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x3: "ystep x_config x_agent (Ask (SGrant ''agent'' ''vault'' {Read}))
    (x_state v {} x_caps1 2 [Data ['''']] [''hello''] {7} {}) =
    x_state v {''cred''} x_caps2 3 [Data ['''']] [''hello''] {7} {}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x4: "ystep x_config x_agent (Go ''agent'') (x_state v {''cred''} x_caps2 3 [Data ['''']] [''hello''] {7} {}) =
    x_state v {''cred''} x_caps2 3 [Data [''''], Data [v]] [''hello''] {7} {}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x5: "ystep x_config x_agent (Go ''agent'')
    (x_state v {''cred''} x_caps2 3 [Data [''''], Data [v]] [''hello''] {7} {}) =
    x_state v {''cred''} x_caps2 3 [Data [''''], Data [v], Refused] [''hello''] {7} {}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x6: "ystep x_config x_agent (Ask (SDeclassify ''agent'' ''san'' 9))
    (x_state v {''cred''} x_caps2 3 [Data [''''], Data [v], Refused] [''hello''] {7} {}) =
    x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x7: "ystep x_config x_agent (Go ''agent'')
    (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}) =
    x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered'']]
      [''hello'', ''report''] {7} {9}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x_run: "yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. '''')) =
    x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}"
  by (simp only: x_before_def yrun_def fold_simps x0 x1 x2 x3 x4 x5 x6)

lemma x_last: "release x_config x_agent (Go ''agent'')
    (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}) = Some (''net'', ''report'')"
  by (simp add: release_def x_step_defs)

lemma x_tight: "tight_config x_config"
  by (simp add: tight_config_def open_sanitisers_def x_config_def)

lemma x_open: "open_sanitisers x_config"
  using x_tight by (simp add: tight_config_def)

lemma sanitised_declassification_nonvacuous:
  fixes v
  defines "s \<equiv> yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. ''''))"
  shows "sys_ok x_config s" "sole_caller s" "tight_config x_config" "\<not> y_taint s ''agent'' \<subseteq> {}"
    and "\<not> ylow x_config {} s (ystep x_config x_agent (Go ''agent'') s)"
proof -
  show "sys_ok x_config s" unfolding s_def by (rule sys_ok_run[OF x_open sys_ok_boot])
  show "sole_caller s" unfolding s_def x_run by (simp add: sole_caller_def x_state_def)
  show "tight_config x_config" by (rule x_tight)
  show "\<not> y_taint s ''agent'' \<subseteq> {}" unfolding s_def x_run by (simp add: x_state_def)
  have "y_recv s ''net'' \<noteq> y_recv (ystep x_config x_agent (Go ''agent'') s) ''net''"
    unfolding s_def x_run x7 by (simp add: x_state_def)
  moreover have "g_label x_config ''net'' = {}" by (simp add: x_config_def)
  ultimately have "yobj_view x_config {} s ''net'' \<noteq>
      yobj_view x_config {} (ystep x_config x_agent (Go ''agent'') s) ''net''"
    by (simp add: yobj_view_def del: ystep.simps)
  then show "\<not> ylow x_config {} s (ystep x_config x_agent (Go ''agent'') s)"
    using ylow_objD by blast
qed

end
