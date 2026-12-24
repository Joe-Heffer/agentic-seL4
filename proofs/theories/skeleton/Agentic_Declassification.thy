(*
 * SKELETON. THM-08: labelled data leaves only through a sanitiser, and then only
 * the message that the sanitiser accepted.
 *)

theory Agentic_Declassification
  imports Agentic_Flow_System
begin

section \<open>What a sanitiser releases\<close>

definition release ::
  "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> sys \<Rightarrow> (obj_id \<times> string) option" where
  "release g prog e s \<equiv> case e of
     Ask _ \<Rightarrow> None
   | Go p \<Rightarrow> (case prog p (y_seen s p) (y_taint s p) (y_caps s p) of
       DCall k d _ \<Rightarrow> (case y_caps s p k of
         Some c \<Rightarrow> (case g_san g (k_obj c) of
           Some (snk, ok) \<Rightarrow> if Call \<in> k_rights c \<and> ok d then Some (snk, d) else None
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
  assumes "sys_ok g s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
    and "visible g L (release g prog (Go p) s) = None"
  shows "ylow g L s (ystep g prog (Go p) s)"
  sorry

text \<open>If it does release something, the observer learns that message and no more.\<close>

lemma high_release:
  assumes "sys_ok g s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
    and "visible g L (release g prog (Go p) s) = Some (snk, d)"
  shows "ylow g L (put snk d s) (ystep g prog (Go p) s)"
  sorry

section \<open>THM-08\<close>

theorem sanitised_declassification:
  assumes "sys_ok g s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
    and changed: "\<not> ylow g L s (ystep g prog (Go p) s)"
  shows "\<exists>snk d x ok.
    release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
    ylow g L (put snk d s) (ystep g prog (Go p) s)"
proof -
  have "visible g L (release g prog (Go p) s) \<noteq> None"
    using high_silent[OF assms(1-3)] changed by blast
  then obtain snk d where v: "visible g L (release g prog (Go p) s) = Some (snk, d)"
    by auto
  then have r: "release g prog (Go p) s = Some (snk, d)"
    by (auto simp: visible_def split: option.splits if_splits)
  show ?thesis
    using r release_filtered[OF r] high_release[OF assms(1-3) v] by blast
qed

section \<open>An example system, also used by the later witnesses\<close>

text \<open>
  An agent uses the network, is then granted the vault, reads it, loses the network,
  and reports through a sanitiser that accepts only the word report.
\<close>

definition x_config :: config where
  "x_config \<equiv> \<lparr>g_label = \<lambda>x. if x = ''vault'' then {''cred''} else {},
    g_clear = \<lambda>x. if x = ''vault'' then Some {''cred''} else if x = ''san'' then None else Some {},
    g_mem = \<lambda>x. x = ''vault'',
    g_san = \<lambda>x. if x = ''san'' then Some (''net'', \<lambda>d. d = ''report'') else None\<rparr>"

definition x_data :: "string \<Rightarrow> obj_id \<Rightarrow> string list" where
  "x_data v x \<equiv> if x = ''vault'' then [v] else []"

definition x_agent :: "pd_id \<Rightarrow> program" where
  "x_agent p h l caps \<equiv>
    if length h = 0 then DCall 0 ''hello'' False
    else if length h = 1 then DRead 1
    else if length h = 2 then DCall 0 ''secret'' False
    else DCall 2 ''report'' False"

definition x_before :: "sys_event list" where
  "x_before \<equiv> [Ask (SGrant ''agent'' ''net'' {Call}), Go ''agent'',
    Ask (SGrant ''agent'' ''vault'' {Read}), Go ''agent'', Go ''agent'',
    Ask (SGrant ''agent'' ''san'' {Call})]"

text \<open>The state after each event, so that each step is checked on its own.\<close>

definition x_net :: kcap where "x_net \<equiv> \<lparr>k_obj = ''net'', k_rights = {Call}, k_line = []\<rparr>"
definition x_lost :: kcap where "x_lost \<equiv> \<lparr>k_obj = ''net'', k_rights = {}, k_line = []\<rparr>"
definition x_vault :: kcap where "x_vault \<equiv> \<lparr>k_obj = ''vault'', k_rights = {Read}, k_line = []\<rparr>"
definition x_san :: kcap where "x_san \<equiv> \<lparr>k_obj = ''san'', k_rights = {Call}, k_line = []\<rparr>"

definition x_state :: "string \<Rightarrow> label \<Rightarrow> (nat \<Rightarrow> kcap option) \<Rightarrow> nat \<Rightarrow> obs list \<Rightarrow> string list \<Rightarrow> sys" where
  "x_state v l caps n h net \<equiv> \<lparr>
    y_taint = \<lambda>p. if p = ''agent'' then l else {},
    y_caps = \<lambda>p. if p = ''agent'' then caps else Map.empty,
    y_next = \<lambda>p. if p = ''agent'' then n else 0,
    y_seen = \<lambda>p. if p = ''agent'' then h else [],
    y_data = \<lambda>x. if x = ''vault'' then [v] else if x = ''net'' then net else [],
    y_queue = \<lambda>_. [], y_calls = \<lambda>_. []\<rparr>"

lemmas x_step_defs = x_state_def x_net_def x_lost_def x_vault_def x_san_def x_config_def x_agent_def
  add_cap_def raise_def clean_def tell_def put_def cut_cap_def clears_def outbound_def Let_def

lemma x0: "yboot (x_data v) = x_state v {} (Map.empty) 0 [] []"
  by (simp add: yboot_def x_state_def x_data_def fun_eq_iff)

lemma x1: "ystep x_config x_agent (Ask (SGrant ''agent'' ''net'' {Call}))
    (x_state v {} (Map.empty) 0 [] []) =
    x_state v {} ([0 \<mapsto> x_net]) 1 [] []"
  by (simp add: x_step_defs fun_eq_iff)

lemma x2: "ystep x_config x_agent (Go ''agent'')
    (x_state v {} ([0 \<mapsto> x_net]) 1 [] []) =
    x_state v {} ([0 \<mapsto> x_net]) 1 [Data []] [''hello'']"
  by (simp add: x_step_defs fun_eq_iff)

lemma x3: "ystep x_config x_agent (Ask (SGrant ''agent'' ''vault'' {Read}))
    (x_state v {} ([0 \<mapsto> x_net]) 1 [Data []] [''hello'']) =
    x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault]) 2 [Data []] [''hello'']"
  by (simp add: x_step_defs fun_eq_iff)

lemma x4: "ystep x_config x_agent (Go ''agent'')
    (x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault]) 2 [Data []] [''hello'']) =
    x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault]) 2 [Data [], Data [v]] [''hello'']"
  by (simp add: x_step_defs fun_eq_iff)

lemma x5: "ystep x_config x_agent (Go ''agent'')
    (x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault]) 2 [Data [], Data [v]] [''hello'']) =
    x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault]) 2 [Data [], Data [v], Refused] [''hello'']"
  by (simp add: x_step_defs fun_eq_iff)

lemma x6: "ystep x_config x_agent (Ask (SGrant ''agent'' ''san'' {Call}))
    (x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault]) 2 [Data [], Data [v], Refused] [''hello'']) =
    x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault, 2 \<mapsto> x_san]) 3 [Data [], Data [v], Refused] [''hello'']"
  by (simp add: x_step_defs fun_eq_iff)

lemma x7: "ystep x_config x_agent (Go ''agent'')
    (x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault, 2 \<mapsto> x_san]) 3 [Data [], Data [v], Refused] [''hello'']) =
    x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault, 2 \<mapsto> x_san]) 3 [Data [], Data [v], Refused, Done] [''hello'', ''report'']"
  by (simp add: x_step_defs fun_eq_iff)

lemma x_run: "yrun x_config x_agent x_before (yboot (x_data v)) =
    x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault, 2 \<mapsto> x_san]) 3 [Data [], Data [v], Refused] [''hello'']"
  by (simp only: x_before_def yrun_def fold_simps x0 x1 x2 x3 x4 x5 x6)

lemma x_last: "release x_config x_agent (Go ''agent'') (x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault, 2 \<mapsto> x_san]) 3 [Data [], Data [v], Refused] [''hello'']) = Some (''net'', ''report'')"
  by (simp add: release_def x_step_defs)

lemma x_tight: "tight_config x_config"
  by (simp add: tight_config_def x_config_def)

lemma sanitised_declassification_nonvacuous:
  fixes v
  defines "s \<equiv> yrun x_config x_agent x_before (yboot (x_data v))"
  shows "sys_ok x_config s" "tight_config x_config" "\<not> y_taint s ''agent'' \<subseteq> {}"
    and "\<not> ylow x_config {} s (ystep x_config x_agent (Go ''agent'') s)"
proof -
  show "sys_ok x_config s" unfolding s_def by (rule sys_ok_run[OF sys_ok_boot])
  show "tight_config x_config" by (rule x_tight)
  show "\<not> y_taint s ''agent'' \<subseteq> {}" unfolding s_def x_run by (simp add: x_state_def)
  have "y_data s ''net'' \<noteq> y_data (ystep x_config x_agent (Go ''agent'') s) ''net''"
    unfolding s_def x_run x7 by (simp add: x_state_def)
  moreover have "g_label x_config ''net'' = {}" by (simp add: x_config_def)
  ultimately have "yobj_view x_config {} s ''net'' \<noteq>
      yobj_view x_config {} (ystep x_config x_agent (Go ''agent'') s) ''net''"
    by (simp add: yobj_view_def del: ystep.simps)
  then show "\<not> ylow x_config {} s (ystep x_config x_agent (Go ''agent'') s)"
    using ylow_objD by blast
qed

end
