(*
 * SKELETON. THM-10: revocation is not a covert channel.
 * THM-09: end-to-end confidentiality while permissions change, up to what the
 * sanitisers release.
 *)

theory Agentic_Confidentiality
  imports Agentic_Declassification
begin

section \<open>Leaves: the same request has the same visible effect\<close>

lemma grant_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "tight_config g"
  shows "ylow g L (sup_step g (SGrant p x R) s) (sup_step g (SGrant p x R) t)"
  sorry

lemma narrow_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "tight_config g"
  shows "ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)"
  sorry

lemma revoke_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "tight_config g"
  shows "ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t)"
  sorry

lemma taint_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "tight_config g"
  shows "ylow g L (sup_step g (STaint p l) s) (sup_step g (STaint p l) t)"
  sorry

lemma wipe_consistent:
  "ylow g L s t \<Longrightarrow> ylow g L (sup_step g (SWipe x) s) (sup_step g (SWipe x) t)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def fun_eq_iff split: if_splits)

lemma serve_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "tight_config g"
  shows "ylow g L (sup_step g (SServe x) s) (sup_step g (SServe x) t)"
  sorry

lemma reply_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "tight_config g"
  shows "ylow g L (sup_step g (SReply x) s) (sup_step g (SReply x) t)"
  sorry

section \<open>Leaves: losing access above L is invisible\<close>

lemma high_revoke_invisible:
  assumes "sys_ok g s" "tight_config g" "\<not> y_taint s (fst k) \<subseteq> L"
    and "\<And>p i c. \<lbrakk> y_taint s p \<subseteq> L; y_caps s p i = Some c \<rbrakk> \<Longrightarrow> k \<notin> set (k_line c)"
  shows "ylow g L s (sup_step g (SRevoke k) s)" "ylow g L s (sup_step g (SNarrow k R) s)"
  sorry

lemma high_taint_invisible:
  assumes "sys_ok g s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (sup_step g (STaint p l) s)"
  sorry

section \<open>Leaf: a domain within L acts the same way in both runs\<close>

lemma low_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "tight_config g" "y_taint s p \<subseteq> L"
  shows "ylow g L (dom_step g p a s) (dom_step g p a t)"
  sorry

section \<open>THM-10\<close>

text \<open>
  Two parts. A revocation or narrowing shows an observer nothing about how two systems
  differ. When a domain above L loses access, whether by request or because its taint
  rose, the observer cannot tell that anything happened, so cannot tell whether the
  victim held a capability or had a message queued. The exception is a capability that
  an observable domain holds and that was derived from the revoked one: its holder does
  see it go.
\<close>

theorem revocation_no_covert_channel:
  assumes "tight_config g" "sys_ok g s"
  shows "\<lbrakk> sys_ok g t; ylow g L s t; r = SRevoke k \<or> r = SNarrow k R \<rbrakk>
      \<Longrightarrow> ylow g L (sup_step g r s) (sup_step g r t)"
    and "\<lbrakk> \<not> y_taint s (fst k) \<subseteq> L; r = SRevoke k \<or> r = SNarrow k R;
        \<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> set (k_line c) \<rbrakk>
      \<Longrightarrow> ylow g L s (sup_step g r s)"
    and "\<not> y_taint s p \<subseteq> L \<Longrightarrow> ylow g L s (sup_step g (STaint p l) s)"
proof -
  show "ylow g L (sup_step g r s) (sup_step g r t)"
    if "sys_ok g t" "ylow g L s t" "r = SRevoke k \<or> r = SNarrow k R"
    using that(3) by (elim disjE)
      (simp_all only: revoke_consistent[OF that(2) assms(2) that(1) assms(1)]
        narrow_consistent[OF that(2) assms(2) that(1) assms(1)])
  show "ylow g L s (sup_step g r s)"
    if "\<not> y_taint s (fst k) \<subseteq> L" "r = SRevoke k \<or> r = SNarrow k R"
      "\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> set (k_line c)"
  proof -
    have k: "k \<notin> set (k_line c)" if "y_taint s p \<subseteq> L" "y_caps s p i = Some c" for p i c
      using that \<open>\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> set (k_line c)\<close> by simp
    show ?thesis
      using that(2) by (elim disjE)
        (simp_all only: high_revoke_invisible[OF assms(2,1) that(1) k])
  qed
  show "ylow g L s (sup_step g (STaint p l) s)" if "\<not> y_taint s p \<subseteq> L"
    by (rule high_taint_invisible[OF assms(2,1) that])
qed

section \<open>One step\<close>

lemma sup_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "tight_config g"
  shows "ylow g L (sup_step g r s) (sup_step g r t)"
proof (cases r)
  case (SGrant p x R)
  show ?thesis unfolding SGrant by (rule grant_consistent[OF assms])
next
  case (SNarrow k R)
  show ?thesis unfolding SNarrow by (rule narrow_consistent[OF assms])
next
  case (SRevoke k)
  show ?thesis unfolding SRevoke by (rule revoke_consistent[OF assms])
next
  case (STaint p l)
  show ?thesis unfolding STaint by (rule taint_consistent[OF assms])
next
  case (SWipe x)
  show ?thesis unfolding SWipe by (rule wipe_consistent[OF assms(1)])
next
  case (SServe x)
  show ?thesis unfolding SServe by (rule serve_consistent[OF assms])
next
  case (SReply x)
  show ?thesis unfolding SReply by (rule reply_consistent[OF assms])
qed

lemma ystep_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and tight: "tight_config g"
    and same: "visible g L (release g prog e s) = visible g L (release g prog e t)"
  shows "ylow g L (ystep g prog e s) (ystep g prog e t)"
proof (cases e)
  case (Ask r)
  then show ?thesis using sup_consistent[OF low ok tight] by simp
next
  case (Go p)
  show ?thesis
  proof (cases "y_taint s p \<subseteq> L")
    case True
    then show ?thesis
      using Go low_consistent[OF low ok tight True] ylow_dom[OF low True] by simp
  next
    case s_high: False
    then have t_high: "\<not> y_taint t p \<subseteq> L" using ylow_high[OF low] by blast
    show ?thesis
    proof (cases "visible g L (release g prog e s)")
      case None
      then have "ylow g L s (ystep g prog e s)" "ylow g L t (ystep g prog e t)"
        using Go same high_silent[OF ok(1) tight s_high] high_silent[OF ok(2) tight t_high]
        by auto
      then show ?thesis using low by (simp add: ylow_def)
    next
      case (Some r)
      obtain snk d where r: "r = (snk, d)" by (cases r)
      have "ylow g L (put snk d s) (ystep g prog e s)" "ylow g L (put snk d t) (ystep g prog e t)"
        using Go Some r same high_release[OF ok(1) tight s_high] high_release[OF ok(2) tight t_high]
        by auto
      then show ?thesis using ylow_put[OF low, of snk d] by (simp add: ylow_def)
    qed
  qed
qed

section \<open>THM-09\<close>

text \<open>
  Two systems that look the same to an observer at L still look the same after any
  sequence of grants, narrowings, revocations, taints, wipes and arbitrary agent
  behaviour, provided the sanitisers released the same visible messages.
\<close>

lemma releases_outputs:
  "releases g L prog es s = outputs (ystep g prog) (\<lambda>e s. visible g L (release g prog e s)) es s"
  by (induction es arbitrary: s) simp_all

theorem dynamic_confidentiality:
  assumes "tight_config g" "sys_ok g s" "sys_ok g t" "ylow g L s t"
    and "releases g L prog es s = releases g L prog es t"
  shows "ylow g L (yrun g prog es s) (yrun g prog es t)"
proof -
  interpret unwinding "ystep g prog" "sys_ok g" "ylow g L" "\<lambda>e s. visible g L (release g prog e s)"
    by unfold_locales (auto simp: sys_ok_step intro: ystep_consistent assms(1))
  show ?thesis
    unfolding yrun_def using assms by (intro related_run) (simp_all add: releases_outputs)
qed

text \<open>From boot: an external service learns no more about the secrets than was released.\<close>

corollary external_service_learns_only_releases:
  assumes "tight_config g" "\<And>x. g_label g x \<subseteq> L \<Longrightarrow> d x = d' x" "g_label g snk \<subseteq> L"
    and "releases g L prog es (yboot d) = releases g L prog es (yboot d')"
  shows "y_data (yrun g prog es (yboot d)) snk = y_data (yrun g prog es (yboot d')) snk"
proof -
  have "ylow g L (yrun g prog es (yboot d)) (yrun g prog es (yboot d'))"
    by (rule dynamic_confidentiality[OF assms(1) sys_ok_boot sys_ok_boot ylow_boot assms(4)])
      (rule assms(2))
  from fun_cong[OF this[unfolded ylow_def, THEN conjunct2], of snk] assms(3)
  show ?thesis by (simp add: yobj_view_def)
qed

section \<open>Non-vacuity witnesses\<close>

text \<open>
  The hypotheses hold for two different secrets, the agent is tainted, loses the network,
  and something is released.
\<close>

lemma dynamic_confidentiality_nonvacuous:
  fixes s t
  defines "s \<equiv> yboot (x_data ''0'')" and "t \<equiv> yboot (x_data ''1'')"
    and "es \<equiv> x_before @ [Go ''agent'']"
  shows "tight_config x_config \<and> sys_ok x_config s \<and> sys_ok x_config t \<and> ylow x_config {} s t \<and> s \<noteq> t"
    and "releases x_config {} x_agent es s = releases x_config {} x_agent es t"
    and "y_data (yrun x_config x_agent es s) ''net'' = [''hello'', ''report'']"
    and "\<not> holds (yrun x_config x_agent es s) (''agent'', 0) ''net'' Call"
proof -
  have "ylow x_config {} s t"
    unfolding s_def t_def by (rule ylow_boot) (simp add: x_config_def x_data_def split: if_splits)
  moreover have "y_data s ''vault'' \<noteq> y_data t ''vault''"
    by (simp add: s_def t_def yboot_def x_data_def)
  ultimately show "tight_config x_config \<and> sys_ok x_config s \<and> sys_ok x_config t \<and>
      ylow x_config {} s t \<and> s \<noteq> t"
    using x_tight sys_ok_boot by (auto simp: s_def t_def)
  have final: "yrun x_config x_agent es (yboot (x_data v)) =
      x_state v {''cred''} ([0 \<mapsto> x_lost, 1 \<mapsto> x_vault, 2 \<mapsto> x_san]) 3 [Data [], Data [v], Refused, Done] [''hello'', ''report'']" for v
    using x_run[of v] by (simp only: es_def yrun_def fold_append fold_simps o_apply x7)
  have "releases x_config {} x_agent es (yboot (x_data v)) =
      [None, None, None, None, None, None, Some (''net'', ''report'')]" for v
    unfolding es_def x_before_def append.simps releases.simps x0 x1 x2 x3 x4 x5 x6 x_last
    by (simp add: release_def visible_def x_step_defs)
  then show "releases x_config {} x_agent es s = releases x_config {} x_agent es t"
    unfolding s_def t_def by simp
  show "y_data (yrun x_config x_agent es s) ''net'' = [''hello'', ''report'']"
    unfolding s_def final by (simp add: x_state_def)
  show "\<not> holds (yrun x_config x_agent es s) (''agent'', 0) ''net'' Call"
    unfolding s_def final by (simp add: holds_def x_state_def x_lost_def)
qed

text \<open>A victim above L that does hold a capability, next to one that does not.\<close>

lemma revocation_no_covert_channel_nonvacuous:
  "\<exists>s t. sys_ok x_config s \<and> sys_ok x_config t \<and> tight_config x_config \<and> ylow x_config {} s t \<and>
     \<not> y_taint s ''agent'' \<subseteq> {} \<and>
     holds s (''agent'', 0) ''vault'' Read \<and> \<not> holds t (''agent'', 0) ''vault'' Read \<and>
     (\<forall>p i c. y_taint s p \<subseteq> {} \<and> y_caps s p i = Some c \<longrightarrow> (''agent'', 0) \<notin> set (k_line c))"
proof -
  let ?with = "\<lambda>caps. (yboot (\<lambda>_. []))\<lparr>y_taint := (\<lambda>_. {})(''agent'' := {''cred''}),
    y_caps := (\<lambda>_ _. None)(''agent'' := caps), y_next := \<lambda>_. 1\<rparr>"
  let ?s = "?with [0 \<mapsto> \<lparr>k_obj = ''vault'', k_rights = {Read}, k_line = []\<rparr>]"
  show ?thesis
    by (rule exI[of _ ?s], rule exI[of _ "?with (\<lambda>_. None)"])
      (auto simp: sys_ok_def yboot_def outbound_def holds_def x_tight ylow_def ydom_view_def
        yobj_view_def fun_eq_iff split: if_splits)
qed

end
