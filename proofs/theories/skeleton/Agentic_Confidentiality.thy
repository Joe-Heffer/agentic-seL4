(*
 * SKELETON. THM-10: revocation is not a covert channel.
 * THM-09: end-to-end confidentiality while permissions change, up to what the
 * sanitisers release.
 *)

theory Agentic_Confidentiality
  imports Agentic_seL4.Agentic_Declassification Agentic_seL4.Agentic_Flow_Bridge
begin

section \<open>Leaves: the same request has the same visible effect\<close>

lemma grant_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SGrant p x R) s) (sup_step g (SGrant p x R) t)"
  sorry

lemma narrow_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)"
  sorry

lemma revoke_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t)"
  sorry

lemma taint_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (STaint p l) s) (sup_step g (STaint p l) t)"
  sorry

lemma mint_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SMint p x R b) s) (sup_step g (SMint p x R b) t)"
  sorry

lemma declassify_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SDeclassify p x b) s) (sup_step g (SDeclassify p x b) t)"
  sorry

lemma serve_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SServe x) s) (sup_step g (SServe x) t)"
  sorry

lemma reply_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SReply x) s) (sup_step g (SReply x) t)"
  sorry

section \<open>Leaves: losing access above L is invisible\<close>

lemma high_revoke_invisible:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s (fst k) \<subseteq> L"
    and "\<And>p i c. \<lbrakk> y_taint s p \<subseteq> L; y_caps s p i = Some c \<rbrakk> \<Longrightarrow> k \<notin> fst ` set (k_line c)"
  shows "ylow g L s (sup_step g (SRevoke k) s)" "ylow g L s (sup_step g (SNarrow k R) s)"
  sorry

lemma high_taint_invisible:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (sup_step g (STaint p l) s)"
  sorry

section \<open>Leaf: a domain within L acts the same way in both runs\<close>

lemma low_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g" "y_taint s p \<subseteq> L"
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

  Clean-up goes by badge, so both parts need each call in flight to be backed by its
  caller alone (sole_caller). If another domain holds a copy of the capability, that
  domain decides whether the call outlives the caller's own, and the caller then
  learns, by being tainted or not, something that the other domain knew.
\<close>

theorem revocation_no_covert_channel:
  assumes "tight_config g" "sys_ok g s" "sole_caller s"
  shows "\<lbrakk> sys_ok g t; sole_caller t; ylow g L s t; r = SRevoke k \<or> r = SNarrow k R \<rbrakk>
      \<Longrightarrow> ylow g L (sup_step g r s) (sup_step g r t)"
    and "\<lbrakk> \<not> y_taint s (fst k) \<subseteq> L; r = SRevoke k \<or> r = SNarrow k R;
        \<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> fst ` set (k_line c) \<rbrakk>
      \<Longrightarrow> ylow g L s (sup_step g r s)"
    and "\<not> y_taint s p \<subseteq> L \<Longrightarrow> ylow g L s (sup_step g (STaint p l) s)"
proof -
  show "ylow g L (sup_step g r s) (sup_step g r t)"
    if "sys_ok g t" "sole_caller t" "ylow g L s t" "r = SRevoke k \<or> r = SNarrow k R"
    using that(4) by (elim disjE)
      (simp_all only: revoke_consistent[OF that(3) assms(2) that(1) assms(3) that(2) assms(1)]
        narrow_consistent[OF that(3) assms(2) that(1) assms(3) that(2) assms(1)])
  show "ylow g L s (sup_step g r s)"
    if "\<not> y_taint s (fst k) \<subseteq> L" "r = SRevoke k \<or> r = SNarrow k R"
      "\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> fst ` set (k_line c)"
  proof -
    have k: "k \<notin> fst ` set (k_line c)" if "y_taint s p \<subseteq> L" "y_caps s p i = Some c" for p i c
      using that \<open>\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> fst ` set (k_line c)\<close> by simp
    show ?thesis
      using that(2) by (elim disjE)
        (simp_all only: high_revoke_invisible[OF assms(2,3,1) that(1) k])
  qed
  show "ylow g L s (sup_step g (STaint p l) s)" if "\<not> y_taint s p \<subseteq> L"
    by (rule high_taint_invisible[OF assms(2,3,1) that])
qed

section \<open>One step\<close>

lemma sup_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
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
  case (SMint p x R b)
  show ?thesis unfolding SMint by (rule mint_consistent[OF assms])
next
  case (SDeclassify p x b)
  show ?thesis unfolding SDeclassify by (rule declassify_consistent[OF assms])
next
  case (SServe x)
  show ?thesis unfolding SServe by (rule serve_consistent[OF assms])
next
  case (SReply x)
  show ?thesis unfolding SReply by (rule reply_consistent[OF assms])
qed

lemma ystep_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and sole: "sole_caller s" "sole_caller t" and tight: "tight_config g"
    and same: "visible g L (release g prog e s) = visible g L (release g prog e t)"
  shows "ylow g L (ystep g prog e s) (ystep g prog e t)"
proof (cases e)
  case (Ask r)
  then show ?thesis using sup_consistent[OF low ok sole tight] by simp
next
  case (Go p)
  show ?thesis
  proof (cases "y_taint s p \<subseteq> L")
    case True
    then show ?thesis
      using Go low_consistent[OF low ok sole tight True] ylow_dom[OF low True] by simp
  next
    case s_high: False
    then have t_high: "\<not> y_taint t p \<subseteq> L" using ylow_high[OF low] by blast
    show ?thesis
    proof (cases "visible g L (release g prog e s)")
      case None
      then have "ylow g L s (ystep g prog e s)" "ylow g L t (ystep g prog e t)"
        using Go same high_silent[OF ok(1) sole(1) tight s_high] high_silent[OF ok(2) sole(2) tight t_high]
        by auto
      then show ?thesis using low by (blast intro: ylow_sym ylow_trans)
    next
      case (Some r)
      obtain snk d where r: "r = (snk, d)" by (cases r)
      have "ylow g L (put snk d s) (ystep g prog e s)" "ylow g L (put snk d t) (ystep g prog e t)"
        using Go Some r same high_release[OF s_high] high_release[OF t_high]
        by auto
      then show ?thesis using ylow_put[OF low, of snk d] by (blast intro: ylow_sym ylow_trans)
    qed
  qed
qed

section \<open>THM-09\<close>

text \<open>
  Two systems that look the same to an observer at L still look the same after any
  sequence of grants, narrowings, revocations, taints and arbitrary agent behaviour,
  provided the sanitisers released the same visible messages, and provided no call in
  flight was ever backed by a capability that another domain held as well.
\<close>

definition calls_unshared :: "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> sys \<Rightarrow> bool" where
  "calls_unshared g prog es s \<equiv> \<forall>n. sole_caller (yrun g prog (take n es) s)"

lemma calls_unshared_Cons:
  assumes "calls_unshared g prog (e # es) s"
  shows "sole_caller s" "calls_unshared g prog es (ystep g prog e s)"
proof -
  show "sole_caller s" using assms[unfolded calls_unshared_def, THEN spec[of _ 0]] by (simp add: yrun_def)
  have "sole_caller (yrun g prog (take n es) (ystep g prog e s))" for n
    using assms[unfolded calls_unshared_def, THEN spec[of _ "Suc n"]] by (simp add: yrun_def)
  then show "calls_unshared g prog es (ystep g prog e s)" by (simp add: calls_unshared_def)
qed

theorem dynamic_confidentiality:
  assumes "tight_config g" "sys_ok g s" "sys_ok g t" "ylow g L s t"
    and "calls_unshared g prog es s" "calls_unshared g prog es t"
    and "releases g L prog es s = releases g L prog es t"
  shows "ylow g L (yrun g prog es s) (yrun g prog es t)"
  using assms(2-)
proof (induction es arbitrary: s t)
  case Nil
  then show ?case by (simp add: yrun_def)
next
  case (Cons e es)
  note s = calls_unshared_Cons[OF Cons.prems(4)] and t = calls_unshared_Cons[OF Cons.prems(5)]
  have san: "open_sanitisers g" using assms(1) by (simp add: tight_config_def)
  have rel: "visible g L (release g prog e s) = visible g L (release g prog e t)"
    "releases g L prog es (ystep g prog e s) = releases g L prog es (ystep g prog e t)"
    using Cons.prems(6) by simp_all
  have "ylow g L (ystep g prog e s) (ystep g prog e t)"
    by (rule ystep_consistent[OF Cons.prems(3,1,2) s(1) t(1) assms(1) rel(1)])
  from Cons.IH[OF sys_ok_step[OF san Cons.prems(1)] sys_ok_step[OF san Cons.prems(2)] this s(2) t(2) rel(2)]
  show ?case by (simp add: yrun_def)
qed

text \<open>The condition holds by itself if capabilities to tools are never passed on.\<close>

lemma no_passing_unshared: "no_passing es \<Longrightarrow> calls_unshared g prog es (yboot d r)"
  unfolding calls_unshared_def using no_passing_sole private_boot by blast

text \<open>From boot: an external service learns no more about the secrets than was released.\<close>

corollary external_service_learns_only_releases:
  assumes "tight_config g" "\<And>x. g_label g x \<subseteq> L \<Longrightarrow> d x = d' x \<and> r x = r' x" "g_label g snk \<subseteq> L"
    and "calls_unshared g prog es (yboot d r)" "calls_unshared g prog es (yboot d' r')"
    and "releases g L prog es (yboot d r) = releases g L prog es (yboot d' r')"
  shows "y_recv (yrun g prog es (yboot d r)) snk = y_recv (yrun g prog es (yboot d' r')) snk"
proof -
  have "ylow g L (yrun g prog es (yboot d r)) (yrun g prog es (yboot d' r'))"
    by (rule dynamic_confidentiality[OF assms(1) sys_ok_boot sys_ok_boot ylow_boot assms(4-6)])
      (rule assms(2))
  from ylow_objD[OF this, of snk] assms(3) show ?thesis by (simp add: yobj_view_def)
qed

section \<open>Non-vacuity witnesses\<close>

text \<open>
  The hypotheses hold for two different secrets, the agent is tainted, loses the network,
  and something is released.
\<close>

lemma dynamic_confidentiality_nonvacuous:
  fixes s t
  defines "s \<equiv> yboot (x_data ''0'') (\<lambda>_. '''')" and "t \<equiv> yboot (x_data ''1'') (\<lambda>_. '''')"
    and "es \<equiv> x_before @ [Go ''agent'']"
  shows "tight_config x_config \<and> sys_ok x_config s \<and> sys_ok x_config t \<and> ylow x_config {} s t \<and> s \<noteq> t"
    and "calls_unshared x_config x_agent es s \<and> calls_unshared x_config x_agent es t"
    and "releases x_config {} x_agent es s = releases x_config {} x_agent es t"
    and "y_recv (yrun x_config x_agent es s) ''net'' = [''hello'', ''report'']"
    and "\<not> holds (yrun x_config x_agent es s) ''agent'' ''net'' 7 Call"
proof -
  have "ylow x_config {} s t"
    unfolding s_def t_def by (rule ylow_boot) (simp add: x_config_def x_data_def split: if_splits)
  moreover have "y_mem s ''vault'' \<noteq> y_mem t ''vault''"
    by (simp add: s_def t_def yboot_def x_data_def)
  ultimately show "tight_config x_config \<and> sys_ok x_config s \<and> sys_ok x_config t \<and>
      ylow x_config {} s t \<and> s \<noteq> t"
    using x_tight sys_ok_boot by (auto simp: s_def t_def)
  have "no_passing es" by (simp add: es_def no_passing_def x_before_def)
  then show "calls_unshared x_config x_agent es s \<and> calls_unshared x_config x_agent es t"
    unfolding s_def t_def using no_passing_unshared by blast
  have final: "yrun x_config x_agent es (yboot (x_data v) (\<lambda>_. '''')) =
      x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered'']]
        [''hello'', ''report''] {7} {9}" for v
    using x_run[of v] by (simp only: es_def yrun_def fold_append fold_simps o_apply x7)
  have "releases x_config {} x_agent es (yboot (x_data v) (\<lambda>_. '''')) =
      [None, None, None, None, None, None, Some (''net'', ''report'')]" for v
    unfolding es_def x_before_def append.simps releases.simps x0 x1 x2 x3 x4 x5 x6 x_last
    by (simp add: release_def visible_def x_step_defs)
  then show "releases x_config {} x_agent es s = releases x_config {} x_agent es t"
    unfolding s_def t_def by simp
  show "y_recv (yrun x_config x_agent es s) ''net'' = [''hello'', ''report'']"
    unfolding s_def final by (simp add: x_state_def)
  show "\<not> holds (yrun x_config x_agent es s) ''agent'' ''net'' 7 Call"
    unfolding s_def final by (simp add: holds_def x_state_def x_lost_def x_vault_def x_san_def)
qed

text \<open>A victim above L that does hold a capability, next to one that does not.\<close>

lemma revocation_no_covert_channel_nonvacuous:
  "\<exists>s t. sys_ok x_config s \<and> sys_ok x_config t \<and> sole_caller s \<and> sole_caller t \<and>
     tight_config x_config \<and> ylow x_config {} s t \<and> \<not> y_taint s ''agent'' \<subseteq> {} \<and>
     kcap_at s (''agent'', 1) \<noteq> None \<and> kcap_at t (''agent'', 1) = None \<and>
     (\<forall>p i c. y_taint s p \<subseteq> {} \<and> y_caps s p i = Some c \<longrightarrow> (''agent'', 1) \<notin> fst ` set (k_line c))"
proof -
  let ?with = "\<lambda>caps. (yboot (\<lambda>_. '''') (\<lambda>_. ''''))\<lparr>y_taint := (\<lambda>_. {})(''agent'' := {''cred''}),
    y_caps := (\<lambda>_ _. None)(''agent'' := caps), y_next := \<lambda>_. 2\<rparr>"
  let ?s = "?with [1 \<mapsto> x_vault]" and ?t = "?with (\<lambda>_. None)"
  have "sys_ok x_config ?s" "sys_ok x_config ?t"
    by (auto simp: sys_ok_def caps_ok_def messages_ok_def lines_ok_def one_client_def client_def
        yboot_def outbound_def x_vault_def x_config_def monitor_pd_def)
  moreover have "ylow x_config {} ?s ?t"
    by (auto simp: ylow_def ydom_view_def yobj_view_def yboot_def fun_eq_iff)
  moreover have "sole_caller ?s" "sole_caller ?t" by (simp_all add: sole_caller_def yboot_def)
  ultimately show ?thesis
    using x_tight by (intro exI[of _ ?s] exI[of _ ?t]) (auto simp: kcap_at_def yboot_def split: if_split_asm)
qed

end
