(*
 * SKELETON. THM-11: what an implementation has to show, and what it gets in return.
 *
 * There is no C monitor yet, so its behaviour is a locale parameter and its
 * refinement proofs are locale assumptions. They are not sorries: they become
 * proof obligations when the locale is interpreted for the C monitor, using l4v
 * and AutoCorres. THM-11 is not stated until that interpretation exists.
 *)

theory Agentic_Refinement
  imports Agentic_Preservation Agentic_Confidentiality
begin

locale monitor_implementation =
  fixes g :: config
    and init :: "(obj_id \<Rightarrow> string list) \<Rightarrow> 'c"
    and cstep :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> 'c \<Rightarrow> 'c"
    and good :: "'c \<Rightarrow> bool"                    \<comment> \<open>invariant of the implementation\<close>
    and to_sys :: "'c \<Rightarrow> sys"                   \<comment> \<open>abstraction for confidentiality\<close>
    and to_mon :: "'c \<Rightarrow> monitor_state"         \<comment> \<open>abstraction for capability invariants\<close>
  assumes tight: "tight_config g"
    and init_good: "good (init d)"
    and init_sys: "to_sys (init d) = yboot d"
    and init_mon: "reachable (to_mon (init d))"
    and step_good: "good c \<Longrightarrow> good (cstep prog e c)"
    and step_sys: "good c \<Longrightarrow> to_sys (cstep prog e c) = ystep g prog e (to_sys c)"
    and step_mon: "good c \<Longrightarrow> steps (to_mon c) (to_mon (cstep prog e c))"
begin

definition crun :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> 'c \<Rightarrow> 'c" where
  "crun prog es c \<equiv> fold (cstep prog) es c"

lemma crun_simulates:
  "good c \<Longrightarrow> good (crun prog es c) \<and>
     to_sys (crun prog es c) = yrun g prog es (to_sys c) \<and>
     steps (to_mon c) (to_mon (crun prog es c))"
  unfolding crun_def yrun_def
proof (induction es arbitrary: c)
  case (Cons e es)
  have "steps (to_mon c) (to_mon (fold (cstep prog) es (cstep prog e c)))"
    using step_mon[OF Cons.prems] Cons.IH[OF step_good[OF Cons.prems]]
    by (blast intro: rtranclp_trans)
  then show ?case
    using Cons.IH[OF step_good[OF Cons.prems]] step_sys[OF Cons.prems] by simp
qed simp

text \<open>
  THM-11, and the top of the skeleton. In every run of the implementation from boot,
  the capability invariants I2 to I6 hold, and an external service learns no more
  about the secrets than the sanitisers released.
\<close>

theorem monitor_refinement:
  shows "inv_cdt_revocable (to_mon (crun prog es (init d)))"
    and "inv_badge_unique (to_mon (crun prog es (init d)))"
    and "inv_rights_monotonic (to_mon (crun prog es (init d)))"
    and "inv_outbound_admissible (to_mon (crun prog es (init d)))"
    and "inv_taint_monotonic (to_mon (init d)) (to_mon (crun prog es (init d)))"
    and "\<lbrakk> \<And>x. g_label g x \<subseteq> L \<Longrightarrow> d x = d' x; g_label g snk \<subseteq> L;
          releases g L prog es (yboot d) = releases g L prog es (yboot d') \<rbrakk>
      \<Longrightarrow> y_data (to_sys (crun prog es (init d))) snk = y_data (to_sys (crun prog es (init d'))) snk"
proof -
  note sim = crun_simulates[OF init_good, of prog es]
  have r: "reachable (to_mon (crun prog es (init d)))"
    using reachable_steps[OF init_mon] sim by blast
  show "inv_cdt_revocable (to_mon (crun prog es (init d)))" using r cdt_revocability by blast
  show "inv_badge_unique (to_mon (crun prog es (init d)))" using r badge_uniqueness by blast
  show "inv_rights_monotonic (to_mon (crun prog es (init d)))" using r rights_monotonic by blast
  show "inv_outbound_admissible (to_mon (crun prog es (init d)))"
    using r outbound_admissibility by blast
  show "inv_taint_monotonic (to_mon (init d)) (to_mon (crun prog es (init d)))"
    using sim taint_monotonic by blast
  show "y_data (to_sys (crun prog es (init d))) snk = y_data (to_sys (crun prog es (init d'))) snk"
    if "\<And>x. g_label g x \<subseteq> L \<Longrightarrow> d x = d' x" "g_label g snk \<subseteq> L"
      "releases g L prog es (yboot d) = releases g L prog es (yboot d')"
    using external_service_learns_only_releases[OF tight that] sim by (simp add: init_sys)
qed

end

text \<open>
  The locale can be satisfied: the abstract system implements itself. The second
  abstraction is trivial here, so this does not show that the two models agree.
\<close>

lemma monitor_refinement_nonvacuous:
  "monitor_implementation x_config yboot (ystep x_config) (\<lambda>_. True) (\<lambda>c. c) (\<lambda>_. init_state)"
  by unfold_locales (use x_tight booted_init in \<open>auto simp: reachable_def\<close>)

end
