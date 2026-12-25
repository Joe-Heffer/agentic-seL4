(*
 * SKELETON. THM-11: what an implementation has to show, and what it gets in return.
 *
 * An implementation is compared with the reference semantics only. Agentic_Flow_Bridge.thy
 * proves that the reference semantics follow the flow system, so the confidentiality
 * theorems reach the implementation with no second comparison.
 *
 * No proof about the C code exists yet, so its behaviour is a locale parameter and its
 * refinement proofs are locale assumptions. They are not sorries: they become
 * proof obligations when the locale is interpreted for the C monitor, using l4v
 * and AutoCorres. THM-11 is not stated until that interpretation exists.
 *)

theory Agentic_Refinement
  imports Agentic_seL4.Agentic_Flow_Bridge Agentic_seL4.Agentic_Confidentiality
begin

locale monitor_implementation =
  fixes g :: config
    and init :: "'d \<Rightarrow> 'c"                      \<comment> \<open>boot, given the secret data\<close>
    and cstep :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> 'c \<Rightarrow> 'c"
    and good :: "'c \<Rightarrow> bool"                    \<comment> \<open>invariant of the implementation\<close>
    and to_mon :: "'c \<Rightarrow> monitored"             \<comment> \<open>the reference state that it stands for\<close>
  assumes tight: "tight_config g"
    and init_good: "good (init d)"
    and init_booted: "booted (fst (to_mon (init d)))"
    and init_badges: "unused_badges (fst (to_mon (init d)))"
    and init_seen: "snd (to_mon (init d)) = (\<lambda>_. [])"
    and init_cfg: "cfg (fst (to_mon (init d))) = g"
    and step_good: "good c \<Longrightarrow> good (cstep prog e c)"
    and step_mon: "good c \<Longrightarrow> to_mon (cstep prog e c) = rstep prog e (to_mon c)"
begin

definition crun :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> 'c \<Rightarrow> 'c" where
  "crun prog es c \<equiv> fold (cstep prog) es c"

lemma crun_simulates:
  "good c \<Longrightarrow> good (crun prog es c) \<and> to_mon (crun prog es c) = rrun prog es (to_mon c)"
  unfolding crun_def rrun_def
  by (induction es arbitrary: c) (simp_all add: step_good step_mon)

lemma init_linked: "linked (fst (to_mon (init d))) (snd (to_mon (init d)))"
  unfolding init_seen by (rule booted_linked(1)[OF init_booted init_badges])

text \<open>Every run of the implementation is a run of the flow system.\<close>

lemma crun_see:
  "see_run (to_mon (crun prog es (init d))) = yrun g prog es (see_run (to_mon (init d)))"
  using crun_simulates[OF init_good] rrun_see(1)[OF init_linked] init_cfg by simp

text \<open>
  THM-11, and the top of the skeleton. In every run of the implementation from boot,
  the capability invariants I2 to I6 hold. An external service learns no more about the
  secrets than the sanitisers released, if no call in flight was ever backed by a
  capability that another domain held as well.
\<close>

theorem monitor_refinement:
  shows "inv_cdt_revocable (fst (to_mon (crun prog es (init d))))"
    and "inv_badge_unique (fst (to_mon (crun prog es (init d))))"
    and "inv_rights_derived (fst (to_mon (crun prog es (init d))))"
    and "inv_flow_admissible (fst (to_mon (crun prog es (init d))))"
    and "inv_taint_monotonic (fst (to_mon (init d))) (fst (to_mon (crun prog es (init d))))"
    and "\<lbrakk> ylow g L (see_run (to_mon (init d))) (see_run (to_mon (init d'))); g_label g snk \<subseteq> L;
          calls_unshared g prog es (see_run (to_mon (init d)));
          calls_unshared g prog es (see_run (to_mon (init d')));
          releases g L prog es (see_run (to_mon (init d))) =
            releases g L prog es (see_run (to_mon (init d'))) \<rbrakk>
      \<Longrightarrow> obj_field (fst (to_mon (crun prog es (init d)))) [] o_received snk =
          obj_field (fst (to_mon (crun prog es (init d')))) [] o_received snk"
proof -
  let ?end = "\<lambda>d. fst (to_mon (crun prog es (init d)))"
  have steps: "steps (fst (to_mon (init d))) (?end d)"
    using crun_simulates[OF init_good] rrun_steps by metis
  then have r: "reachable (?end d)" using init_booted unfolding reachable_def by blast
  show "inv_cdt_revocable (?end d)" by (rule cdt_revocability[OF r])
  show "inv_badge_unique (?end d)" by (rule badge_uniqueness[OF r])
  show "inv_rights_derived (?end d)" by (rule rights_monotonic[OF r])
  show "inv_flow_admissible (?end d)" by (rule flow_admissibility[OF r])
  show "inv_taint_monotonic (fst (to_mon (init d))) (?end d)" by (rule taint_monotonic[OF steps])
  show "obj_field (?end d) [] o_received snk = obj_field (?end d') [] o_received snk"
    if low: "ylow g L (see_run (to_mon (init d))) (see_run (to_mon (init d')))" and snk: "g_label g snk \<subseteq> L"
      and rest: "calls_unshared g prog es (see_run (to_mon (init d)))"
        "calls_unshared g prog es (see_run (to_mon (init d')))"
        "releases g L prog es (see_run (to_mon (init d))) =
          releases g L prog es (see_run (to_mon (init d')))"
  proof -
    have ok: "sys_ok g (see_run (to_mon (init e)))" for e
      using linkedD(3)[OF init_linked[of e]] by (simp add: init_cfg)
    have "ylow g L (see_run (to_mon (crun prog es (init d)))) (see_run (to_mon (crun prog es (init d'))))"
      unfolding crun_see by (rule dynamic_confidentiality[OF tight ok ok low rest])
    from ylow_objD[OF this, of snk] snk show ?thesis by (simp add: yobj_view_def see_def)
  qed
qed

end

section \<open>The assumptions can be met\<close>

text \<open>
  The reference semantics implement themselves, booted with the objects of the example
  system. The hypotheses about confidentiality hold as well, for two different secrets.
\<close>

definition x_object :: obj_state where
  "x_object \<equiv> \<lparr>o_name = '''', o_kind = Tool, o_label = {}, o_clearance = Some {}, o_external = False,
    o_contents = '''', o_response = '''', o_server = None, o_sink = None, o_filter = \<lambda>_. True,
    o_mapped = {}, o_badges = {}, o_queue = [], o_inflight = [], o_received = []\<rparr>"

definition x_objects :: "string \<Rightarrow> obj_state list" where
  "x_objects v \<equiv> [x_object\<lparr>o_name := ''vault'', o_kind := Store, o_label := {''cred''},
      o_clearance := Some {''cred''}, o_contents := v\<rparr>,
    x_object\<lparr>o_name := ''net''\<rparr>,
    x_object\<lparr>o_name := ''san'', o_kind := Sanitiser, o_clearance := None, o_sink := Some ''net'',
      o_filter := \<lambda>d. d = ''report''\<rparr>]"

definition x_boot :: "string \<Rightarrow> monitored" where
  "x_boot v \<equiv> (fold (\<lambda>ob s. the (add_object ob s)) (x_objects v) init_state, \<lambda>_. [])"

lemma x_booted: "booted (fst (x_boot v))"
proof -
  let ?a = "x_objects v ! 0" and ?b = "x_objects v ! 1" and ?c = "x_objects v ! 2"
  let ?s1 = "the (add_object ?a init_state)"
  let ?s2 = "the (add_object ?b ?s1)"
  let ?s3 = "the (add_object ?c ?s2)"
  have "add_object ?a init_state = Some ?s1" "add_object ?b ?s1 = Some ?s2" "add_object ?c ?s2 = Some ?s3"
    by (simp_all add: x_objects_def x_object_def add_object_def init_state_def use_slot_def Let_def)
  then have "booted ?s3" by (blast intro: booted_init booted_add)
  then show ?thesis by (simp add: x_boot_def x_objects_def)
qed

lemma x_boot_objects:
  "m_objects (fst (x_boot v)) = [''vault'' \<mapsto> x_objects v ! 0, ''net'' \<mapsto> x_objects v ! 1, ''san'' \<mapsto> x_objects v ! 2]"
  by (simp add: x_boot_def x_objects_def x_object_def add_object_def init_state_def use_slot_def Let_def fun_eq_iff)

lemma x_boot_cfg: "cfg (fst (x_boot v)) = x_config"
  by (simp add: cfg_def x_config_def x_boot_objects obj_field_def sink_of_def eff_clearance_def
      x_objects_def x_object_def fun_eq_iff)

lemma x_boot_badges: "unused_badges (fst (x_boot v))"
  by (simp add: unused_badges_def x_boot_objects x_objects_def x_object_def)

lemma x_boot_see: "see_run (x_boot v) = yboot (x_data v) (\<lambda>_. '''')"
proof -
  have "obj_field (fst (x_boot v)) '''' o_contents = x_data v"
    "obj_field (fst (x_boot v)) '''' o_response = (\<lambda>_. '''')"
    by (simp_all add: obj_field_def x_boot_objects x_objects_def x_object_def x_data_def fun_eq_iff)
  moreover have "snd (x_boot v) = (\<lambda>_. [])" by (simp add: x_boot_def)
  ultimately show ?thesis using booted_linked(2)[OF x_booted x_boot_badges] by simp
qed

lemma monitor_refinement_nonvacuous:
  shows "monitor_implementation x_config x_boot rstep (\<lambda>_. True) (\<lambda>c. c)"
    and "ylow x_config {} (see_run (x_boot ''0'')) (see_run (x_boot ''1''))"
    and "x_boot ''0'' \<noteq> x_boot ''1''" "g_label x_config ''net'' \<subseteq> {}"
    and "calls_unshared x_config x_agent (x_before @ [Go ''agent'']) (see_run (x_boot v))"
    and "releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''0'')) =
      releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''1''))"
proof -
  show "monitor_implementation x_config x_boot rstep (\<lambda>_. True) (\<lambda>c. c)"
    by unfold_locales (simp_all only: x_tight x_booted x_boot_badges x_boot_cfg, simp add: x_boot_def)
  note w = dynamic_confidentiality_nonvacuous
  show "ylow x_config {} (see_run (x_boot ''0'')) (see_run (x_boot ''1''))"
    unfolding x_boot_see using w(1) by blast
  show "x_boot ''0'' \<noteq> x_boot ''1''"
  proof
    assume "x_boot ''0'' = x_boot ''1''"
    then have "see_run (x_boot ''0'') = see_run (x_boot ''1'')" by simp
    then show False unfolding x_boot_see using w(1) by blast
  qed
  show "g_label x_config ''net'' \<subseteq> {}" by (simp add: x_config_def)
  show "calls_unshared x_config x_agent (x_before @ [Go ''agent'']) (see_run (x_boot v))"
    unfolding x_boot_see by (rule no_passing_unshared) (simp add: no_passing_def x_before_def)
  show "releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''0'')) =
      releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''1''))"
    unfolding x_boot_see by (rule w(3))
qed

end
