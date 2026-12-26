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

section \<open>What seL4 can carry out\<close>

text \<open>
  The model has no limits and lets a domain copy a capability. The C monitor and seL4 have
  limits and no copies, so a step has to match only if it fits. The limits are:
  the domains that exist, the objects that boot has prepared for each, the labels that have
  a bit, the slots of one domain, the largest badge, and how many endpoint capabilities
  can be live at once.
\<close>

record limits =
  l_doms   :: "pd_id set"
  l_reach  :: "pd_id \<Rightarrow> obj_id set"
  l_labels :: label
  l_slots  :: nat
  l_badge  :: nat
  l_pool   :: nat

definition badged :: "sys \<Rightarrow> slot set" where
  "badged s \<equiv> {(p, k). \<exists>c. y_caps s p k = Some c \<and> k_badge c \<noteq> None}"

definition has_room :: "limits \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> bool" where
  "has_room m s p x \<equiv> p \<in> l_doms m \<and> x \<in> l_reach m p \<and> y_next s p \<le> l_slots m"

text \<open>The hardware has no mapping that allows writing and not reading.\<close>

definition mappable :: "right set \<Rightarrow> bool" where
  "mappable R \<equiv> Write \<in> R \<longrightarrow> Read \<in> R"

text \<open>
  No request issues Grant, so passing a capability on is always refused. An attempt to copy
  is refused on seL4. In the model that is a copy with no rights, so only other copies are
  left out here.
\<close>

fun fits :: "config \<Rightarrow> limits \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> sys \<Rightarrow> bool" where
  "fits g m prog (Ask (SGrant p x R)) s \<longleftrightarrow> has_room m s p x \<and> Grant \<notin> R \<and> mappable R"
| "fits g m prog (Ask (SMint p x R b)) s \<longleftrightarrow> has_room m s p x \<and> Grant \<notin> R \<and> Read \<notin> R \<and>
     b \<le> l_badge m \<and> card (badged s) < l_pool m"
| "fits g m prog (Ask (SDeclassify p x b)) s \<longleftrightarrow> has_room m s p x \<and>
     b \<le> l_badge m \<and> card (badged s) < l_pool m"
| "fits g m prog (Ask (SNarrow k R)) s \<longleftrightarrow>
     (\<forall>c. kcap_at s k = Some c \<and> is_mem g (k_obj c) \<longrightarrow> mappable R)"
| "fits g m prog (Ask (STaint p l)) s \<longleftrightarrow> p \<in> l_doms m \<and> l \<subseteq> l_labels m"
| "fits g m prog (Ask _) s \<longleftrightarrow> True"
| "fits g m prog (Go p) s \<longleftrightarrow>
     (\<forall>k R. prog p (y_seen s p) (y_taint s p) (y_caps s p) = DCopy k R \<longrightarrow> R = {})"

fun run_fits :: "config \<Rightarrow> limits \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> sys \<Rightarrow> bool" where
  "run_fits g m prog [] s \<longleftrightarrow> True"
| "run_fits g m prog (e # es) s \<longleftrightarrow> fits g m prog e s \<and> run_fits g m prog es (ystep g prog e s)"

lemma run_fits_no_passing: "run_fits g m prog es s \<Longrightarrow> no_passing es"
proof (induction es arbitrary: s)
  case (Cons e es)
  then have "no_passing es" "fits g m prog e s" by auto
  then show ?case by (auto simp: no_passing_def)
qed (simp add: no_passing_def)

section \<open>What an implementation has to show\<close>

text \<open>
  The state 'c has to be that of the C monitor, the kernel and the tool servers, and rel says
  which model states it can stand for. It is a relation and not a function because the model
  numbers capabilities in the order in which they were issued, which the C state does not hold.

  Isabelle cannot check the choice of 'c. If it contained a copy of the model, all of this
  would hold for any code. The parameters taint, held, runs and received say what the
  conclusion means outside the model. Whoever interprets the locale has to define
  them from the C monitor, the kernel and the tool servers.

  A model that has just booted has no entry for a domain that serves nothing, so rel has to
  treat a missing domain as one with no taint and no capabilities.

  A platform call can fail. The monitor then stops the domain for good and the model no longer
  describes the state, so a step has to match only if all its calls work. What is left after a
  failure is safe: no domain that can run has write or call on an object that its taint
  rules out. That needs the monitor to be able to stop a domain when something else has failed.
\<close>

definition by_monitor :: "sys_event \<Rightarrow> bool" where
  "by_monitor e \<equiv> case e of Ask r \<Rightarrow> (\<forall>x. r \<noteq> SServe x \<and> r \<noteq> SReply x) | Go _ \<Rightarrow> False"

locale monitor_implementation =
  fixes g :: config
    and lim :: limits
    and init :: "'d \<Rightarrow> 'c"                      \<comment> \<open>boot, given the secret data\<close>
    and boot :: "'d \<Rightarrow> monitored"              \<comment> \<open>the same in the model\<close>
    and monitor :: "sys_event \<Rightarrow> 'c \<Rightarrow> 'c"      \<comment> \<open>core.c and the platform layer\<close>
    and outside :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> 'c \<Rightarrow> 'c"  \<comment> \<open>the kernel, agents and tool servers\<close>
    and works :: "sys_event \<Rightarrow> 'c \<Rightarrow> bool"     \<comment> \<open>every platform call in the step succeeds\<close>
    and stops :: "sys_event \<Rightarrow> 'c \<Rightarrow> bool"     \<comment> \<open>a domain whose change fails in the step can be suspended\<close>
    and rel :: "'c \<Rightarrow> monitored \<Rightarrow> bool"
    and safe :: "'c \<Rightarrow> bool"                    \<comment> \<open>an invariant that failures keep\<close>
    and taint :: "'c \<Rightarrow> pd_id \<Rightarrow> label"
    and held :: "'c \<Rightarrow> pd_id \<Rightarrow> nat \<Rightarrow> (obj_id \<times> right set) option"  \<comment> \<open>what the kernel allows\<close>
    and runs :: "'c \<Rightarrow> pd_id \<Rightarrow> bool"
    and received :: "'c \<Rightarrow> obj_id \<Rightarrow> string list"  \<comment> \<open>what a tool has acted on\<close>
  assumes tight: "tight_config g"
    and boot_booted: "booted (fst (boot d))"
    and boot_badges: "unused_badges (fst (boot d))"
    and boot_seen: "snd (boot d) = (\<lambda>_. [])"
    and boot_cfg: "cfg (fst (boot d)) = g"
    and init_rel: "rel (init d) (boot d)"
    \<comment> \<open>To be proved about core.c, assuming that platform calls do as platform.h says.\<close>
    and monitor_step: "\<lbrakk> rel c m; by_monitor e; fits g lim prog e (see_run m); works e c \<rbrakk>
      \<Longrightarrow> rel (monitor e c) (rstep prog e m)"
    and monitor_safe: "\<lbrakk> safe c; by_monitor e; stops e c \<rbrakk> \<Longrightarrow> safe (monitor e c)"
    \<comment> \<open>About code that core.c does not contain.\<close>
    and outside_step: "\<lbrakk> rel c m; \<not> by_monitor e; fits g lim prog e (see_run m) \<rbrakk>
      \<Longrightarrow> rel (outside prog e c) (rstep prog e m)"
    and outside_safe: "\<lbrakk> safe c; \<not> by_monitor e \<rbrakk> \<Longrightarrow> safe (outside prog e c)"
    and rel_safe: "rel c m \<Longrightarrow> safe c"
    and safe_held: "\<lbrakk> safe c; runs c p; held c p k = Some (x, R); outbound R \<rbrakk>
      \<Longrightarrow> clears (g_clear g x) (taint c p)"
    and rel_taint: "rel c m \<Longrightarrow> taint c p = y_taint (see_run m) p"
    and rel_held: "rel c m \<Longrightarrow>
      held c p k = map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run m) p k)"
    and rel_received: "rel c m \<Longrightarrow> received c x = y_recv (see_run m) x"
begin

definition cstep :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> 'c \<Rightarrow> 'c" where
  "cstep prog e c \<equiv> if by_monitor e then monitor e c else outside prog e c"

definition crun :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> 'c \<Rightarrow> 'c" where
  "crun prog es c \<equiv> fold (cstep prog) es c"

text \<open>P holds at every request that the monitor handles.\<close>

primrec always :: "(sys_event \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> 'c \<Rightarrow> bool" where
  "always P prog [] c \<longleftrightarrow> True"
| "always P prog (e # es) c \<longleftrightarrow> (by_monitor e \<longrightarrow> P e c) \<and> always P prog es (cstep prog e c)"

lemma boot_linked: "linked (fst (boot d)) (snd (boot d))"
  unfolding boot_seen by (rule booted_linked(1)[OF boot_booted boot_badges])

lemma boot_see: "see_run (boot d) =
    yboot (obj_field (fst (boot d)) '''' o_contents) (obj_field (fst (boot d)) '''' o_response)"
  unfolding boot_seen by (rule booted_linked(2)[OF boot_booted boot_badges])

lemma crun_simulates:
  assumes "rel c m" "linked (fst m) (snd m)" "cfg (fst m) = g"
    and "run_fits g lim prog es (see_run m)" "always works prog es c"
  shows "rel (crun prog es c) (rrun prog es m)"
  using assms
proof (induction es arbitrary: c m)
  case Nil
  then show ?case by (simp add: crun_def rrun_def)
next
  case (Cons e es)
  obtain s h where m: "m = (s, h)" by (cases m)
  have L: "linked s h" and g: "cfg s = g" using Cons.prems(2,3) by (simp_all add: m)
  have "rel (cstep prog e c) (rstep prog e m)"
    using monitor_step outside_step Cons.prems(1,4,5) by (simp add: cstep_def)
  moreover have "run_fits g lim prog es (see_run (rstep prog e m))"
    using Cons.prems(4) rstep_see(1)[OF L, of prog e] by (simp add: m g)
  ultimately have "rel (crun prog es (cstep prog e c)) (rrun prog es (rstep prog e m))"
    using Cons.IH Cons.prems(5) rstep_linked[OF L, of prog e] rstep_see(3)[OF L, of prog e]
    by (simp add: m g)
  then show ?case by (simp add: crun_def rrun_def)
qed

lemma crun_safe: "safe c \<Longrightarrow> always stops prog es c \<Longrightarrow> safe (crun prog es c)"
  unfolding crun_def
  by (induction es arbitrary: c) (simp_all add: cstep_def monitor_safe outside_safe split: if_splits)

text \<open>
  THM-11, and the top of the skeleton, for runs from boot.

  \<^item> While every step fits and works, what the kernel and the monitor hold is what some model
    state says, and the capability invariants I2 to I6 hold there.
  \<^item> Even after failures, and for requests that do not fit, no domain that can run holds write
    or call on an object that its taint rules out.
  \<^item> While every step fits and works, an external service learns no more about the secrets than
    the sanitisers released. No condition on shared calls is needed, since no capability is
    passed on. Nothing is claimed about what a failure tells anyone.
\<close>

theorem monitor_refinement:
  shows "\<lbrakk> run_fits g lim prog es (see_run (boot d)); always works prog es (init d) \<rbrakk> \<Longrightarrow>
      \<exists>m. (\<forall>p. taint (crun prog es (init d)) p = y_taint (see_run m) p) \<and>
        (\<forall>p k. held (crun prog es (init d)) p k =
          map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run m) p k)) \<and>
        inv_cdt_revocable (fst m) \<and> inv_badge_unique (fst m) \<and> inv_rights_derived (fst m) \<and>
        inv_flow_admissible (fst m) \<and> inv_taint_monotonic (fst (boot d)) (fst m)"
    and "\<lbrakk> always stops prog es (init d); runs (crun prog es (init d)) p;
          held (crun prog es (init d)) p k = Some (x, R); outbound R \<rbrakk>
      \<Longrightarrow> clears (g_clear g x) (taint (crun prog es (init d)) p)"
    and "\<lbrakk> run_fits g lim prog es (see_run (boot d)); always works prog es (init d);
          run_fits g lim prog es (see_run (boot d')); always works prog es (init d');
          ylow g L (see_run (boot d)) (see_run (boot d')); g_label g snk \<subseteq> L;
          releases g L prog es (see_run (boot d)) = releases g L prog es (see_run (boot d')) \<rbrakk>
      \<Longrightarrow> received (crun prog es (init d)) snk = received (crun prog es (init d')) snk"
proof -
  let ?m = "rrun prog es (boot d)"
  have sim: "rel (crun prog es (init e)) (rrun prog es (boot e))"
    if "run_fits g lim prog es (see_run (boot e))" "always works prog es (init e)" for e
    by (rule crun_simulates[OF init_rel boot_linked boot_cfg that])
  have steps: "steps (fst (boot d)) (fst ?m)" by (rule rrun_steps)
  then have r: "reachable (fst ?m)" using boot_booted unfolding reachable_def by blast
  show "\<exists>m. (\<forall>p. taint (crun prog es (init d)) p = y_taint (see_run m) p) \<and>
        (\<forall>p k. held (crun prog es (init d)) p k =
          map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run m) p k)) \<and>
        inv_cdt_revocable (fst m) \<and> inv_badge_unique (fst m) \<and> inv_rights_derived (fst m) \<and>
        inv_flow_admissible (fst m) \<and> inv_taint_monotonic (fst (boot d)) (fst m)"
    if fit: "run_fits g lim prog es (see_run (boot d))" "always works prog es (init d)"
    using rel_taint[OF sim[OF fit]] rel_held[OF sim[OF fit]] cdt_revocability[OF r] badge_uniqueness[OF r]
      rights_monotonic[OF r] flow_admissibility[OF r] taint_monotonic[OF steps] by blast
  show "clears (g_clear g x) (taint (crun prog es (init d)) p)"
    if "always stops prog es (init d)" "runs (crun prog es (init d)) p"
      "held (crun prog es (init d)) p k = Some (x, R)" "outbound R"
    by (rule safe_held[OF crun_safe[OF rel_safe[OF init_rel] that(1)] that(2-4)])
  show "received (crun prog es (init d)) snk = received (crun prog es (init d')) snk"
    if fit: "run_fits g lim prog es (see_run (boot d))" "always works prog es (init d)"
      and fit': "run_fits g lim prog es (see_run (boot d'))" "always works prog es (init d')"
      and low: "ylow g L (see_run (boot d)) (see_run (boot d'))" and snk: "g_label g snk \<subseteq> L"
      and same: "releases g L prog es (see_run (boot d)) = releases g L prog es (see_run (boot d'))"
  proof -
    have see: "see_run (rrun prog es (boot e)) = yrun g prog es (see_run (boot e))" for e
      using rrun_see(1)[OF boot_linked] boot_cfg by simp
    have ok: "sys_ok g (see_run (boot e))" for e
      using linkedD(3)[OF boot_linked[of e]] by (simp add: boot_cfg)
    have shared: "calls_unshared g prog es (see_run (boot e))" for e
      unfolding boot_see by (rule no_passing_unshared[OF run_fits_no_passing[OF fit(1)]])
    have "ylow g L (see_run ?m) (see_run (rrun prog es (boot d')))"
      unfolding see by (rule dynamic_confidentiality[OF tight ok ok low shared shared same])
    from ylow_objD[OF this, of snk] snk show ?thesis
      by (simp add: yobj_view_def rel_received[OF sim[OF fit]] rel_received[OF sim[OF fit']])
  qed
qed

end

section \<open>The assumptions can be met\<close>

text \<open>
  The reference semantics implement themselves, booted with the objects of the example
  system. The hypotheses of the theorem hold as well, for two different secrets and the
  limits of the C monitor. This says nothing about whether the C code meets the assumptions.
\<close>

definition x_object :: obj_state where
  "x_object \<equiv> \<lparr>o_name = '''', o_kind = Tool, o_label = {}, o_clearance = Some {}, o_external = False,
    o_contents = '''', o_response = '''', o_answer = \<lambda>r _. r, o_server = None, o_sink = None, o_filter = \<lambda>_. True,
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

definition x_limits :: limits where
  "x_limits \<equiv> \<lparr>l_doms = {''agent''}, l_reach = \<lambda>_. {''vault'', ''net'', ''san''}, l_labels = {''cred''},
    l_slots = 64, l_badge = 255, l_pool = 64\<rparr>"

lemma x_badged:
  "badged (x_state v l Map.empty n h net b b') = {}"
  "badged (x_state v l x_caps2 n h net b b') = {(''agent'', 1)}"
  by (auto simp: badged_def x_state_def x_lost_def x_vault_def split: if_splits)

lemma x_fits: "run_fits x_config x_limits x_agent (x_before @ [Go ''agent'']) (see_run (x_boot v))"
  unfolding x_boot_see x_before_def append.simps run_fits.simps x0 x1 x2 x3 x4 x5 x6
  by (simp add: has_room_def mappable_def x_badged del: One_nat_def, simp add: x_limits_def x_state_def x_agent_def)

definition x_good :: "monitored \<Rightarrow> bool" where
  "x_good m \<equiv> linked (fst m) (snd m) \<and> cfg (fst m) = x_config"

lemma x_good_step: "x_good m \<Longrightarrow> x_good (rstep prog e m)"
  by (cases m) (simp add: x_good_def rstep_linked rstep_see(3))

lemma x_good_boot: "x_good (x_boot v)"
proof -
  have "snd (x_boot v) = (\<lambda>_. [])" by (simp add: x_boot_def)
  then show ?thesis
    using booted_linked(1)[OF x_booted x_boot_badges] by (simp only: x_good_def x_boot_cfg simp_thms)
qed

lemma x_good_held:
  assumes "x_good m" "map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run m) p k) = Some (x, R)" "outbound R"
  shows "clears (g_clear x_config x) (y_taint (see_run m) p)"
proof -
  have "caps_ok x_config (see_run m)" using assms(1) linkedD(3) by (force simp: x_good_def sys_ok_def)
  then show ?thesis using assms(2,3) unfolding caps_ok_def by auto
qed

lemma monitor_refinement_nonvacuous:
  shows "monitor_implementation x_config x_limits x_boot x_boot (rstep prog) rstep
      (\<lambda>_ _. True) (\<lambda>_ _. True) (\<lambda>c m. c = m \<and> x_good m) x_good (\<lambda>c. y_taint (see_run c))
      (\<lambda>c p k. map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run c) p k)) (\<lambda>_ _. True)
      (\<lambda>c. y_recv (see_run c))"
    and "run_fits x_config x_limits x_agent (x_before @ [Go ''agent'']) (see_run (x_boot v))"
    and "ylow x_config {} (see_run (x_boot ''0'')) (see_run (x_boot ''1''))"
    and "x_boot ''0'' \<noteq> x_boot ''1''" "g_label x_config ''net'' \<subseteq> {}"
    and "releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''0'')) =
      releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''1''))"
proof -
  have any: "rstep prog e m = rstep prog' e m" if "by_monitor e" for prog' e m
    using that by (cases m; cases e) (simp_all add: by_monitor_def)
  show "monitor_implementation x_config x_limits x_boot x_boot (rstep prog) rstep
      (\<lambda>_ _. True) (\<lambda>_ _. True) (\<lambda>c m. c = m \<and> x_good m) x_good (\<lambda>c. y_taint (see_run c))
      (\<lambda>c p k. map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run c) p k)) (\<lambda>_ _. True)
      (\<lambda>c. y_recv (see_run c))"
  proof (unfold_locales, goal_cases)
    case 7
    then show ?case using any x_good_step by metis
  next
    case (12 c p k x R)
    then show ?case by (blast intro: x_good_held)
  qed (simp_all only: x_tight x_booted x_boot_badges x_boot_cfg x_good_boot x_good_step simp_thms, simp add: x_boot_def)
  show "run_fits x_config x_limits x_agent (x_before @ [Go ''agent'']) (see_run (x_boot v))" by (rule x_fits)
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
  show "releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''0'')) =
      releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''1''))"
    unfolding x_boot_see by (rule w(3))
qed

end
