(*
 * The result behind THM-08 as an instance of the AFP's Abstract_BD_Security.
 *
 * The session Agentic_seL4 imports no library but HOL, so that its audit can rule out
 * ML. This theory needs the AFP, so it is a session of its own, and no registered
 * theorem depends on it.
 *)

theory Agentic_BD_Security
  imports Agentic_seL4.Agentic_Declassification Bounded_Deducibility_Security.Abstract_BD_Security
begin

text \<open>
  A trace is a state to start from and a schedule. The configuration, the observer and
  the domains' programs are fixed.

  \<^item> The secret value is the starting state, with the schedule and what the sanitisers
    released to the observer.
  \<^item> The observation is the schedule and what the observer sees after each event.
  \<^item> The bound lets the starting state be any other that looks the same at the start and
    from which the sanitisers release the same. The other conditions say that the
    replacement is a state of the system.
  \<^item> The trigger condition limits the traces to those in which only domains above the
    observer act.

  The filter in a sanitiser stays an assumption (C4). The bound says what was released,
  not that releasing it was wise.
\<close>

type_synonym high_trace = "sys \<times> sys_event list"
type_synonym high_secret = "sys \<times> sys_event list \<times> (obj_id \<times> string) option list"

definition valid_trace :: "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> high_trace \<Rightarrow> bool" where
  "valid_trace g prog \<equiv> \<lambda>(s, es). sys_ok g s \<and> calls_unshared g prog es s"

definition secret_of :: "config \<Rightarrow> label \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> high_trace \<Rightarrow> high_secret" where
  "secret_of g L prog \<equiv> \<lambda>(s, es). (s, es, releases g L prog es s)"

definition release_bound :: "config \<Rightarrow> label \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> high_secret \<Rightarrow> high_secret \<Rightarrow> bool" where
  "release_bound g L prog \<equiv> \<lambda>(s, es, rs) (t, es', rs').
     es' = es \<and> rs' = rs \<and> ylow g L s t \<and> valid_trace g prog (t, es) \<and> releases g L prog es t = rs'"

global_interpretation sanitiser: Abstract_BD_Security
  where validSystemTrace = "valid_trace g prog"
    and V = "secret_of g L prog"
    and O = "\<lambda>(s, es). (es, low_views g L prog es s)"
    and B = "release_bound g L prog"
    and TT = "\<lambda>(s, es). only_high g L prog es s"
  for g L prog .

theorem sanitiser_bd_secure:
  assumes "tight_config g"
  shows "sanitiser.secure g prog L"
  unfolding sanitiser.secure_def
proof (intro allI impI, elim conjE)
  fix tr v v'
  assume valid: "valid_trace g prog tr" and high: "case tr of (s, es) \<Rightarrow> only_high g L prog es s"
    and bound: "release_bound g L prog v v'" and v: "secret_of g L prog tr = v"
  obtain s es where tr: "tr = (s, es)" by (cases tr)
  obtain t where v': "v' = (t, es, releases g L prog es s)" and low: "ylow g L s t"
    and t: "valid_trace g prog (t, es)" and same: "releases g L prog es t = releases g L prog es s"
    using bound v unfolding tr by (cases v') (auto simp: release_bound_def secret_of_def)
  have "low_views g L prog es s = low_views g L prog es t"
    by (rule high_run_bounded[OF assms _ _ low]) (use valid t high same in \<open>simp_all add: tr valid_trace_def\<close>)
  then show "\<exists>tr1. valid_trace g prog tr1 \<and>
      (case tr1 of (s, es) \<Rightarrow> (es, low_views g L prog es s)) =
      (case tr of (s, es) \<Rightarrow> (es, low_views g L prog es s)) \<and> secret_of g L prog tr1 = v'"
    using t same by (intro exI[of _ "(t, es)"]) (simp add: tr v' secret_of_def)
qed

section \<open>Non-vacuity\<close>

text \<open>
  In the example system the tainted agent reports through the sanitiser. The report is
  released, the observer sees a change, and the bound still relates two different secrets.
\<close>

lemma sanitiser_bd_secure_nonvacuous:
  fixes v
  defines "s \<equiv> \<lambda>v. yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. ''''))" and "es \<equiv> [Go ''agent'']"
  shows "tight_config x_config" and "valid_trace x_config x_agent (s v, es)"
    and "only_high x_config {} x_agent es (s v)"
    and "releases x_config {} x_agent es (s v) = [Some (''net'', ''report'')]"
    and "release_bound x_config {} x_agent (secret_of x_config {} x_agent (s ''0'', es))
           (secret_of x_config {} x_agent (s ''1'', es))"
    and "s ''0'' \<noteq> s ''1''"
    and "\<not> ylow x_config {} (s v) (yrun x_config x_agent es (s v))"
proof -
  note example = sanitised_declassification_nonvacuous
  show "tight_config x_config" by (rule x_tight)
  have no_calls: "sole_caller (yrun x_config x_agent (take n es) (s v))" for n v
  proof (cases n)
    case 0
    then show ?thesis using example(2)[of v] by (simp add: s_def yrun_def)
  next
    case (Suc m)
    then have "yrun x_config x_agent (take n es) (s v) = ystep x_config x_agent (Go ''agent'') (s v)"
      by (simp add: es_def yrun_def)
    then show ?thesis unfolding s_def x_run x7 by (simp add: sole_caller_def x_state_def)
  qed
  then show valid: "valid_trace x_config x_agent (s v, es)" for v
    using example(1)[of v] by (simp add: valid_trace_def calls_unshared_def s_def)
  show "only_high x_config {} x_agent es (s v)"
    using example(4)[of v] by (simp add: es_def s_def)
  have rel: "releases x_config {} x_agent es (s v) = [Some (''net'', ''report'')]" for v
    unfolding s_def es_def x_run releases.simps x_last by (simp add: visible_def x_config_def)
  then show "releases x_config {} x_agent es (s v) = [Some (''net'', ''report'')]" .
  have "ylow x_config {} (s ''0'') (s ''1'')"
    unfolding s_def x_run
    by (auto simp: ylow_def ydom_view_def yobj_view_def x_state_def x_config_def fun_eq_iff)
  then show "release_bound x_config {} x_agent (secret_of x_config {} x_agent (s ''0'', es))
      (secret_of x_config {} x_agent (s ''1'', es))"
    using valid[of "''1''"] rel by (simp add: release_bound_def secret_of_def)
  have "y_mem (s ''0'') ''vault'' \<noteq> y_mem (s ''1'') ''vault''" unfolding s_def x_run by (simp add: x_state_def)
  then show "s ''0'' \<noteq> s ''1''" by metis
  show "\<not> ylow x_config {} (s v) (yrun x_config x_agent es (s v))"
    using example(5)[of v] by (simp add: s_def es_def yrun_def)
qed

end
