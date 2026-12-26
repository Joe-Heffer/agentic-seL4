(*
 * The one link between the reference semantics and the flow system: every run of
 * Agentic_Semantics is a run of Agentic_Flow_System (rrun_see). What is proved about
 * the flow system therefore holds of the reference semantics, and an implementation
 * has to refine the reference semantics only.
 *)

theory Agentic_Flow_Bridge
  imports Agentic_Flow_View
begin

section \<open>The reference semantics, driven by the same events\<close>

text \<open>
  The state of the monitor and what each domain has observed. A domain names its
  capabilities by slot. The semantics name them by identifier, so an action on an
  empty slot has no counterpart there and is refused.
\<close>

type_synonym monitored = "monitor_state \<times> seen"

abbreviation see_run :: "monitored \<Rightarrow> sys" where
  "see_run m \<equiv> see (fst m) (snd m)"

fun sup_action :: "monitor_state \<Rightarrow> sup_request \<Rightarrow> action option" where
  "sup_action s (SGrant p x R) = Some (OpGrant monitor_pd p x R)"
| "sup_action s (SMint p x R b) = Some (OpMint monitor_pd p x R b)"
| "sup_action s (SDeclassify p x b) = Some (OpDeclassify monitor_pd p x b)"
| "sup_action s (SNarrow k R) = map_option (\<lambda>cid. OpNarrow monitor_pd cid R) (cap_at (m_caps s) k)"
| "sup_action s (SRevoke k) = map_option (OpRevoke monitor_pd) (cap_at (m_caps s) k)"
| "sup_action s (STaint p l) = Some (OpTaint monitor_pd p l)"
| "sup_action s (SServe x) = Some (SrvProcess x)"
| "sup_action s (SReply x) = Some (SrvReply x)"

definition is_memory :: "monitor_state \<Rightarrow> cap_id \<Rightarrow> bool" where
  "is_memory s cid \<equiv> \<exists>c ob. m_caps s cid = Some c \<and> m_objects s (c_obj c) = Some ob \<and>
     (o_kind ob = Buffer \<or> o_kind ob = Store)"

fun dom_act :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> dom_action \<Rightarrow> action option" where
  "dom_act s p (DRead k) = map_option (ActRead p) (cap_at (m_caps s) (p, k))"
| "dom_act s p (DWrite k d) = map_option
     (\<lambda>cid. if is_memory s cid then ActWrite p cid d else ActSend p cid d) (cap_at (m_caps s) (p, k))"
| "dom_act s p (DCall k d hold) = map_option (\<lambda>cid. ActCall p cid d hold) (cap_at (m_caps s) (p, k))"
| "dom_act s p (DCopy k R) = map_option (\<lambda>cid. ActCopy p cid (Some R)) (cap_at (m_caps s) (p, k))"
| "dom_act s p (DGive k via q) = (case (cap_at (m_caps s) (p, k), cap_at (m_caps s) (p, via)) of
     (Some cid, Some v) \<Rightarrow> Some (ActTransfer p cid v q) | _ \<Rightarrow> None)"
| "dom_act s p DIdle = None"

text \<open>What the acting domain is told. A transfer returns nothing, whether or not it arrived.\<close>

definition told :: "ret_val \<Rightarrow> obs" where
  "told v \<equiv> case v of
     RetStr d \<Rightarrow> Data [d] | RetStrOpt r \<Rightarrow> (case r of Some d \<Rightarrow> Data [d] | None \<Rightarrow> Done) | _ \<Rightarrow> Done"

definition log :: "pd_id set \<Rightarrow> obs \<Rightarrow> seen \<Rightarrow> seen" where
  "log P a h \<equiv> \<lambda>p. if p \<in> P then h p @ [a] else h p"

definition attempt :: "monitor_state \<Rightarrow> action option \<Rightarrow> (ret_val \<times> monitor_state) option" where
  "attempt s a \<equiv> case a of None \<Rightarrow> None | Some a' \<Rightarrow> exec_action a' s"

text \<open>The reply that a tool gives once it has received every call in flight.\<close>

definition reply_of :: "obj_state \<Rightarrow> string" where
  "reply_of ob \<equiv> o_answer ob (o_response ob) (o_received ob @ map (snd \<circ> snd) (o_inflight ob))"

definition answered :: "monitor_state \<Rightarrow> sup_request \<Rightarrow> seen \<Rightarrow> seen" where
  "answered s r h \<equiv> case r of
     SReply x \<Rightarrow> log ((fst \<circ> snd) ` set (obj_field s [] o_inflight x)) (Data [obj_field s '''' reply_of x]) h
   | _ \<Rightarrow> h"

fun rstep :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> monitored \<Rightarrow> monitored" where
  "rstep prog (Ask r) (s, h) = (case attempt s (sup_action s r) of
     None \<Rightarrow> (s, h) | Some (_, s') \<Rightarrow> (s', answered s r h))"
| "rstep prog (Go p) (s, h) =
     (let a = prog p (h p) (taint_of s p) (see_caps (m_caps s) p)
      in if a = DIdle then (s, h)
         else case attempt s (dom_act s p a) of
           None \<Rightarrow> (s, log {p} Refused h) | Some (v, s') \<Rightarrow> (s', log {p} (told v) h))"

text \<open>What the step does before the endpoints of a lost buffer's server go.\<close>

definition attempt_raw :: "monitor_state \<Rightarrow> action option \<Rightarrow> (ret_val \<times> monitor_state) option" where
  "attempt_raw s a \<equiv> case a of None \<Rightarrow> None | Some a' \<Rightarrow> exec_raw a' s"

lemma attempt_via: "attempt s a = map_option (\<lambda>(v, t). (v, leave_servers s t)) (attempt_raw s a)"
  by (simp add: attempt_def attempt_raw_def exec_action_def split: option.split)

lemma attempt_raw_core: "core_inv s \<Longrightarrow> attempt_raw s a = Some (v, t) \<Longrightarrow> core_inv t"
  by (rule raw_core[of s "the a"]) (auto simp: attempt_raw_def raw_step_def split: option.splits)

lemma attempt_step: "attempt s a = Some (v, s') \<Longrightarrow> step s (the a) s'"
  by (auto simp: attempt_def step_def split: option.splits)

lemma rstep_steps: "steps (fst m) (fst (rstep prog e m))"
proof -
  obtain s h where m: "m = (s, h)" by (cases m)
  have "steps s s'" if "attempt s a = Some (v, s')" for a v s'
    using attempt_step[OF that] by blast
  then show ?thesis unfolding m by (cases e) (auto simp: Let_def split: option.split)
qed

section \<open>Looking things up\<close>

definition linked :: "monitor_state \<Rightarrow> seen \<Rightarrow> bool" where
  "linked s h \<equiv> core_inv s \<and> plain s \<and> sys_ok (cfg s) (see s h)"

lemma linkedD:
  assumes "linked s h"
  shows "core_inv s" "plain s" "sys_ok (cfg s) (see s h)" "base_inv s" "wf_state s" "messages_ok (cfg s) (see s h)"
  using assms by (simp_all add: linked_def core_inv_def base_inv_def sys_ok_def)

lemma cfg_none [simp]: "m_objects s x = None \<Longrightarrow> g_kind (cfg s) x = None"
  by (simp add: cfg_def)

lemma cfg_some:
  assumes "m_objects s x = Some ob"
  shows "g_kind (cfg s) x = Some (o_kind ob)" "g_label (cfg s) x = o_label ob"
    "clears (g_clear (cfg s) x) l = admits ob l" "g_server (cfg s) x = o_server ob"
    "g_san (cfg s) x = sink_of s ob" "g_answer (cfg s) x r d = [o_answer ob r d]"
  using assms by (simp_all add: cfg_def obj_field_def clears_def admits_def)

lemma open_cfg: "wf_state s \<Longrightarrow> open_sanitisers (cfg s)"
  unfolding open_sanitisers_def
proof (intro allI impI)
  fix x assume s: "wf_state s" and x: "g_kind (cfg s) x = Some Sanitiser"
  then obtain ob where ob: "m_objects s x = Some ob" "o_kind ob = Sanitiser" by (auto simp: cfg_def)
  then have "o_clearance ob = None" using wf_objD[OF s ob(1)] by (simp add: wf_obj_def)
  then show "g_clear (cfg s) x = None" using ob by (simp add: cfg_def obj_field_def eff_clearance_def)
qed

lemma lookup:
  assumes s: "core_inv s"
  obtains (empty) "cap_at (m_caps s) (p, k) = None" "see_caps (m_caps s) p k = None"
  | (cap) cid c ob pd where "cap_at (m_caps s) (p, k) = Some cid" "see_caps (m_caps s) p k = Some (kcap_of (m_caps s) cid c)"
      "m_caps s cid = Some c" "slot_of c = (p, k)" "c_holder c = p" "p \<noteq> monitor_pd"
      "m_objects s (c_obj c) = Some ob" "m_pds s p = Some pd" "taint_of s p = p_taint pd"
      "Write \<in> c_rights c \<or> Call \<in> c_rights c \<Longrightarrow> admits ob (p_taint pd)"
proof (cases "cap_at (m_caps s) (p, k)")
  case None
  then show ?thesis using empty by (simp add: see_caps_def)
next
  case (Some cid)
  note wf = core_wf[OF s]
  obtain c where c: "m_caps s cid = Some c" "slot_of c = (p, k)" "c_holder c = p" "c_holder c \<noteq> monitor_pd"
    using cap_at_SomeD[OF wf Some] by auto
  obtain ob where ob: "m_objects s (c_obj c) = Some ob" using cap_object[OF wf c(1)] .
  obtain pd where pd: "m_pds s p = Some pd" using wf_capD[OF wf c(1)] c(3) unfolding wf_cap_def by blast
  have "see_caps (m_caps s) p k = Some (kcap_of (m_caps s) cid c)" using Some c(1) by (simp add: see_caps_def)
  moreover have "admits ob (p_taint pd)" if "Write \<in> c_rights c \<or> Call \<in> c_rights c"
    using core_flow[OF s] c ob pd that unfolding inv_flow_admissible_def by blast
  ultimately show ?thesis using cap[OF Some _ c(1-3) _ ob pd] c(3,4) pd by (simp add: taint_of_def)
qed

lemma see_log: "see s (log P a h) = tell P a (see s h)"
  by (rule sys.equality) (simp_all add: tell_def log_def fun_eq_iff)

lemma messages_ok_log: "messages_ok g (see s h') \<Longrightarrow> messages_ok g (see s h)"
  by (simp only: messages_ok_def holds_def see_simps)

lemma messages_ok_put: "messages_ok g (put x d s) = messages_ok g s"
  by (simp add: messages_ok_def holds_def put_def)

lemma sys_ok_log: "sys_ok g (see s h') \<Longrightarrow> sys_ok g (see s h)"
  by (erule sys_ok_cong) simp_all

section \<open>Changes to one object\<close>

abbreviation set_obj :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> obj_state \<Rightarrow> monitor_state" where
  "set_obj s x ob \<equiv> s\<lparr>m_objects := (m_objects s)(x \<mapsto> ob)\<rparr>"

lemma see_set_obj:
  "see (set_obj s x ob) h = (see s h)\<lparr>
    y_mem := (y_mem (see s h))(x := o_contents ob), y_recv := (y_recv (see s h))(x := o_received ob),
    y_resp := (y_resp (see s h))(x := o_response ob), y_badges := (y_badges (see s h))(x := o_badges ob),
    y_queue := (y_queue (see s h))(x := o_queue ob), y_calls := (y_calls (see s h))(x := o_inflight ob)\<rparr>"
  by (intro sys.equality ext) (simp_all add: obj_field_def taint_of_def next_slot_def)

lemma plain_set_obj:
  "plain s \<Longrightarrow> m_objects s x = Some ob \<Longrightarrow> o_mapped ob' = o_mapped ob \<Longrightarrow> o_server ob' = o_server ob \<Longrightarrow>
    plain (set_obj s x ob')"
  unfolding plain_def server_set_def by (simp split: if_split) metis

lemma cfg_set_obj:
  assumes "m_objects s x = Some ob" "o_kind ob' = o_kind ob" "o_label ob' = o_label ob"
    "o_clearance ob' = o_clearance ob" "o_server ob' = o_server ob" "o_sink ob' = o_sink ob" "o_filter ob' = o_filter ob"
    "o_answer ob' = o_answer ob"
  shows "cfg (set_obj s x ob') = cfg s"
  by (rule cfg_same) (use assms in \<open>simp add: option.rel_refl\<close>)

lemma see_field:
  assumes "m_objects s x = Some ob"
  shows "y_mem (see s h) x = o_contents ob" "y_recv (see s h) x = o_received ob" "y_resp (see s h) x = o_response ob"
    "y_badges (see s h) x = o_badges ob" "y_queue (see s h) x = o_queue ob" "y_calls (see s h) x = o_inflight ob"
  using assms by (simp_all add: obj_field_def)

section \<open>Issuing, with the taint of a read\<close>

lemma plain_ensure: "plain s \<Longrightarrow> plain (ensure_pd p s)"
  unfolding plain_def ensure_pd_same(1,2) .

lemma cfg_ensure: "cfg (ensure_pd p s) = cfg s"
  by (rule cfg_cong) simp

lemma plain_issue:
  assumes "plain s" "p \<noteq> monitor_pd"
  shows "plain (issue p x R b pid s)"
proof -
  have K: "m_caps (issue p x R b pid s) cid = Some c \<Longrightarrow> m_caps s cid = Some c \<or> c_holder c = p" for cid c
    by (auto simp: issue_def new_cap_def map_buffer_if_rw_def use_slot_def Let_def split: option.splits if_split_asm)
  have O: "\<exists>ob0. m_objects s y = Some ob0 \<and> o_mapped ob \<subseteq> insert p (o_mapped ob0) \<and> server_set ob = server_set ob0"
    if "m_objects (issue p x R b pid s) y = Some ob" for y ob
    using that
    by (auto simp: issue_def new_cap_def map_buffer_if_rw_def use_slot_def Let_def split: option.splits if_split_asm)
  show ?thesis
    unfolding plain_def
  proof (intro conjI allI impI)
    fix cid c assume "m_caps (issue p x R b pid s) cid = Some c \<and> c_holder c = monitor_pd"
    then show "c_badge c = None" using K[of cid c] assms unfolding plain_def by blast
  next
    fix y ob assume "m_objects (issue p x R b pid s) y = Some ob"
    from O[OF this] show "monitor_pd \<notin> o_mapped ob - server_set ob" using assms unfolding plain_def by blast
  qed
qed

lemma cfg_issue: "cfg (issue p x R b pid s) = cfg s"
proof -
  have "cfg (map_buffer_if_rw p x R t) = cfg t" for t
  proof (cases "m_objects t x")
    case None then show ?thesis by (simp add: map_buffer_if_rw_def)
  next
    case (Some ob)
    then show ?thesis by (simp add: map_buffer_if_rw_def cfg_set_obj)
  qed
  moreover have "cfg (snd (new_cap p x R b pid s)) = cfg s"
    by (rule cfg_cong) (simp add: new_cap_def use_slot_def Let_def split: option.split)
  ultimately show ?thesis by (simp add: issue_def)
qed

lemma issue_as_new_cap_wf:
  assumes "core_inv (issue p x R b pid s)" "wf_state s" "m_caps s pid = Some d" "p \<noteq> monitor_pd"
  shows "wf_state (snd (new_cap p x R b pid s))"
proof -
  let ?u = "snd (new_cap p x R b pid s)" and ?t = "issue p x R b pid s"
  have t: "wf_state ?t" using core_wf[OF assms(1)] .
  have same: "m_caps ?t = m_caps ?u" "m_pds ?t = m_pds ?u" "m_next_id ?t = m_next_id ?u" "m_originals ?t = m_originals ?u"
    by (auto simp: issue_def map_buffer_if_rw_def split: option.split)
  have objs: "rel_option (\<lambda>a b. \<exists>M. b = a\<lparr>o_mapped := M\<rparr>) (m_objects ?u y) (m_objects ?t y)" for y
  proof -
    have "\<exists>M. ob = ob\<lparr>o_mapped := M\<rparr>" for ob :: obj_state by (rule exI[of _ "o_mapped ob"]) simp
    then have refl: "rel_option (\<lambda>a b. \<exists>M. b = a\<lparr>o_mapped := M\<rparr>) z z" for z :: "obj_state option"
      by (cases z) simp_all
    show ?thesis unfolding issue_def map_buffer_if_rw_def
      using refl by (auto split: option.split)
  qed
  have caps: "wf_cap ?u cid c" if "wf_cap ?t cid c" for cid c
  proof -
    obtain ob where ob: "m_objects ?t (c_obj c) = Some ob" "set_option (c_badge c) \<subseteq> o_badges ob"
      using \<open>wf_cap ?t cid c\<close> unfolding wf_cap_def by blast
    obtain ob0 where "m_objects ?u (c_obj c) = Some ob0" "set_option (c_badge c) \<subseteq> o_badges ob0"
      using objs[of "c_obj c"] ob by (auto simp: option_rel_Some2)
    then show ?thesis using \<open>wf_cap ?t cid c\<close> unfolding wf_cap_def same next_slot_def by blast
  qed
  have objs2: "wf_obj ?u y ob" if u: "m_objects ?u y = Some ob" for y ob
  proof -
    obtain M where "m_objects ?t y = Some (ob\<lparr>o_mapped := M\<rparr>)"
      using objs[of y] unfolding u option_rel_Some1 by blast
    then have "wf_obj ?t y (ob\<lparr>o_mapped := M\<rparr>)" using wf_objD[OF t] by blast
    then show ?thesis unfolding wf_obj_def same by simp
  qed
  have none: "m_objects ?t y \<noteq> None \<Longrightarrow> m_objects ?u y \<noteq> None" for y
    using objs[of y] by (cases "m_objects ?u y") auto
  show ?thesis using t caps objs2 none unfolding wf_state_parts same by blast
qed

lemma see_issue_taint:
  assumes L: "core_inv s" "plain s" "sys_ok (cfg s) (see s h)" and I: "core_inv (issue p x R b pid s)"
    and p: "p \<noteq> monitor_pd" "m_pds s p \<noteq> None" and d: "m_caps s pid = Some d" and x: "m_objects s x = Some ob"
    and t: "t = (if Read \<in> R then do_taint p (o_label ob) (issue p x R b pid s) else issue p x R b pid s)"
  shows "see t h = issue_kcap (cfg s) p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = b,
      k_line = (if c_holder d = monitor_pd then [] else (slot_of d, c_issued d) # line_of (m_caps s) pid)\<rparr> (see s h)"
    and "plain t" and "cfg t = cfg s"
proof -
  let ?i = "issue p x R b pid s"
  note wf = core_wf[OF L(1)]
  note S = see_issue[OF wf issue_as_new_cap_wf[OF I wf d p(1)] p d, where h = h]
  note P = plain_issue[OF L(2) p(1), of x R b pid] and C = cfg_issue[of p x R b pid s]
  have m: "messages_ok (cfg ?i) (see ?i h)" unfolding S C by (rule messages_ok_add[OF L(3)])
  note T = see_taint[OF I P m, of p "o_label ob"]
  show "see t h = issue_kcap (cfg s) p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = b,
      k_line = (if c_holder d = monitor_pd then [] else (slot_of d, c_issued d) # line_of (m_caps s) pid)\<rparr> (see s h)"
    unfolding t issue_kcap_def using T(1) S C cfg_some(2)[OF x] by simp
  show "plain t" "cfg t = cfg s" unfolding t using T(2,3) P C by simp_all
qed

section \<open>What domains do\<close>

text \<open>
  Leaving aside the endpoints that go with a lost buffer, an action by a domain and a request to the monitor each follow the flow system: they are
  refused in both, or they lead to matching states.
\<close>

abbreviation dom_ok :: "monitor_state \<Rightarrow> seen \<Rightarrow> pd_id \<Rightarrow> dom_action \<Rightarrow> bool" where
  "dom_ok s h p a \<equiv> case attempt_raw s (dom_act s p a) of
      None \<Rightarrow> dom_raw (cfg s) p a (see s h) = tell {p} Refused (see s h)
    | Some (v, s') \<Rightarrow> see s' (log {p} (told v) h) = dom_raw (cfg s) p a (see s h) \<and> plain s' \<and> cfg s' = cfg s"

abbreviation sup_ok :: "monitor_state \<Rightarrow> seen \<Rightarrow> sup_request \<Rightarrow> bool" where
  "sup_ok s h r \<equiv> case attempt_raw s (sup_action s r) of
      None \<Rightarrow> sup_raw (cfg s) r (see s h) = see s h
    | Some (v, s') \<Rightarrow> see s' (answered s r h) = sup_raw (cfg s) r (see s h) \<and> plain s' \<and> cfg s' = cfg s"

lemma see_read:
  assumes L: "linked s h"
  shows "dom_ok s h p (DRead k)"
proof (rule lookup[OF linkedD(1)[OF L], of p k])
  assume "cap_at (m_caps s) (p, k) = None" "see_caps (m_caps s) p k = None"
  then show ?thesis by (simp add: attempt_raw_def)
next
  fix cid c ob pd
  assume c: "cap_at (m_caps s) (p, k) = Some cid" "see_caps (m_caps s) p k = Some (kcap_of (m_caps s) cid c)"
    "m_caps s cid = Some c" "slot_of c = (p, k)" "c_holder c = p" "p \<noteq> monitor_pd"
    "m_objects s (c_obj c) = Some ob" "m_pds s p = Some pd" "taint_of s p = p_taint pd"
  note T = see_taint[OF linkedD(1,2,6)[OF L], of p "o_label ob"]
  show ?thesis
  proof (cases "Read \<in> c_rights c \<and> is_mem (cfg s) (c_obj c)")
    case True
    then have "attempt_raw s (dom_act s p (DRead k)) = Some (RetStr (o_contents ob), do_taint p (o_label ob) s)"
      using c by (auto simp: attempt_raw_def exec_raw_def is_mem_def cfg_some)
    moreover have "dom_raw (cfg s) p (DRead k) (see s h) =
        raise (cfg s) p (o_label ob) (see s (log {p} (Data [o_contents ob]) h))"
      using True c by (simp add: Let_def see_log cfg_some(2)[OF c(7)] see_field[OF c(7), simplified])
    moreover have "see (do_taint p (o_label ob) s) h' = raise (cfg s) p (o_label ob) (see s h')" for h'
      by (rule see_taint(1)[OF linkedD(1,2)[OF L] messages_ok_log[OF linkedD(6)[OF L]]])
    ultimately show ?thesis using T(2,3) by (simp add: told_def)
  next
    case False
    then have "attempt_raw s (dom_act s p (DRead k)) = None"
      using c by (auto simp: attempt_raw_def exec_raw_def is_mem_def cfg_some)
    then show ?thesis using False c by (auto simp: Let_def)
  qed
qed

lemma see_write:
  assumes L: "linked s h"
  shows "dom_ok s h p (DWrite k d)"
proof (rule lookup[OF linkedD(1)[OF L], of p k])
  assume "cap_at (m_caps s) (p, k) = None" "see_caps (m_caps s) p k = None"
  then show ?thesis by (simp add: attempt_raw_def)
next
  fix cid c ob pd
  assume c: "cap_at (m_caps s) (p, k) = Some cid" "see_caps (m_caps s) p k = Some (kcap_of (m_caps s) cid c)"
    "m_caps s cid = Some c" "slot_of c = (p, k)" "c_holder c = p" "p \<noteq> monitor_pd"
    "m_objects s (c_obj c) = Some ob" "m_pds s p = Some pd" "taint_of s p = p_taint pd"
    "Write \<in> c_rights c \<or> Call \<in> c_rights c \<Longrightarrow> admits ob (p_taint pd)"
  have mem: "is_memory s cid \<longleftrightarrow> is_mem (cfg s) (c_obj c)"
    using c by (simp add: is_memory_def is_mem_def cfg_some)
  show ?thesis
  proof (cases "Write \<in> c_rights c")
    case False
    then have "attempt_raw s (dom_act s p (DWrite k d)) = None"
      using c by (simp add: attempt_raw_def exec_raw_def)
    then show ?thesis using False c by (simp add: Let_def split: option.split)
  next
    case W: True
    show ?thesis
    proof (cases "is_mem (cfg s) (c_obj c)")
      case True
      let ?ob = "ob\<lparr>o_contents := d\<rparr>"
      have a: "attempt_raw s (dom_act s p (DWrite k d)) = Some (RetUnit, set_obj s (c_obj c) ?ob)"
        using c W True mem by (auto simp: attempt_raw_def exec_raw_def is_mem_def cfg_some)
      have "see (set_obj s (c_obj c) ?ob) h' = (see s h')\<lparr>y_mem := (y_mem (see s h'))(c_obj c := d)\<rparr>" for h'
        unfolding see_set_obj by (rule sys.equality) (simp_all add: obj_field_def fun_eq_iff c(7))
      then show ?thesis
        using a c W True by (simp add: Let_def told_def plain_set_obj[OF linkedD(2)[OF L] c(7)] cfg_set_obj[OF c(7)] see_log)
    next
      case M: False
      show ?thesis
      proof (cases "o_kind ob = Tool \<and> c_badge c \<noteq> None")
        case True
        then obtain b where b: "c_badge c = Some b" "o_kind ob = Tool" by blast
        let ?ob = "ob\<lparr>o_queue := o_queue ob @ [(b, p, d)]\<rparr>"
        have a: "attempt_raw s (dom_act s p (DWrite k d)) = Some (RetUnit, set_obj s (c_obj c) ?ob)"
          using c W M mem b by (simp add: attempt_raw_def exec_raw_def)
        have "see (set_obj s (c_obj c) ?ob) h' = (see s h')\<lparr>y_queue := (y_queue (see s h'))
            (c_obj c := y_queue (see s h') (c_obj c) @ [(b, p, d)])\<rparr>" for h'
          unfolding see_set_obj by (rule sys.equality) (simp_all add: obj_field_def fun_eq_iff c(7))
        then show ?thesis
          using a c W M b by (simp add: Let_def told_def plain_set_obj[OF linkedD(2)[OF L] c(7)] cfg_set_obj[OF c(7)]
              cfg_some(1)[OF c(7)] see_log)
      next
        case False
        then have "attempt_raw s (dom_act s p (DWrite k d)) = None"
          using c W M mem by (auto simp: attempt_raw_def exec_raw_def split: option.split)
        then show ?thesis using False c M by (auto simp: Let_def cfg_some(1)[OF c(7)] split: option.split)
      qed
    qed
  qed
qed

lemma see_call:
  assumes L: "linked s h"
  shows "dom_ok s h p (DCall k d hold)"
proof (rule lookup[OF linkedD(1)[OF L], of p k])
  assume "cap_at (m_caps s) (p, k) = None" "see_caps (m_caps s) p k = None"
  then show ?thesis by (simp add: attempt_raw_def)
next
  fix cid c ob pd
  assume c: "cap_at (m_caps s) (p, k) = Some cid" "see_caps (m_caps s) p k = Some (kcap_of (m_caps s) cid c)"
    "m_caps s cid = Some c" "slot_of c = (p, k)" "c_holder c = p" "p \<noteq> monitor_pd"
    "m_objects s (c_obj c) = Some ob" "m_pds s p = Some pd" "taint_of s p = p_taint pd"
    "Write \<in> c_rights c \<or> Call \<in> c_rights c \<Longrightarrow> admits ob (p_taint pd)"
  let ?a = "attempt_raw s (dom_act s p (DCall k d hold))"
  note kind = cfg_some(1)[OF c(7)]
  have recv: "see (set_obj s x (ob0\<lparr>o_received := o_received ob0 @ [d]\<rparr>)) h' = put x d (see s h')"
    if "m_objects s x = Some ob0" for x ob0 h'
    unfolding see_set_obj put_def by (rule sys.equality) (simp_all add: obj_field_def fun_eq_iff that)
  consider (no) "Call \<notin> c_rights c" | (san) "Call \<in> c_rights c" "o_kind ob = Sanitiser"
    | (tool) b where "Call \<in> c_rights c" "o_kind ob = Tool" "c_badge c = Some b"
    | (other) "Call \<in> c_rights c" "o_kind ob \<noteq> Sanitiser" "o_kind ob \<noteq> Tool \<or> c_badge c = None"
    by (cases "c_badge c") auto
  then show ?thesis
  proof cases
    case no
    then have "?a = None" using c by (simp add: attempt_raw_def exec_raw_def)
    then show ?thesis using no c by (simp add: Let_def)
  next
    case other
    then have "?a = None" using c by (auto simp: attempt_raw_def exec_raw_def split: option.split)
    then show ?thesis using other c kind by (auto simp: Let_def split: option.split)
  next
    case san
    show ?thesis
    proof (cases "sink_of s ob")
      case None
      then have "?a = None" using c san
        by (auto simp: attempt_raw_def exec_raw_def sink_of_def split: option.split if_split_asm)
      then show ?thesis using san c kind None by (simp add: Let_def cfg_some(5)[OF c(7)])
    next
      case (Some z)
      then obtain x ob0 where x: "z = (x, o_filter ob)" "o_sink ob = Some x" "m_objects s x = Some ob0"
        by (auto simp: sink_of_def split: option.split_asm if_split_asm)
      show ?thesis
      proof (cases "o_filter ob d")
        case False
        then have "?a = None" using c san by (simp add: attempt_raw_def exec_raw_def)
        then show ?thesis using san c kind Some x False by (simp add: Let_def cfg_some(5)[OF c(7)])
      next
        case True
        let ?ob = "ob0\<lparr>o_received := o_received ob0 @ [d]\<rparr>"
        have a: "?a = Some (RetStrOpt (Some ''delivered''), set_obj s x ?ob)"
          using c san x True by (simp add: attempt_raw_def exec_raw_def Let_def)
        show ?thesis
          using a c san kind Some x True
          by (simp add: Let_def told_def recv[OF x(3)] plain_set_obj[OF linkedD(2)[OF L] x(3)] cfg_set_obj[OF x(3)]
              cfg_some(5)[OF c(7)] see_log)
      qed
    qed
  next
    case tool
    then have adm: "admits ob (p_taint pd)" using c(10) by blast
    show ?thesis
    proof (cases hold)
      case True
      let ?ob = "ob\<lparr>o_inflight := o_inflight ob @ [(b, p, d)]\<rparr>"
      have a: "?a = Some (RetStrOpt None, set_obj s (c_obj c) ?ob)"
        using c tool True adm by (simp add: attempt_raw_def exec_raw_def Let_def)
      have "see (set_obj s (c_obj c) ?ob) h' = (see s h')\<lparr>y_calls := (y_calls (see s h'))
          (c_obj c := y_calls (see s h') (c_obj c) @ [(b, p, d)])\<rparr>" for h'
        unfolding see_set_obj by (rule sys.equality) (simp_all add: obj_field_def fun_eq_iff c(7))
      then show ?thesis
        using a c tool True kind by (simp add: Let_def told_def plain_set_obj[OF linkedD(2)[OF L] c(7)] cfg_set_obj[OF c(7)] see_log)
    next
      case False
      let ?ob = "ob\<lparr>o_received := o_received ob @ [d]\<rparr>"
      let ?u = "set_obj s (c_obj c) ?ob"
      have a: "?a = Some (RetStrOpt (Some (o_answer ob (o_response ob) (o_received ob @ [d]))), do_taint p (o_label ob) ?u)"
        using c tool False adm by (simp add: attempt_raw_def exec_raw_def Let_def)
      have u: "core_inv ?u" "plain ?u" "cfg ?u = cfg s"
        using reshape_core[OF linkedD(1)[OF L] reshapeI[OF c(7)]] plain_set_obj[OF linkedD(2)[OF L] c(7)] cfg_set_obj[OF c(7)]
        by (simp_all add: shape_def)
      have m: "messages_ok (cfg ?u) (see ?u h')" for h'
        unfolding u(3) recv[OF c(7)] messages_ok_put by (rule messages_ok_log[OF linkedD(6)[OF L]])
      note T = see_taint[OF u(1,2) m, of p "o_label ob"]
      show ?thesis
        using a c tool False kind T
        by (simp add: Let_def told_def u(3) recv[OF c(7)] cfg_some(2,6)[OF c(7)] see_log raise_tell see_field[OF c(7), simplified])
    qed
  qed
qed

lemma see_copy:
  assumes L: "linked s h"
  shows "dom_ok s h p (DCopy k R)"
proof (rule lookup[OF linkedD(1)[OF L], of p k])
  assume "cap_at (m_caps s) (p, k) = None" "see_caps (m_caps s) p k = None"
  then show ?thesis by (simp add: attempt_raw_def)
next
  fix cid c ob pd
  assume c: "cap_at (m_caps s) (p, k) = Some cid" "see_caps (m_caps s) p k = Some (kcap_of (m_caps s) cid c)"
    "m_caps s cid = Some c" "slot_of c = (p, k)" "c_holder c = p" "p \<noteq> monitor_pd"
    "m_objects s (c_obj c) = Some ob" "m_pds s p = Some pd" "taint_of s p = p_taint pd"
  show ?thesis
  proof (cases "R \<noteq> {} \<and> R \<subseteq> c_rights c")
    case False
    then have "attempt_raw s (dom_act s p (DCopy k R)) = None" using c by (auto simp: attempt_raw_def exec_raw_def)
    then show ?thesis using False c by auto
  next
    case True
    let ?t = "issue p (c_obj c) R (c_badge c) cid s"
    have I: "core_inv ?t" "?t = snd (new_cap p (c_obj c) R (c_badge c) cid s)"
      using copy_issue[OF linkedD(1)[OF L] c(3) _ conjunct2[OF True]] c(5,6) by simp_all
    have a: "attempt_raw s (dom_act s p (DCopy k R)) = Some (RetCap (m_next_id s), ?t)"
      using c True I(2) by (simp add: attempt_raw_def exec_raw_def Let_def split_def)
    have wf: "wf_state (snd (new_cap p (c_obj c) R (c_badge c) cid s))" using core_wf[OF I(1)] I(2) by simp
    have "see ?t h' = add_kcap p (derive (p, k) (kcap_of (m_caps s) cid c) R) (see s h')" for h'
      using see_issue[OF linkedD(5)[OF L] wf c(6) _ c(3), of h'] c by (simp add: derive_def kcap_of_def)
    then show ?thesis using a c True plain_issue[OF linkedD(2)[OF L] c(6)] cfg_issue
      by (simp add: told_def see_log)
  qed
qed

lemma see_give:
  assumes L: "linked s h"
  shows "dom_ok s h p (DGive k via q)"
proof (rule lookup[OF linkedD(1)[OF L], of p k])
  assume "cap_at (m_caps s) (p, k) = None" "see_caps (m_caps s) p k = None"
  then show ?thesis by (simp add: attempt_raw_def)
next
  fix cid c ob pd
  assume c: "cap_at (m_caps s) (p, k) = Some cid" "see_caps (m_caps s) p k = Some (kcap_of (m_caps s) cid c)"
    "m_caps s cid = Some c" "slot_of c = (p, k)" "c_holder c = p" "p \<noteq> monitor_pd"
    "m_objects s (c_obj c) = Some ob" "m_pds s p = Some pd" "taint_of s p = p_taint pd"
  show ?thesis
  proof (rule lookup[OF linkedD(1)[OF L], of p via])
    assume "cap_at (m_caps s) (p, via) = None" "see_caps (m_caps s) p via = None"
    then show ?thesis using c by (simp add: attempt_raw_def)
  next
    fix vid v obv pdv
    assume v: "cap_at (m_caps s) (p, via) = Some vid" "see_caps (m_caps s) p via = Some (kcap_of (m_caps s) vid v)"
      "m_caps s vid = Some v" "slot_of v = (p, via)" "c_holder v = p" "p \<noteq> monitor_pd"
      "m_objects s (c_obj v) = Some obv" "m_pds s p = Some pdv" "taint_of s p = p_taint pdv"
    let ?a = "attempt_raw s (dom_act s p (DGive k via q))"
    let ?go = "q \<noteq> monitor_pd \<and> c_rights c \<noteq> {} \<and> Grant \<in> c_rights v \<and> o_kind obv = Tool \<and>
      o_server obv = Some q \<and> admits obv (p_taint pd)"
    have flow: "dom_raw (cfg s) p (DGive k via q) (see s h') = (if ?go
        then tell {p} Done (if refused_quietly (cfg s) (see s h') p q (kcap_of (m_caps s) cid c) then see s h'
          else issue_kcap (cfg s) q (derive (p, k) (kcap_of (m_caps s) cid c) (c_rights c)) (see s h'))
        else tell {p} Refused (see s h'))" for h'
      using c(2,9) v(2) by (simp add: cfg_some[OF v(7)])
    show ?thesis
    proof (cases ?go)
      case False
      then have "?a = None" using c v by (auto simp: attempt_raw_def exec_raw_def split: option.split)
      then show ?thesis using False unfolding flow by (simp only: option.case if_False)
    next
      case go: True
      let ?e = "ensure_pd q s"
      obtain qd where qd: "m_pds ?e q = Some qd" using ensure_pd_live[of q s] by auto
      have tq: "taint_of s q = p_taint qd"
        using fun_cong[OF taint_of_ensure[of q s], of q] qd by (simp add: taint_of_def)
      let ?quiet = "\<not> p_taint pd \<subseteq> p_taint qd \<or> ((Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and> \<not> admits ob (p_taint qd)) \<or>
        \<not> buffer_open_to ob q (c_rights c)"
      let ?i = "issue q (c_obj c) (c_rights c) (c_badge c) cid ?e"
      let ?t = "if Read \<in> c_rights c then do_taint q (o_label ob) ?i else ?i"
      have a: "?a = Some (RetUnit, if ?quiet then ?e else ?t)"
        using c v go qd by (simp add: attempt_raw_def exec_raw_def Let_def split_def issue_def) blast
      have quiet: "refused_quietly (cfg s) (see s h') p q (kcap_of (m_caps s) cid c) \<longleftrightarrow> ?quiet" for h'
      proof -
        have "o_kind ob = Buffer \<Longrightarrow> client (cfg s) (see s h') (c_obj c) q \<longleftrightarrow> q \<in> o_mapped ob - server_set ob"
          using client_mapped[OF linkedD(4)[OF L] c(7)] go by blast
        moreover have "o_server ob \<noteq> Some q \<longleftrightarrow> q \<notin> server_set ob" by (auto simp: server_set_def split: option.split)
        ultimately show ?thesis using c(9) tq
          by (auto simp: refused_quietly_def unsafe_def outbound_def buffer_open_to_def cfg_some[OF c(7)])
      qed
      show ?thesis
      proof (cases ?quiet)
        case True
        have r: "refused_quietly (cfg s) (see s h) p q (kcap_of (m_caps s) cid c)" using True quiet by blast
        have "see ?e (log {p} (told RetUnit) h) = tell {p} Done (see s h)" by (simp add: told_def see_log)
        then show ?thesis
          unfolding a if_P[OF True] flow if_P[OF go] if_P[OF r]
          using plain_ensure[OF linkedD(2)[OF L]] cfg_ensure by simp
      next
        case False
        have e: "core_inv ?e" "plain ?e" "cfg ?e = cfg s" using ensure_pd_core linkedD(1,2)[OF L] plain_ensure cfg_ensure by auto
        have I: "core_inv ?i"
          using transfer_issue_core[OF linkedD(1)[OF L] _ c(3) _ c(7) qd] go c(5,6) False by blast
        have ce: "m_caps ?e cid = Some c" "m_objects ?e (c_obj c) = Some ob" using c by simp_all
        have ok: "sys_ok (cfg ?e) (see ?e h')" for h'
          unfolding e(3) see_ensure by (rule sys_ok_log[OF linkedD(3)[OF L]])
        have q0: "q \<noteq> monitor_pd" using go by blast
        note T = see_issue_taint[OF e(1,2) ok I _ ensure_pd_live ce refl]
        have S: "see ?t h' = issue_kcap (cfg s) q (derive (p, k) (kcap_of (m_caps s) cid c) (c_rights c)) (see s h')" for h'
        proof -
          have "derive (p, k) (kcap_of (m_caps s) cid c) (c_rights c) = \<lparr>k_obj = c_obj c, k_rights = c_rights c,
              k_issued = c_rights c, k_badge = c_badge c, k_line = (if c_holder c = monitor_pd then []
                else (slot_of c, c_issued c) # line_of (m_caps ?e) cid)\<rparr>"
            using c(4-6) by (simp add: derive_def kcap_of_def)
          then show ?thesis using T(1)[OF q0] unfolding e(3) see_ensure by simp
        qed
        have P: "plain ?t" "cfg ?t = cfg s" using T(2,3)[OF q0] unfolding e(3) by blast+
        have r: "\<not> refused_quietly (cfg s) (see s h) p q (kcap_of (m_caps s) cid c)" using False quiet by blast
        have "see ?t (log {p} (told RetUnit) h) = tell {p} Done
            (issue_kcap (cfg s) q (derive (p, k) (kcap_of (m_caps s) cid c) (c_rights c)) (see s h))"
          unfolding S see_log issue_tell by (simp add: told_def)
        then show ?thesis
          unfolding a if_not_P[OF False] flow if_P[OF go] if_not_P[OF r]
          using P by (simp only: option.case prod.case simp_thms)
      qed
    qed
  qed
qed

section \<open>What the monitor and the tools do\<close>

lemma original:
  assumes "core_inv s" "m_objects s x = Some ob"
  obtains orig oc where "m_originals s x = Some orig" "m_caps s orig = Some oc" "c_holder oc = monitor_pd"
  using wf_objD[OF core_wf[OF assms(1)] assms(2)] unfolding wf_obj_def is_original_def by blast

lemma taint_change: "m_pds (change_client x p s) = m_pds s"
  by (simp add: change_client_def Let_def split: option.split)

lemma plain_change: "plain s \<Longrightarrow> plain (change_client x p s)"
proof (cases "m_objects s x")
  case (Some ob)
  assume s: "plain s"
  have "c_badge c = None" if c: "m_caps (change_client x p s) cid = Some c" "c_holder c = monitor_pd" for cid c
  proof -
    obtain d where d: "m_caps s cid = Some d" "c_holder c = c_holder d" "c_badge c = c_badge d"
      using c(1) Some by (auto simp: change_client_def Let_def split: if_split_asm)
    then show ?thesis using c(2) s unfolding plain_def by metis
  qed
  moreover have "monitor_pd \<notin> o_mapped ob' - server_set ob'" if "m_objects (change_client x p s) y = Some ob'" for y ob'
    using that Some s unfolding plain_def by (auto simp: change_client_def Let_def split: if_split_asm)
  ultimately show ?thesis unfolding plain_def by blast
qed (simp add: change_client_def)

lemma cfg_change: "cfg (change_client x p s) = cfg s"
proof (cases "m_objects s x")
  case (Some ob)
  let ?ob = "ob\<lparr>o_mapped := o_mapped ob \<inter> insert p (server_set ob), o_contents := ''''\<rparr>"
  have "cfg (change_client x p s) = cfg (set_obj s x ?ob)"
    by (rule cfg_cong) (simp add: change_client_def Let_def Some)
  then show ?thesis using cfg_set_obj[OF Some, of ?ob] by simp
qed (simp add: change_client_def)

lemma see_grant:
  assumes L: "linked s h"
  shows "sup_ok s h (SGrant p x R)"
proof -
  let ?a = "attempt_raw s (sup_action s (SGrant p x R))"
  let ?bad = "p = monitor_pd \<or> R = {} \<or> Call \<in> R \<or> \<not> is_mem (cfg s) x"
  note flow = sup_raw_grant[of "cfg s" p x R "see s h"]
  show ?thesis
  proof (cases ?bad)
    case True
    then have "?a = None"
      by (cases "m_objects s x") (auto simp: attempt_raw_def exec_raw_def is_mem_def cfg_some split: option.split,
          metis obj_kind.exhaust)
    then show ?thesis unfolding flow using True by simp
  next
    case good: False
    then obtain ob where ob: "m_objects s x = Some ob" by (cases "m_objects s x") (auto simp: is_mem_def)
    obtain orig oc where orig: "m_originals s x = Some orig" "m_caps s orig = Some oc" "c_holder oc = monitor_pd"
      using original[OF linkedD(1)[OF L] ob] .
    let ?take = "o_kind ob = Buffer \<and> (Read \<in> R \<or> Write \<in> R) \<and> p \<notin> server_set ob"
    let ?e = "ensure_pd p s"
    define s1 where "s1 = (if ?take then change_client x p ?e else ?e)"
    have srv: "g_server (cfg s) x \<noteq> Some p \<longleftrightarrow> p \<notin> server_set ob"
      using cfg_some(4)[OF ob] by (auto simp: server_set_def split: option.split)
    have pds: "m_pds s1 = m_pds ?e" by (simp add: s1_def taint_change)
    obtain pd where pd: "m_pds s1 p = Some pd" using ensure_pd_live[of p s] unfolding pds by auto
    have core: "core_inv s1" unfolding s1_def by (rule grant_mid_core[OF linkedD(1)[OF L]])
    have pl: "plain s1" unfolding s1_def using plain_change plain_ensure[OF linkedD(2)[OF L]] by simp
    have cf: "cfg s1 = cfg s" unfolding s1_def by (simp add: cfg_change cfg_ensure)
    have ch: "core_inv (change_client x p ?e)" by (rule change_client_core[OF ensure_pd_core[OF linkedD(1)[OF L]]])
    have S: "see s1 h = grant_from (cfg s) x p R (see s h)"
    proof (cases ?take)
      case True
      have "see (change_client x p ?e) h = take_back (cfg ?e) x p (see ?e h)"
        by (rule see_change_client[OF core_wf[OF ensure_pd_core[OF linkedD(1)[OF L]]] core_wf[OF ch], of ob])
          (simp add: ob)
      moreover have "R \<inter> {Read, Write} \<noteq> {}" using True by blast
      ultimately show ?thesis using True srv cfg_some(1)[OF ob] by (simp add: s1_def grant_from_def cfg_ensure)
    next
      case False
      then have "\<not> (g_kind (cfg s) x = Some Buffer \<and> R \<inter> {Read, Write} \<noteq> {} \<and> g_server (cfg s) x \<noteq> Some p)"
        using srv cfg_some(1)[OF ob] by auto
      then have "grant_from (cfg s) x p R (see s h) = see s h" unfolding grant_from_def by (rule if_not_P)
      moreover have "s1 = ?e" unfolding s1_def by (rule if_not_P[OF False])
      ultimately show ?thesis by simp
    qed
    have taint: "y_taint (see s1 h) p = p_taint pd" using pd by (simp add: taint_of_def)
    have us: "unsafe (cfg s) (grant_from (cfg s) x p R (see s h)) p x R \<longleftrightarrow> Write \<in> R \<and> \<not> admits ob (p_taint pd)"
      using good taint unfolding S[symmetric] unsafe_def outbound_def cfg_some(3)[OF ob] by simp
    let ?i = "issue p x R None orig s1"
    let ?t = "if Read \<in> R then do_taint p (o_label ob) ?i else ?i"
    have "\<not> (o_kind ob = Tool \<or> o_kind ob = Sanitiser \<or> Call \<in> R)"
      using good cfg_some(1)[OF ob] by (auto simp: is_mem_def)
    then have a: "?a = Some (if Write \<in> R \<and> \<not> admits ob (p_taint pd) then (RetDenied, s1) else (RetCap (m_next_id s1), ?t))"
      using good ob orig(1) pd unfolding s1_def
      by (simp add: attempt_raw_def exec_raw_def Let_def split_def issue_def cong: if_cong split del: if_split) (simp only: if_distrib[of Some])
    show ?thesis
    proof (cases "Write \<in> R \<and> \<not> admits ob (p_taint pd)")
      case True
      then show ?thesis unfolding flow us using a good S pl cf by (simp add: answered_def)
    next
      case False
      have "core_inv ?i"
        by (rule grant_issue_core[OF linkedD(1)[OF L] _ ob orig(1) _ s1_def pd]) (use good False in auto)
      moreover obtain ob1 where ob1: "m_objects s1 x = Some ob1" "o_label ob1 = o_label ob"
        using ob by (cases ?take) (simp_all add: s1_def change_client_def Let_def)
      moreover have "m_caps s1 orig = Some oc"
        using ob orig(2,3) by (simp add: s1_def change_client_def Let_def)
      moreover have "sys_ok (cfg s1) (see s1 h)" unfolding S cf by (rule sys_ok_grant_from[OF linkedD(3)[OF L]])
      ultimately have T: "see ?t h = issue_kcap (cfg s1) p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None,
          k_line = []\<rparr> (see s1 h)" "plain ?t" "cfg ?t = cfg s1"
        using see_issue_taint[OF core pl, of h p x R None orig oc ob1 ?t] good pd orig(3) by simp_all
      show ?thesis unfolding flow us if_not_P[OF good] if_not_P[OF False] a
        using T S cf by (simp only: option.case prod.case answered_def sup_request.case simp_thms)
    qed
  qed
qed

lemma badge_mid:
  assumes L: "linked s h" and ob: "m_objects s x = Some ob" and u: "u = use_badge x b (ensure_pd p s)"
  shows "see u h = use_kbadge x b (see s h)" "plain u" "cfg u = cfg s" "taint_of u = taint_of s" "m_caps u = m_caps s"
    "m_pds u p \<noteq> None" "m_next_id u = m_next_id s"
proof -
  have e: "m_objects (ensure_pd p s) x = Some ob" using ob by simp
  have eq: "u = set_obj (ensure_pd p s) x (ob\<lparr>o_badges := insert b (o_badges ob)\<rparr>)"
    using e by (simp add: u use_badge_def)
  show "see u h = use_kbadge x b (see s h)" using see_use_badge[OF e] by (simp add: u)
  show "plain u" unfolding eq by (rule plain_set_obj[OF plain_ensure[OF linkedD(2)[OF L]] e]) simp_all
  show "cfg u = cfg s" unfolding eq using cfg_set_obj[OF e] by (simp add: cfg_ensure)
  show "taint_of u = taint_of s"
    using taint_of_ensure[of p s] taint_of_cong[of u "ensure_pd p s"] by (simp add: eq)
  show "m_caps u = m_caps s" "m_next_id u = m_next_id s" by (simp_all add: eq)
  show "m_pds u p \<noteq> None" using ensure_pd_live[of p s] by (simp add: eq)
qed

lemma badge_free_see: "b \<in> y_badges (see s h) x \<longleftrightarrow> \<not> badge_free s x b"
  by (simp add: badge_free_def obj_field_def split: option.split)

lemma see_mint:
  assumes L: "linked s h"
  shows "sup_ok s h (SMint p x R b)"
proof -
  let ?a = "attempt_raw s (sup_action s (SMint p x R b))"
  let ?bad = "p = monitor_pd \<or> R = {} \<or> b = 0 \<or> g_kind (cfg s) x \<noteq> Some Tool \<or> b \<in> y_badges (see s h) x"
  show ?thesis
  proof (cases ?bad)
    case True
    then have "?a = None" unfolding badge_free_see
      by (cases "m_objects s x") (auto simp: attempt_raw_def exec_raw_def cfg_some split: option.split)
    then show ?thesis using True by simp
  next
    case good: False
    then obtain ob where ob: "m_objects s x = Some ob" by (cases "m_objects s x") auto
    then have kind: "o_kind ob = Tool" using good cfg_some(1)[OF ob] by simp
    obtain orig oc where orig: "m_originals s x = Some orig" "m_caps s orig = Some oc" "c_holder oc = monitor_pd"
      using original[OF linkedD(1)[OF L] ob] .
    define u where "u = use_badge x b (ensure_pd p s)"
    note U = badge_mid[OF L ob u_def]
    obtain pd where pd: "m_pds u p = Some pd" using U(6) by blast
    then have tnt: "taint_of s p = p_taint pd" unfolding U(4)[symmetric] by (simp add: taint_of_def)
    have free: "badge_free s x b" using good badge_free_see by blast
    let ?n = "snd (new_cap p x R (Some b) orig u)"
    let ?t = "if Call \<in> R then do_taint p (o_label ob) ?n else ?n"
    let ?no = "(Write \<in> R \<or> Call \<in> R) \<and> \<not> admits ob (p_taint pd)"
    have a: "?a = Some (if ?no then (RetDenied, u) else (RetCap (m_next_id u), ?t))"
      using good ob orig(1) pd kind free unfolding u_def
      by (simp add: attempt_raw_def exec_raw_def Let_def split_def cong: if_cong split del: if_split) (simp only: if_distrib[of Some])
    have us: "unsafe (cfg s) (see s h) p x R \<longleftrightarrow> ?no"
      using tnt by (simp add: unsafe_def outbound_def cfg_some(3)[OF ob])
    show ?thesis
    proof (cases ?no)
      case True
      then show ?thesis using a good us U(1-3) by (simp add: answered_def)
    next
      case False
      have "o_kind ob \<noteq> Buffer" using kind by simp
      note C = badge_issue_core[OF linkedD(1)[OF L] _ ob this orig(1) free u_def pd, of R]
      have p: "p \<noteq> monitor_pd" using good by blast
      have adm: "Write \<in> R \<or> Call \<in> R \<longrightarrow> admits ob (p_taint pd)" using False by blast
      have cn: "core_inv ?n" using C(2)[OF p adm] .
      have it: "issue p x R (Some b) orig u = ?n"
        by (rule issue_no_map) (use ob kind in \<open>auto simp: u_def use_badge_def\<close>)
      let ?c = "\<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = Some b, k_line = []\<rparr>"
      have S: "see ?n h = add_kcap p ?c (see u h)"
        using see_new_cap[OF core_wf[OF C(1)[OF p adm]] core_wf[OF cn] p U(6), of oc h] orig(2,3) U(5) by simp
      have P: "plain ?n" "cfg ?n = cfg s"
        using plain_issue[OF U(2) p, of x R "Some b" orig] cfg_issue[of p x R "Some b" orig u] U(3) unfolding it by simp_all
      have "sys_ok (cfg s) (see u h)" unfolding U(1) using linkedD(3)[OF L] by simp
      then have m: "messages_ok (cfg ?n) (see ?n h)" unfolding S P(2) by (rule messages_ok_add)
      note T = see_taint[OF cn P(1) m, of p "o_label ob"]
      have "see ?t h = mint_kcap (cfg s) p ?c (use_kbadge x b (see s h))"
        unfolding mint_kcap_def U(1)[symmetric] S[symmetric] using T(1) P(2) cfg_some(2)[OF ob] by simp
      moreover have "plain ?t" "cfg ?t = cfg s" using T(2,3) P by simp_all
      ultimately show ?thesis using a good us False by (simp add: answered_def)
    qed
  qed
qed

lemma see_declassify:
  assumes L: "linked s h"
  shows "sup_ok s h (SDeclassify p x b)"
proof -
  let ?a = "attempt_raw s (sup_action s (SDeclassify p x b))"
  let ?bad = "p = monitor_pd \<or> b = 0 \<or> g_kind (cfg s) x \<noteq> Some Sanitiser \<or> b \<in> y_badges (see s h) x"
  show ?thesis
  proof (cases ?bad)
    case True
    then have "?a = None" unfolding badge_free_see
      by (cases "m_objects s x") (auto simp: attempt_raw_def exec_raw_def cfg_some split: option.split)
    then show ?thesis using True by simp
  next
    case good: False
    then obtain ob where ob: "m_objects s x = Some ob" by (cases "m_objects s x") auto
    then have kind: "o_kind ob = Sanitiser" using good cfg_some(1)[OF ob] by simp
    obtain orig oc where orig: "m_originals s x = Some orig" "m_caps s orig = Some oc" "c_holder oc = monitor_pd"
      using original[OF linkedD(1)[OF L] ob] .
    define u where "u = use_badge x b (ensure_pd p s)"
    note U = badge_mid[OF L ob u_def]
    obtain pd where pd: "m_pds u p = Some pd" using U(6) by blast
    have free: "badge_free s x b" using good badge_free_see by blast
    have p: "p \<noteq> monitor_pd" using good by blast
    let ?t = "snd (new_cap p x {Call} (Some b) orig u)"
    have a: "?a = Some (RetCap (m_next_id u), ?t)"
      using good ob orig(1) kind free unfolding u_def
      by (simp add: attempt_raw_def exec_raw_def Let_def split_def)
    have "o_kind ob \<noteq> Buffer" using kind by simp
    note C = badge_issue_core[OF linkedD(1)[OF L] p ob this orig(1) free u_def pd, of "{Call}"]
    have "o_clearance ob = None" using wf_objD[OF linkedD(5)[OF L] ob] kind by (simp add: wf_obj_def)
    then have "admits ob (p_taint pd)" using kind by (simp add: admits_def eff_clearance_def)
    then have ct: "core_inv ?t" using C(2) by blast
    have it: "issue p x {Call} (Some b) orig u = ?t"
      by (rule issue_no_map) simp
    have "see ?t h = add_kcap p \<lparr>k_obj = x, k_rights = {Call}, k_issued = {Call}, k_badge = Some b, k_line = []\<rparr> (see u h)"
      using see_new_cap[OF core_wf[OF C(1)] core_wf[OF ct] p U(6), of oc h] orig(2,3) U(5) \<open>admits ob (p_taint pd)\<close> by simp
    moreover have "plain ?t" "cfg ?t = cfg s"
      using plain_issue[OF U(2) p, of x "{Call}" "Some b" orig] cfg_issue[of p x "{Call}" "Some b" orig u] U(3) unfolding it by simp_all
    ultimately show ?thesis using a good U(1) by (simp add: answered_def)
  qed
qed

lemma slot_lookup:
  assumes "core_inv s"
  obtains (empty) "cap_at (m_caps s) k = None" "kcap_at (see s h) k = None"
  | (cap) cid c where "cap_at (m_caps s) k = Some cid" "kcap_at (see s h) k = Some (kcap_of (m_caps s) cid c)"
      "m_caps s cid = Some c" "slot_of c = k" "c_holder c \<noteq> monitor_pd"
proof (cases "cap_at (m_caps s) k")
  case None
  then show ?thesis using empty kcap_at_see[OF core_wf[OF assms]] by simp
next
  case (Some cid)
  obtain c where c: "m_caps s cid = Some c" "slot_of c = k" "c_holder c \<noteq> monitor_pd"
    using cap_at_SomeD[OF core_wf[OF assms] Some] by blast
  then show ?thesis using cap[OF Some _ c] kcap_at_see[OF core_wf[OF assms]] Some by simp
qed

lemma sup_revoke:
  assumes L: "linked s h"
  shows "sup_ok s h (SRevoke k)"
proof (rule slot_lookup[OF linkedD(1)[OF L], of k h])
  assume "cap_at (m_caps s) k = None" "kcap_at (see s h) k = None"
  then show ?thesis by (simp add: attempt_raw_def)
next
  fix cid c assume c: "cap_at (m_caps s) k = Some cid" "kcap_at (see s h) k = Some (kcap_of (m_caps s) cid c)"
    "m_caps s cid = Some c" "slot_of c = k" "c_holder c \<noteq> monitor_pd"
  have "attempt_raw s (sup_action s (SRevoke k)) = Some (RetUnit, revoke_tree cid s)"
    using c by (simp add: attempt_raw_def exec_raw_def)
  then show ?thesis using see_revoke[OF linkedD(1,2,6)[OF L] c(3,5)] c(2,4) by (simp add: answered_def)
qed

lemma sup_narrow:
  assumes L: "linked s h"
  shows "sup_ok s h (SNarrow k R)"
proof (rule slot_lookup[OF linkedD(1)[OF L], of k h])
  assume "cap_at (m_caps s) k = None" "kcap_at (see s h) k = None"
  then show ?thesis by (simp add: attempt_raw_def)
next
  fix cid c assume c: "cap_at (m_caps s) k = Some cid" "kcap_at (see s h) k = Some (kcap_of (m_caps s) cid c)"
    "m_caps s cid = Some c" "slot_of c = k" "c_holder c \<noteq> monitor_pd"
  show ?thesis
  proof (cases "R \<subseteq> c_issued c")
    case True
    then have "attempt_raw s (sup_action s (SNarrow k R)) = Some (RetCap cid, narrow_cap c R s)"
      using c by (simp add: attempt_raw_def exec_raw_def)
    then show ?thesis using see_narrow[OF linkedD(1,2,6)[OF L] c(3,5) True] c(2,4) True by (simp add: answered_def)
  next
    case False
    then have "attempt_raw s (sup_action s (SNarrow k R)) = None" using c by (simp add: attempt_raw_def exec_raw_def)
    then show ?thesis using c(2) False by simp
  qed
qed

lemma taint_live: "p \<noteq> monitor_pd \<Longrightarrow> \<exists>pd. m_pds (do_taint p l s) p = Some pd"
  using ensure_pd_live[of p s] by (auto simp: do_taint_def Let_def taint_cuts_pds split: option.split)

lemma sup_taint:
  assumes L: "linked s h"
  shows "sup_ok s h (STaint p l)"
proof (cases "p = monitor_pd")
  case True
  then show ?thesis by (simp add: attempt_raw_def exec_raw_def raise_def)
next
  case False
  have "attempt_raw s (sup_action s (STaint p l)) = None \<or>
      (\<exists>v. attempt_raw s (sup_action s (STaint p l)) = Some (v, do_taint p l s))"
    using False by (simp add: attempt_raw_def exec_raw_def Let_def split: option.split)
  moreover have "m_pds (do_taint p l s) p \<noteq> None"
    using taint_live[OF False, of l s] by blast
  ultimately have "\<exists>v. attempt_raw s (sup_action s (STaint p l)) = Some (v, do_taint p l s)"
    using False by (auto simp: attempt_raw_def exec_raw_def Let_def)
  then show ?thesis using see_taint[OF linkedD(1,2,6)[OF L], of p l] by (auto simp: answered_def)
qed

lemma sup_serve: "linked s h \<Longrightarrow> sup_ok s h (SServe x)"
proof (cases "m_objects s x")
  case None
  then show ?thesis by (simp add: attempt_raw_def exec_raw_def)
    (rule sys.equality, simp_all add: obj_field_def fun_eq_iff)
next
  case (Some ob)
  assume L: "linked s h"
  let ?ob = "ob\<lparr>o_received := o_received ob @ map (\<lambda>(_, _, d). d) (o_queue ob), o_queue := []\<rparr>"
  have a: "attempt_raw s (sup_action s (SServe x)) = Some (RetNat (length (o_queue ob)), set_obj s x ?ob)"
    using Some by (simp add: attempt_raw_def exec_raw_def Let_def)
  have d: "(\<lambda>(_, _, d). d) = snd \<circ> snd" by (simp add: fun_eq_iff)
  have "see (set_obj s x ?ob) h = sup_raw (cfg s) (SServe x) (see s h)"
    unfolding see_set_obj d by (rule sys.equality) (simp_all add: obj_field_def fun_eq_iff Some)
  then show ?thesis using a plain_set_obj[OF linkedD(2)[OF L] Some, of ?ob] cfg_set_obj[OF Some, of ?ob]
    by (simp add: answered_def)
qed

lemma raise_next [simp]: "y_next (raise g p l s) = y_next s"
  by (simp add: raise_def)

lemma see_reply_taints:
  assumes "core_inv t" "plain t" "sys_ok (cfg t) (see t h)" "\<And>a. a \<in> set calls \<Longrightarrow> 1 < y_next (see t h) (fst (snd a))"
  shows "see (reply_taints l calls t) h = fold (\<lambda>p. raise (cfg t) p l) (map (fst \<circ> snd) calls) (see t h) \<and>
    plain (reply_taints l calls t) \<and> cfg (reply_taints l calls t) = cfg t"
  using assms
proof (induction calls arbitrary: t)
  case Nil
  then show ?case by (simp add: reply_taints_def)
next
  case (Cons a calls)
  obtain b p d where a: "a = (b, p, d)" by (cases a)
  have "1 < y_next (see t h) p" using Cons.prems(4)[of a] a by simp
  then have live: "m_pds t p \<noteq> None" by (auto simp: next_slot_def split: if_split_asm option.split_asm)
  note m = sys_okD(2)[OF Cons.prems(3)]
  let ?t = "do_taint p l t"
  note T = see_taint[OF Cons.prems(1,2) m, of p l]
  have "sys_ok (cfg ?t) (see ?t h)" unfolding T(1,3) by (rule sys_ok_raise[OF Cons.prems(3)])
  moreover have "1 < y_next (see ?t h) (fst (snd e))" if "e \<in> set calls" for e
    unfolding T(1) raise_next using Cons.prems(4)[of e] that by simp
  ultimately have IH: "see (reply_taints l calls ?t) h = fold (\<lambda>p. raise (cfg ?t) p l) (map (fst \<circ> snd) calls) (see ?t h) \<and>
      plain (reply_taints l calls ?t) \<and> cfg (reply_taints l calls ?t) = cfg ?t"
    using Cons.IH[OF do_taint_core[OF Cons.prems(1)] T(2)] by blast
  have "reply_taints l (a # calls) t = reply_taints l calls ?t" using live by (simp add: reply_taints_def a)
  then show ?case using IH T(1,3) a by (simp add: comp_def)
qed

lemma sup_reply: "linked s h \<Longrightarrow> sup_ok s h (SReply x)"
proof (cases "m_objects s x")
  case None
  then show ?thesis by (simp add: attempt_raw_def exec_raw_def Let_def tell_def)
    (rule sys.equality, simp_all add: obj_field_def fun_eq_iff)
next
  case (Some ob)
  assume L: "linked s h"
  let ?ob = "ob\<lparr>o_received := o_received ob @ map (\<lambda>(_, _, d). d) (o_inflight ob), o_inflight := []\<rparr>"
  let ?u = "set_obj s x ?ob"
  let ?h = "log ((fst \<circ> snd) ` set (o_inflight ob)) (Data [reply_of ob]) h"
  have a: "attempt_raw s (sup_action s (SReply x)) = Some (RetNat (length (o_inflight ob)), reply_taints (o_label ob) (o_inflight ob) ?u)"
    using Some by (simp add: attempt_raw_def exec_raw_def Let_def reply_taints_def)
  have d: "(\<lambda>(_, _, d). d) = snd \<circ> snd" by (simp add: fun_eq_iff)
  let ?v = "(see s h)\<lparr>y_recv := (y_recv (see s h))(x := y_recv (see s h) x @ map (snd \<circ> snd) (y_calls (see s h) x)),
      y_calls := (y_calls (see s h))(x := [])\<rparr>"
  have u: "see ?u h = ?v"
    unfolding see_set_obj d by (rule sys.equality) (simp_all add: obj_field_def fun_eq_iff Some)
  have S: "see ?u ?h = tell ((fst \<circ> snd) ` set (o_inflight ob)) (Data [reply_of ob]) ?v" unfolding see_log u ..
  have c: "core_inv ?u" "plain ?u" "cfg ?u = cfg s"
    using reshape_core[OF linkedD(1)[OF L] reshapeI[OF Some]] plain_set_obj[OF linkedD(2)[OF L] Some] cfg_set_obj[OF Some]
    by (simp_all add: shape_def)
  have "sys_ok (cfg s) ?v" by (rule sys_ok_cong[OF linkedD(3)[OF L]]) (auto split: if_split_asm)
  then have ok: "sys_ok (cfg ?u) (see ?u ?h)" unfolding S c(3) by simp
  have "1 < y_next (see ?u ?h) (fst (snd a))" if "a \<in> set (o_inflight ob)" for a
  proof -
    obtain b p e where a: "a = (b, p, e)" by (cases a)
    then have "(b, p, e) \<in> set (y_calls (see s h) x)" using that see_field(6)[OF Some, of h] by simp
    then have "1 < y_next (see s h) p" using linkedD(6)[OF L] unfolding messages_ok_def by blast
    then show ?thesis unfolding S by (simp add: a tell_def)
  qed
  note T = see_reply_taints[OF c(1,2) ok this, where l = "o_label ob"]
  have "sup_raw (cfg s) (SReply x) (see s h) = fold (\<lambda>p. raise (cfg s) p (o_label ob)) (map (fst \<circ> snd) (o_inflight ob)) (see ?u ?h)"
    unfolding S using see_field[OF Some, of h] cfg_some(2,6)[OF Some] by (simp add: Let_def reply_of_def)
  moreover have "answered s (SReply x) h = ?h" by (simp add: answered_def obj_field_def Some)
  ultimately show ?thesis using a T c(3) by simp
qed

section \<open>The bridge\<close>

lemma see_sup: "linked s h \<Longrightarrow> sup_ok s h r"
  using see_grant see_mint see_declassify sup_narrow sup_revoke sup_taint sup_serve sup_reply
  by (cases r) (simp_all only:)

lemma see_dom:
  assumes "linked s h" "a \<noteq> DIdle"
  shows "dom_ok s h p a"
  using assms see_read see_write see_call see_copy see_give by (cases a) (simp_all only: simp_thms)

text \<open>Then both sides take away the same endpoints.\<close>

lemma leave_see:
  assumes L: "linked s h" and a: "attempt_raw s a = Some (v, t)"
    and t: "see t h' = u" "plain t" "cfg t = cfg s" and ok: "sys_ok (cfg s) u"
  shows "see (leave_servers s t) h' = leave (cfg s) (see s h) u \<and> plain (leave_servers s t) \<and>
    cfg (leave_servers s t) = cfg s"
proof -
  have "messages_ok (cfg t) (see t h')" using sys_okD(2)[OF ok] t(1,3) by simp
  note S = see_leave[OF linkedD(4)[OF L] attempt_raw_core[OF linkedD(1)[OF L] a] t(2) this t(3)]
  show ?thesis using S(1)[of h] S(2,3) t(1) by simp
qed

lemma rstep_see:
  assumes L: "linked s h"
  shows "see_run (rstep prog e (s, h)) = ystep (cfg s) prog e (see s h)" (is ?see)
    and "plain (fst (rstep prog e (s, h)))" (is ?plain)
    and "cfg (fst (rstep prog e (s, h))) = cfg s" (is ?cfg)
proof -
  note ok = linkedD(3)[OF L]
  have "?see \<and> ?plain \<and> ?cfg"
  proof (cases e)
    case (Ask r)
    note raw = see_sup[OF L, of r]
    show ?thesis
    proof (cases "attempt_raw s (sup_action s r)")
      case None
      then have "sup_step (cfg s) r (see s h) = see s h" using raw leave_idle[OF ok refl] by (simp add: sup_step_def)
      then show ?thesis using Ask None linkedD(2)[OF L] by (simp add: attempt_via)
    next
      case (Some vt)
      obtain v t where vt: "vt = (v, t)" by (cases vt)
      have "see t (answered s r h) = sup_raw (cfg s) r (see s h)" "plain t" "cfg t = cfg s"
        using raw unfolding Some vt by simp_all
      from leave_see[OF L Some[unfolded vt] this sys_ok_sup_raw[OF ok open_cfg[OF linkedD(5)[OF L]]]]
      show ?thesis using Ask Some vt by (simp add: attempt_via sup_step_def)
    qed
  next
    case (Go p)
    define a where "a = prog p (h p) (taint_of s p) (see_caps (m_caps s) p)"
    have y: "ystep (cfg s) prog (Go p) (see s h) = dom_step (cfg s) p a (see s h)" by (simp add: a_def)
    show ?thesis
    proof (cases "a = DIdle")
      case True
      have "dom_step (cfg s) p a (see s h) = see s h" using True leave_idle[OF ok refl] by (simp add: dom_step_def)
      then show ?thesis unfolding Go y using linkedD(2)[OF L] True a_def by simp
    next
      case False
      have r: "rstep prog (Go p) (s, h) = (case attempt s (dom_act s p a) of
          None \<Rightarrow> (s, log {p} Refused h) | Some (v, s') \<Rightarrow> (s', log {p} (told v) h))"
        using False by (simp add: a_def Let_def)
      note raw = see_dom[OF L False, of p]
      show ?thesis
      proof (cases "attempt_raw s (dom_act s p a)")
        case None
        have "leave (cfg s) (see s h) (tell {p} Refused (see s h)) = tell {p} Refused (see s h)"
          by (rule leave_idle) (simp add: ok, simp add: tell_def)
        then have "dom_step (cfg s) p a (see s h) = tell {p} Refused (see s h)" using raw None by (simp add: dom_step_def)
        then show ?thesis unfolding Go r y using None linkedD(2)[OF L] by (simp add: attempt_via see_log)
      next
        case (Some vt)
        obtain v t where vt: "vt = (v, t)" by (cases vt)
        have "see t (log {p} (told v) h) = dom_raw (cfg s) p a (see s h)" "plain t" "cfg t = cfg s"
          using raw unfolding Some vt by simp_all
        from leave_see[OF L Some[unfolded vt] this sys_ok_dom_raw[OF ok]]
        show ?thesis unfolding Go r y using Some vt by (simp add: attempt_via dom_step_def)
      qed
    qed
  qed
  then show ?see ?plain ?cfg by blast+
qed

lemma rstep_linked:
  assumes L: "linked s h"
  shows "linked (fst (rstep prog e (s, h))) (snd (rstep prog e (s, h)))"
  unfolding linked_def
proof (intro conjI)
  show "core_inv (fst (rstep prog e (s, h)))"
    using steps_core[OF rstep_steps[of "(s, h)" prog e]] linkedD(1)[OF L] by simp
  show "plain (fst (rstep prog e (s, h)))" by (rule rstep_see(2)[OF L])
  show "sys_ok (cfg (fst (rstep prog e (s, h)))) (see_run (rstep prog e (s, h)))"
    unfolding rstep_see(1,3)[OF L] by (rule sys_ok_step[OF open_cfg[OF linkedD(5)[OF L]] linkedD(3)[OF L]])
qed

definition rrun :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> monitored \<Rightarrow> monitored" where
  "rrun prog es m \<equiv> fold (rstep prog) es m"

lemma rrun_steps: "steps (fst m) (fst (rrun prog es m))"
  unfolding rrun_def
proof (induction es arbitrary: m)
  case (Cons e es)
  show ?case using rtranclp_trans[OF rstep_steps Cons.IH] by simp
qed simp

text \<open>Every run of the reference semantics is a run of the flow system.\<close>

theorem rrun_see:
  assumes "linked (fst m) (snd m)"
  shows "see_run (rrun prog es m) = yrun (cfg (fst m)) prog es (see_run m)"
    and "cfg (fst (rrun prog es m)) = cfg (fst m)"
    and "linked (fst (rrun prog es m)) (snd (rrun prog es m))"
proof -
  have "see_run (rrun prog es m) = yrun (cfg (fst m)) prog es (see_run m) \<and>
      cfg (fst (rrun prog es m)) = cfg (fst m) \<and> linked (fst (rrun prog es m)) (snd (rrun prog es m))"
    using assms
  proof (induction es arbitrary: m)
    case Nil
    then show ?case by (simp add: rrun_def yrun_def)
  next
    case (Cons e es)
    obtain s h where m: "m = (s, h)" by (cases m)
    have L: "linked s h" using Cons.prems m by simp
    note IH = Cons.IH[OF rstep_linked[OF L, of prog e]]
    have "rrun prog (e # es) m = rrun prog es (rstep prog e (s, h))" by (simp add: rrun_def m)
    moreover have "yrun g prog (e # es) y = yrun g prog es (ystep g prog e y)" for g y by (simp add: yrun_def)
    ultimately show ?case using IH rstep_see(1,3)[OF L, of prog e] by (simp add: m)
  qed
  then show "see_run (rrun prog es m) = yrun (cfg (fst m)) prog es (see_run m)"
    "cfg (fst (rrun prog es m)) = cfg (fst m)" "linked (fst (rrun prog es m)) (snd (rrun prog es m))" by blast+
qed

section \<open>The state after boot\<close>

text \<open>Nobody has been given anything yet, so an observer sees memory and tools alone.\<close>

definition fresh :: "monitor_state \<Rightarrow> bool" where
  "fresh s \<equiv> (\<forall>cid c. m_caps s cid = Some c \<longrightarrow> c_holder c = monitor_pd \<and> c_badge c = None) \<and>
    (\<forall>p pd. m_pds s p = Some pd \<longrightarrow> p_taint pd = {} \<and> (p \<noteq> monitor_pd \<longrightarrow> p_slots pd = 0)) \<and>
    (\<forall>x ob. m_objects s x = Some ob \<longrightarrow> o_received ob = [] \<and> o_badges ob = {} \<and> o_queue ob = [] \<and>
      o_inflight ob = [] \<and> o_mapped ob \<subseteq> server_set ob)"

lemma see_fresh:
  assumes "fresh s"
  shows "see s (\<lambda>_. []) = yboot (obj_field s '''' o_contents) (obj_field s '''' o_response)" "plain s"
proof -
  have "cap_at (m_caps s) (p, k) = None" for p k
    using assms unfolding cap_at_def at_slot_def fresh_def slot_of_def by auto
  moreover have "taint_of s p = {}" for p using assms by (simp add: fresh_def taint_of_def split: option.split)
  moreover have "p \<noteq> monitor_pd \<Longrightarrow> next_slot s p = 1" for p
    using assms by (simp add: fresh_def next_slot_def split: option.split)
  moreover have "obj_field s [] o_received x = []" "obj_field s {} o_badges x = {}"
    "obj_field s [] o_queue x = []" "obj_field s [] o_inflight x = []" for x
    using assms by (simp_all add: fresh_def obj_field_def split: option.split)
  ultimately show "see s (\<lambda>_. []) = yboot (obj_field s '''' o_contents) (obj_field s '''' o_response)"
    by (intro sys.equality ext) (simp_all add: yboot_def see_caps_def)
  show "plain s" using assms unfolding fresh_def plain_def by blast
qed

lemma booted_blank:
  assumes "booted s"
  shows "(\<forall>cid c. m_caps s cid = Some c \<longrightarrow> c_holder c = monitor_pd \<and> c_badge c = None) \<and>
    (\<forall>p pd. m_pds s p = Some pd \<longrightarrow> p_taint pd = {} \<and> (p \<noteq> monitor_pd \<longrightarrow> p_slots pd = 0)) \<and>
    (\<forall>x ob. m_objects s x = Some ob \<longrightarrow> o_received ob = [] \<and> o_queue ob = [] \<and> o_inflight ob = [] \<and>
      o_mapped ob \<subseteq> server_set ob)" (is "?C s \<and> ?P s \<and> ?O s")
  using assms
proof (induction rule: booted.induct)
  case booted_init
  then show ?case by (simp add: init_state_def)
next
  case (booted_add s ob s')
  let ?s1 = "case o_server ob of Some srv \<Rightarrow> ensure_pd srv s | None \<Rightarrow> s"
  have same: "m_caps ?s1 = m_caps s" "m_objects ?s1 = m_objects s" by (simp_all split: option.split)
  have P1: "?P ?s1" using booted_add.IH by (auto simp: ensure_pd_def split: option.split if_split_asm)
  have "?C s'"
  proof (intro allI impI)
    fix cid c assume c: "m_caps s' cid = Some c"
    have "m_caps s cid = Some c \<or> c_holder c = monitor_pd \<and> c_badge c = None"
      using c booted_add.hyps(2) same(1)
      by (auto simp: add_object_def Let_def use_slot_def split: if_split_asm option.split_asm)
    then show "c_holder c = monitor_pd \<and> c_badge c = None" using booted_add.IH by blast
  qed
  moreover have "?P s'"
  proof (intro allI impI)
    fix p pd assume pd: "m_pds s' p = Some pd"
    have "m_pds ?s1 p = Some pd \<or> p = monitor_pd \<and> (\<exists>pd0. m_pds ?s1 p = Some pd0 \<and> p_taint pd = p_taint pd0)"
      using pd booted_add.hyps(2)
      by (auto simp: add_object_def Let_def use_slot_def split: if_split_asm option.split_asm)
    then show "p_taint pd = {} \<and> (p \<noteq> monitor_pd \<longrightarrow> p_slots pd = 0)" using P1 by metis
  qed
  moreover have "?O s'"
  proof (intro allI impI)
    fix x ob' assume x: "m_objects s' x = Some ob'"
    have "m_objects s x = Some ob' \<or> o_received ob' = [] \<and> o_queue ob' = [] \<and> o_inflight ob' = [] \<and>
        o_mapped ob' \<subseteq> server_set ob'"
      using x booted_add.hyps(2) same(2)
      by (auto simp: add_object_def Let_def use_slot_def server_set_def split: if_split_asm option.split_asm)
    then show "o_received ob' = [] \<and> o_queue ob' = [] \<and> o_inflight ob' = [] \<and> o_mapped ob' \<subseteq> server_set ob'"
      using booted_add.IH by blast
  qed
  ultimately show ?case by blast
qed

definition unused_badges :: "monitor_state \<Rightarrow> bool" where
  "unused_badges s \<equiv> \<forall>x ob. m_objects s x = Some ob \<longrightarrow> o_badges ob = {}"

lemma booted_linked:
  assumes "booted s" "unused_badges s"
  shows "linked s (\<lambda>_. [])" "see s (\<lambda>_. []) = yboot (obj_field s '''' o_contents) (obj_field s '''' o_response)"
proof -
  have f: "fresh s" using booted_blank[OF assms(1)] assms(2) unfolding fresh_def unused_badges_def by blast
  show see: "see s (\<lambda>_. []) = yboot (obj_field s '''' o_contents) (obj_field s '''' o_response)"
    by (rule see_fresh(1)[OF f])
  show "linked s (\<lambda>_. [])"
    unfolding linked_def see using booted_core[OF assms(1)] see_fresh(2)[OF f] sys_ok_boot by blast
qed

end
