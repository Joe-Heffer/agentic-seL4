(*
 * The invariant that THM-01 to THM-07 carry through every step, and what cleaning
 * up after a lost right does to it.
 *)

theory Agentic_Core_Invariant
  imports Agentic_Semantics Agentic_Invariants
begin

section \<open>The invariant that is carried through every step\<close>

definition inv_buffer_mapped :: "monitor_state \<Rightarrow> bool" where
  "inv_buffer_mapped s \<equiv>
    \<forall>oid ob p.
      m_objects s oid = Some ob \<and> o_kind ob = Buffer \<and> p \<in> o_mapped ob \<and>
      p \<noteq> monitor_pd \<and> p \<notin> server_set ob \<longrightarrow> has_rw_cap s p oid"

definition inv_holder_mapped :: "monitor_state \<Rightarrow> bool" where
  "inv_holder_mapped s \<equiv>
    \<forall>oid ob p.
      m_objects s oid = Some ob \<and> o_kind ob = Buffer \<and> has_rw_cap s p oid \<and>
      p \<noteq> monitor_pd \<longrightarrow> p \<in> o_mapped ob"

definition inv_single_client :: "monitor_state \<Rightarrow> bool" where
  "inv_single_client s \<equiv>
    \<forall>oid ob p q.
      m_objects s oid = Some ob \<and> o_kind ob = Buffer \<and>
      {p, q} \<subseteq> o_mapped ob - server_set ob \<longrightarrow> p = q"

definition base_inv :: "monitor_state \<Rightarrow> bool" where
  "base_inv s \<equiv>
    wf_state s \<and> inv_cdt_revocable s \<and> inv_badge_unique s \<and> inv_rights_derived s \<and>
    inv_buffer_mapped s \<and> inv_holder_mapped s \<and> inv_single_client s"

definition core_inv :: "monitor_state \<Rightarrow> bool" where
  "core_inv s \<equiv> base_inv s \<and> inv_flow_admissible s"

section \<open>Well-formedness in parts\<close>

definition wf_cap :: "monitor_state \<Rightarrow> cap_id \<Rightarrow> cap \<Rightarrow> bool" where
  "wf_cap s cid c \<equiv>
    c_id c = cid \<and> cid < m_next_id s \<and>
    (\<exists>ob. m_objects s (c_obj c) = Some ob \<and> set_option (c_badge c) \<subseteq> o_badges ob) \<and>
    m_pds s (c_holder c) \<noteq> None \<and>
    (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
    c_slot c < next_slot s (c_holder c) \<and>
    (\<forall>cid' c'. m_caps s cid' = Some c' \<and> c_holder c' = c_holder c \<and> c_slot c' = c_slot c \<longrightarrow>
      cid' = cid) \<and>
    (\<forall>pid. c_parent c = Some pid \<longrightarrow> pid < cid \<and>
      (\<exists>p. m_caps s pid = Some p \<and> c_obj p = c_obj c \<and>
        (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))"

definition is_original :: "obj_id \<Rightarrow> cap \<Rightarrow> bool" where
  "is_original oid c \<equiv>
    c_holder c = monitor_pd \<and> c_obj c = oid \<and> c_parent c = None \<and>
    c_rights c = all_rights \<and> c_issued c = all_rights \<and> c_badge c = None"

definition wf_obj :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> obj_state \<Rightarrow> bool" where
  "wf_obj s oid ob \<equiv>
    o_name ob = oid \<and>
    (\<exists>orig oc. m_originals s oid = Some orig \<and> m_caps s orig = Some oc \<and> is_original oid oc) \<and>
    (o_kind ob = Sanitiser \<longrightarrow> o_clearance ob = None) \<and>
    (\<forall>srv. o_server ob = Some srv \<longrightarrow> m_pds s srv \<noteq> None)"

lemma wf_state_parts:
  "wf_state s \<longleftrightarrow>
    m_pds s monitor_pd \<noteq> None \<and> (\<forall>pn p. m_pds s pn = Some p \<longrightarrow> p_name p = pn \<and> p_running p) \<and>
    1 \<le> m_next_id s \<and> (\<forall>cid c. m_caps s cid = Some c \<longrightarrow> wf_cap s cid c) \<and>
    (\<forall>oid ob. m_objects s oid = Some ob \<longrightarrow> wf_obj s oid ob) \<and>
    (\<forall>oid orig. m_originals s oid = Some orig \<longrightarrow> m_objects s oid \<noteq> None)"
  unfolding wf_state_def wf_cap_def wf_obj_def is_original_def by (rule refl)

lemma wf_capD: "wf_state s \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow> wf_cap s cid c"
  and wf_objD: "wf_state s \<Longrightarrow> m_objects s oid = Some ob \<Longrightarrow> wf_obj s oid ob"
  by (simp_all add: wf_state_parts)

lemma cap_id: "wf_state s \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow> c_id c = cid"
  and cap_bound: "wf_state s \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow> cid < m_next_id s"
  by (auto dest!: wf_capD simp: wf_cap_def)

lemma cap_fresh: "wf_state s \<Longrightarrow> m_caps s (m_next_id s) = None"
  using cap_bound by (cases "m_caps s (m_next_id s)") blast+

lemma cap_object:
  assumes "wf_state s" "m_caps s cid = Some c"
  obtains ob where "m_objects s (c_obj c) = Some ob" "set_option (c_badge c) \<subseteq> o_badges ob"
  using wf_capD[OF assms] unfolding wf_cap_def by blast

lemma cap_parent:
  assumes "wf_state s" "m_caps s cid = Some c" "c_parent c = Some pid"
  obtains p where "pid < cid" "m_caps s pid = Some p" "c_obj p = c_obj c"
    "c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p"
  using wf_capD[OF assms(1,2)] assms(3) unfolding wf_cap_def by blast

lemma cap_monitor:
  "wf_state s \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow> c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None"
  by (auto dest!: wf_capD simp: wf_cap_def)

section \<open>Live capabilities\<close>

definition bounded :: "monitor_state \<Rightarrow> bool" where
  "bounded s \<equiv> \<forall>cid c. m_caps s cid = Some c \<longrightarrow> cid < m_next_id s"

lemma wf_bounded: "wf_state s \<Longrightarrow> bounded s"
  unfolding bounded_def using cap_bound by blast

lemma set_live_caps: "bounded s \<Longrightarrow> c \<in> set (live_caps s) \<longleftrightarrow> (\<exists>cid. m_caps s cid = Some c)"
  unfolding live_caps_def bounded_def by (force simp: List.map_filter_def)

lemma has_rw_cap_iff:
  "bounded s \<Longrightarrow> has_rw_cap s h oid \<longleftrightarrow>
    (\<exists>cid c. m_caps s cid = Some c \<and> c_holder c = h \<and> c_obj c = oid \<and>
      (Read \<in> c_rights c \<or> Write \<in> c_rights c))"
  unfolding has_rw_cap_def using set_live_caps by blast

lemma has_badge_right_iff:
  "bounded s \<Longrightarrow> has_badge_right s oid b r \<longleftrightarrow>
    (\<exists>cid c. m_caps s cid = Some c \<and> c_obj c = oid \<and> c_badge c = Some b \<and> r \<in> c_rights c)"
  unfolding has_badge_right_def using set_live_caps by blast

section \<open>The derivation tree\<close>

lemma descends_live: "descends s a b \<Longrightarrow> m_caps s a \<noteq> None \<and> m_caps s b \<noteq> None"
  by (induction rule: descends.induct) auto

declare descends_b.simps [simp del]

lemma descends_b_iff:
  assumes "wf_state s"
  shows "descends_b (m_caps s) cid root \<longleftrightarrow> descends s cid root"
proof (induction cid rule: less_induct)
  case (less cid)
  show ?case
  proof (cases "m_caps s cid")
    case None
    then show ?thesis using descends_live[of s cid root] by (auto simp: descends_b.simps[of _ cid])
  next
    case (Some c)
    have parent: "pid < cid" if "c_parent c = Some pid" for pid
      using cap_parent[OF assms Some that] by blast
    show ?thesis
    proof
      assume "descends_b (m_caps s) cid root"
      then show "descends s cid root"
        using Some parent less.IH
        by (subst (asm) descends_b.simps) (auto split: if_splits option.splits intro: descends.intros)
    next
      assume "descends s cid root"
      then show "descends_b (m_caps s) cid root"
      proof cases
        case descends_refl
        then show ?thesis by (subst descends_b.simps) simp
      next
        case (descends_step c' pid)
        then show ?thesis using Some parent less.IH by (subst descends_b.simps) simp
      qed
    qed
  qed
qed

lemma descends_holder:
  assumes "wf_state s"
  shows "descends s a b \<Longrightarrow> m_caps s a = Some c \<Longrightarrow> m_caps s b = Some d \<Longrightarrow>
    c_holder d \<noteq> monitor_pd \<Longrightarrow> c_holder c \<noteq> monitor_pd"
proof (induction arbitrary: c rule: descends.induct)
  case (descends_step cid c' pid root)
  then show ?case using cap_monitor[OF assms, of cid c'] by auto
qed auto

lemma descends_le: "wf_state s \<Longrightarrow> descends s a b \<Longrightarrow> b \<le> a"
proof (rotate_tac 1, induction rule: descends.induct)
  case (descends_step cid c pid root)
  then show ?case using cap_parent[of s cid c pid] by (metis le_trans less_imp_le)
qed auto

text \<open>A capability that is not an original descends from a direct child of the original.\<close>

lemma descends_child:
  assumes "wf_state s"
  shows "descends s a mon \<Longrightarrow> a \<noteq> mon \<Longrightarrow>
    \<exists>root r. m_caps s root = Some r \<and> c_parent r = Some mon \<and> descends s a root"
proof (induction rule: descends.induct)
  case (descends_step cid c pid root)
  show ?case
  proof (cases "pid = root")
    case True
    then show ?thesis using descends_step.hyps descends_refl by blast
  next
    case False
    then show ?thesis using descends_step descends.descends_step by blast
  qed
qed simp

text \<open>Descent carries over to a state that keeps the parent of everything it keeps.\<close>

lemma descends_kept:
  assumes kept: "\<And>cid c. m_caps t cid = Some c \<Longrightarrow>
      \<exists>c0. m_caps s cid = Some c0 \<and> c_parent c0 = c_parent c"
    and closed: "\<And>cid c pid. m_caps t cid = Some c \<Longrightarrow> c_parent c = Some pid \<Longrightarrow> m_caps t pid \<noteq> None"
  shows "descends s a b \<Longrightarrow> m_caps t a \<noteq> None \<Longrightarrow> descends t a b"
proof (induction rule: descends.induct)
  case (descends_refl cid c)
  then show ?case by (auto intro: descends.descends_refl)
next
  case (descends_step cid c pid root)
  then obtain c' where c': "m_caps t cid = Some c'" by auto
  then have "c_parent c' = Some pid" using kept[OF c'] descends_step.hyps by auto
  then show ?case using c' closed descends_step.IH descends.descends_step by blast
qed

lemma descends_mono:
  assumes "\<And>cid c. m_caps s cid = Some c \<Longrightarrow> \<exists>c'. m_caps t cid = Some c' \<and> c_parent c' = c_parent c"
  shows "descends s a b \<Longrightarrow> descends t a b"
proof (induction rule: descends.induct)
  case (descends_refl cid c)
  then show ?case using assms by (blast intro: descends.descends_refl)
next
  case (descends_step cid c pid root)
  then show ?case using assms[of cid c] by (auto intro: descends.descends_step)
qed

section \<open>Losing rights keeps the invariant\<close>

definition sim :: "obj_state \<Rightarrow> obj_state \<Rightarrow> bool" where
  "sim ob ob' \<equiv>
    o_name ob' = o_name ob \<and> o_kind ob' = o_kind ob \<and> o_label ob' = o_label ob \<and>
    o_clearance ob' = o_clearance ob \<and> o_server ob' = o_server ob \<and> o_badges ob' = o_badges ob \<and>
    o_mapped ob' \<subseteq> o_mapped ob \<and> set (o_queue ob') \<subseteq> set (o_queue ob) \<and>
    set (o_inflight ob') \<subseteq> set (o_inflight ob) \<and> o_contents ob' \<in> {o_contents ob, ''''}"

lemma sim_refl [simp]: "sim ob ob"
  by (simp add: sim_def)

lemma sim_trans: "sim a b \<Longrightarrow> sim b c \<Longrightarrow> sim a c"
  unfolding sim_def by auto

lemma sim_server: "sim ob ob' \<Longrightarrow> server_set ob' = server_set ob"
  by (simp add: sim_def server_set_def)

lemma sim_admits: "sim ob ob' \<Longrightarrow> admits ob' = admits ob"
  by (simp add: sim_def admits_def eff_clearance_def fun_eq_iff cong: option.case_cong)

lemma object_updates [simp]:
  "admits (ob\<lparr>o_mapped := M\<rparr>) = admits ob" "admits (ob\<lparr>o_contents := d\<rparr>) = admits ob"
  "admits (ob\<lparr>o_badges := B\<rparr>) = admits ob" "server_set (ob\<lparr>o_mapped := M\<rparr>) = server_set ob"
  "server_set (ob\<lparr>o_contents := d\<rparr>) = server_set ob" "server_set (ob\<lparr>o_badges := B\<rparr>) = server_set ob"
  by (simp_all add: admits_def eff_clearance_def server_set_def fun_eq_iff cong: option.case_cong)

definition objs_sim :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "objs_sim s t \<equiv> \<forall>oid. rel_option sim (m_objects s oid) (m_objects t oid)"

lemma objs_simD:
  assumes "objs_sim s t" "m_objects t oid = Some ob'"
  obtains ob where "m_objects s oid = Some ob" "sim ob ob'"
  using assms unfolding objs_sim_def by (metis option.rel_cases option.distinct(1) option.inject)

lemma objs_simE:
  assumes "objs_sim s t" "m_objects s oid = Some ob"
  obtains ob' where "m_objects t oid = Some ob'" "sim ob ob'"
  using assms unfolding objs_sim_def by (metis option.rel_cases option.distinct(1) option.inject)

lemma objs_sim_refl: "m_objects t = m_objects s \<Longrightarrow> objs_sim s t"
  by (simp add: objs_sim_def option.rel_refl)

lemma objs_sim_trans: "objs_sim s t \<Longrightarrow> objs_sim t u \<Longrightarrow> objs_sim s u"
proof -
  have "transp (rel_option sim)" by (intro option.rel_transp transpI) (rule sim_trans)
  then show "objs_sim s t \<Longrightarrow> objs_sim t u \<Longrightarrow> objs_sim s u"
    unfolding objs_sim_def by (blast dest: transpD)
qed

definition fewer :: "cap \<Rightarrow> cap \<Rightarrow> bool" where
  "fewer c c' \<equiv>
    c_id c' = c_id c \<and> c_slot c' = c_slot c \<and> c_holder c' = c_holder c \<and> c_obj c' = c_obj c \<and>
    c_badge c' = c_badge c \<and> c_parent c' = c_parent c \<and> c_rights c' \<subseteq> c_rights c"

lemma fewer_refl [simp]: "fewer c c"
  by (simp add: fewer_def)

lemma fewer_trans: "fewer a b \<Longrightarrow> fewer b c \<Longrightarrow> fewer a c"
  unfolding fewer_def by auto

definition caps_fewer :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "caps_fewer s t \<equiv> \<forall>cid c'. m_caps t cid = Some c' \<longrightarrow> (\<exists>c. m_caps s cid = Some c \<and> fewer c c')"

lemma caps_fewerD:
  assumes "caps_fewer s t" "m_caps t cid = Some c'"
  obtains c where "m_caps s cid = Some c" "fewer c c'"
  using assms unfolding caps_fewer_def by blast

lemma lose_base:
  assumes s: "base_inv s"
    and caps: "caps_fewer s t" and objs: "objs_sim s t"
    and same: "m_pds t = m_pds s" "m_originals t = m_originals s" "m_next_id t = m_next_id s"
    and closed: "\<And>cid c pid. m_caps t cid = Some c \<Longrightarrow> c_parent c = Some pid \<Longrightarrow> m_caps t pid \<noteq> None"
    and monitor: "\<And>cid c. m_caps s cid = Some c \<Longrightarrow> c_holder c = monitor_pd \<Longrightarrow> m_caps t cid = Some c"
    and derived: "inv_rights_derived t"
    and unmapped: "inv_buffer_mapped t"
    and mapped: "inv_holder_mapped t"
  shows "base_inv t"
proof -
  have wf: "wf_state s" and cdt: "inv_cdt_revocable s" and badge: "inv_badge_unique s"
    and single: "inv_single_client s"
    using s by (auto simp: base_inv_def)
  have "wf_cap t cid c'" if c': "m_caps t cid = Some c'" for cid c'
  proof -
    obtain c where c: "m_caps s cid = Some c" and f: "fewer c c'" using caps_fewerD[OF caps c'] .
    have w: "wf_cap s cid c" using wf_capD[OF wf c] .
    obtain ob where ob: "m_objects s (c_obj c) = Some ob" "set_option (c_badge c) \<subseteq> o_badges ob"
      using cap_object[OF wf c] .
    obtain ob' where "m_objects t (c_obj c) = Some ob'" "sim ob ob'" using objs_simE[OF objs ob(1)] .
    then have "\<exists>ob. m_objects t (c_obj c') = Some ob \<and> set_option (c_badge c') \<subseteq> o_badges ob"
      using ob(2) f by (simp add: fewer_def sim_def)
    moreover have "cid'' = cid" if d': "m_caps t cid'' = Some c''" "c_holder c'' = c_holder c'"
      "c_slot c'' = c_slot c'" for cid'' c''
    proof -
      obtain d where "m_caps s cid'' = Some d" "fewer d c''" using caps_fewerD[OF caps d'(1)] .
      moreover then have "c_holder d = c_holder c" "c_slot d = c_slot c" using f d' by (simp_all add: fewer_def)
      ultimately show ?thesis using w unfolding wf_cap_def by blast
    qed
    moreover have "pid < cid \<and> (\<exists>p. m_caps t pid = Some p \<and> c_obj p = c_obj c' \<and>
        (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c' = c_badge p))" if par: "c_parent c' = Some pid" for pid
    proof -
      obtain p' where p': "m_caps t pid = Some p'" using closed[OF c' par] by blast
      obtain p where "m_caps s pid = Some p" "fewer p p'" using caps_fewerD[OF caps p'] .
      moreover have "c_parent c = Some pid" using f par by (simp add: fewer_def)
      ultimately show ?thesis using cap_parent[OF wf c] f p' unfolding fewer_def
        by (metis option.inject)
    qed
    ultimately show ?thesis using w f same unfolding wf_cap_def fewer_def next_slot_def by simp
  qed
  moreover have "wf_obj t oid ob'" if ob': "m_objects t oid = Some ob'" for oid ob'
  proof -
    obtain ob where "m_objects s oid = Some ob" "sim ob ob'" using objs_simD[OF objs ob'] .
    note ob = this
    have w: "wf_obj s oid ob" using wf_objD[OF wf ob(1)] .
    then obtain orig oc where "m_originals s oid = Some orig" "m_caps s orig = Some oc" "is_original oid oc"
      unfolding wf_obj_def by blast
    moreover then have "m_caps t orig = Some oc" using monitor by (simp add: is_original_def)
    ultimately show ?thesis using w ob(2) same by (auto simp: wf_obj_def sim_def)
  qed
  moreover have "m_objects t oid \<noteq> None" if orig: "m_originals t oid = Some orig" for oid orig
  proof -
    obtain ob where "m_objects s oid = Some ob" using wf orig same unfolding wf_state_parts by auto
    then show ?thesis using objs_simE[OF objs] by blast
  qed
  ultimately have wf_t: "wf_state t"
    using wf same by (simp add: wf_state_parts)
  have desc: "descends t a b" if "descends s a b" "m_caps t a \<noteq> None" for a b
  proof (rule descends_kept[OF _ closed that])
    fix cid c' assume "m_caps t cid = Some c'"
    then obtain c where "m_caps s cid = Some c" "fewer c c'" using caps_fewerD[OF caps] by blast
    then show "\<exists>c. m_caps s cid = Some c \<and> c_parent c = c_parent c'" by (auto simp: fewer_def)
  qed
  have "inv_cdt_revocable t"
    unfolding inv_cdt_revocable_def
  proof (intro allI impI, elim conjE)
    fix cid c' assume c': "m_caps t cid = Some c'" "c_holder c' \<noteq> monitor_pd"
    obtain c where "m_caps s cid = Some c" "fewer c c'" using caps_fewerD[OF caps c'(1)] .
    then show "\<exists>orig. m_originals t (c_obj c') = Some orig \<and> descends t cid orig"
      using cdt c' desc same unfolding inv_cdt_revocable_def fewer_def by (metis option.distinct(1))
  qed
  moreover have "inv_badge_unique t"
    unfolding inv_badge_unique_def
  proof (intro allI impI, elim conjE)
    fix i c' j d' b
    assume c': "m_caps t i = Some c'" and d': "m_caps t j = Some d'"
      and eq: "c_obj c' = c_obj d'" "c_badge c' = Some b" "c_badge d' = Some b"
    obtain c where c: "m_caps s i = Some c" "fewer c c'" using caps_fewerD[OF caps c'] .
    obtain d where d: "m_caps s j = Some d" "fewer d d'" using caps_fewerD[OF caps d'] .
    have "i = j \<or> same_subtree s (c_obj c) i j"
      using badge c d eq unfolding inv_badge_unique_def fewer_def by metis
    moreover have "same_subtree t (c_obj c) i j" if "same_subtree s (c_obj c) i j"
    proof -
      from that obtain root r orig where *: "m_originals s (c_obj c) = Some orig" "m_caps s root = Some r"
        "c_parent r = Some orig" "descends s i root" "descends s j root"
        unfolding same_subtree_def by blast
      then have "descends t i root" "descends t j root" using desc c' d' by auto
      moreover then obtain r' where "m_caps t root = Some r'" using descends_live by blast
      moreover then have "c_parent r' = Some orig"
        using caps_fewerD[OF caps] * unfolding fewer_def by (metis option.inject)
      ultimately show ?thesis using * same unfolding same_subtree_def by metis
    qed
    ultimately show "i = j \<or> same_subtree t (c_obj c') i j" using c(2) by (auto simp: fewer_def)
  qed
  moreover have "inv_single_client t"
    unfolding inv_single_client_def
  proof (intro allI impI, elim conjE)
    fix oid ob' p q
    assume ob': "m_objects t oid = Some ob'" and *: "o_kind ob' = Buffer" "{p, q} \<subseteq> o_mapped ob' - server_set ob'"
    obtain ob where ob: "m_objects s oid = Some ob" "sim ob ob'" using objs_simD[OF objs ob'] .
    then have "o_kind ob = Buffer" "{p, q} \<subseteq> o_mapped ob - server_set ob"
      using * sim_server[OF ob(2)] by (auto simp: sim_def)
    then show "p = q" using single ob(1) unfolding inv_single_client_def by blast
  qed
  ultimately show ?thesis using wf_t derived unmapped mapped by (simp add: base_inv_def)
qed

lemma lose_flow:
  assumes "inv_flow_admissible s" "caps_fewer s t" "objs_sim s t" "m_pds t = m_pds s"
  shows "inv_flow_admissible t"
  unfolding inv_flow_admissible_def
proof (intro allI impI, elim conjE)
  fix cid c' ob' pd
  assume c': "m_caps t cid = Some c'" "c_holder c' \<noteq> monitor_pd" and ob': "m_objects t (c_obj c') = Some ob'"
    and pd: "m_pds t (c_holder c') = Some pd" and r: "Write \<in> c_rights c' \<or> Call \<in> c_rights c'"
  obtain c where "m_caps s cid = Some c" "fewer c c'" using caps_fewerD[OF assms(2) c'(1)] .
  moreover obtain ob where "m_objects s (c_obj c') = Some ob" "sim ob ob'" using objs_simD[OF assms(3) ob'] .
  ultimately have "admits ob (p_taint pd)"
    using assms(1,4) c' pd r unfolding inv_flow_admissible_def fewer_def by (metis subsetD)
  then show "admits ob' (p_taint pd)" using sim_admits[OF \<open>sim ob ob'\<close>] by simp
qed

section \<open>What clean-up does\<close>

definition cleanups :: "(cap \<times> right set) list \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "cleanups vs s = fold (\<lambda>(v, r). cleanup_one v r) vs s"

lemma cleanups_simps [simp]:
  "cleanups [] s = s" "cleanups ((v, r) # vs) s = cleanups vs (cleanup_one v r s)"
  by (simp_all add: cleanups_def)

lemma cleanups_append: "cleanups (us @ vs) s = cleanups vs (cleanups us s)"
  by (simp add: cleanups_def)

lemma cleanup_one_same [simp]:
  "m_pds (cleanup_one v r s) = m_pds s" "m_caps (cleanup_one v r s) = m_caps s"
  "m_originals (cleanup_one v r s) = m_originals s" "m_next_id (cleanup_one v r s) = m_next_id s"
  by (simp_all add: cleanup_one_def Let_def split: option.split)

lemma cleanups_same [simp]:
  "m_pds (cleanups vs s) = m_pds s" "m_caps (cleanups vs s) = m_caps s"
  "m_originals (cleanups vs s) = m_originals s" "m_next_id (cleanups vs s) = m_next_id s"
  by (induction vs arbitrary: s) auto

lemma has_rw_cong: "m_caps t = m_caps s \<Longrightarrow> m_next_id t = m_next_id s \<Longrightarrow> has_rw_cap t = has_rw_cap s"
  and has_badge_cong:
    "m_caps t = m_caps s \<Longrightarrow> m_next_id t = m_next_id s \<Longrightarrow> has_badge_right t = has_badge_right s"
  by (intro ext, simp add: has_rw_cap_def has_badge_right_def live_caps_def)+

lemma taint_of_cong: "m_pds t = m_pds s \<Longrightarrow> taint_of t = taint_of s"
  by (simp add: taint_of_def fun_eq_iff)

text \<open>What clean-up for the losses in \<open>vs\<close> does to one object.\<close>

definition swept :: "monitor_state \<Rightarrow> (cap \<times> right set) list \<Rightarrow> obj_state \<Rightarrow> obj_state \<Rightarrow> bool" where
  "swept s vs ob ob' \<equiv>
    (\<forall>h \<in> o_mapped ob. has_rw_cap s h (o_name ob) \<longrightarrow> h \<in> o_mapped ob') \<and>
    (\<forall>(v, r) \<in> set vs. c_obj v = o_name ob \<longrightarrow>
      (o_kind ob = Buffer \<and> (Read \<in> r \<or> Write \<in> r) \<and> \<not> has_rw_cap s (c_holder v) (o_name ob) \<longrightarrow>
        c_holder v \<notin> o_mapped ob' \<and>
        (c_holder v \<notin> server_set ob \<and> taint_of s (c_holder v) \<subseteq> o_label ob \<and>
         o_mapped ob - server_set ob \<subseteq> {c_holder v} \<longrightarrow> o_contents ob' = '''')) \<and>
      (o_kind ob \<in> {Tool, Sanitiser} \<longrightarrow> (\<forall>b. c_badge v = Some b \<longrightarrow>
        (Write \<in> r \<and> \<not> has_badge_right s (o_name ob) b Write \<longrightarrow> b \<notin> fst ` set (o_queue ob')) \<and>
        (Call \<in> r \<and> \<not> has_badge_right s (o_name ob) b Call \<longrightarrow> b \<notin> fst ` set (o_inflight ob')))))"

lemma swept_bufferD:
  assumes "swept s vs ob ob'" "(v, r) \<in> set vs" "c_obj v = o_name ob" "o_kind ob = Buffer"
    "Read \<in> r \<or> Write \<in> r" "\<not> has_rw_cap s (c_holder v) (o_name ob)"
  shows "c_holder v \<notin> o_mapped ob'"
    and "c_holder v \<notin> server_set ob \<Longrightarrow> taint_of s (c_holder v) \<subseteq> o_label ob \<Longrightarrow>
      o_mapped ob - server_set ob \<subseteq> {c_holder v} \<Longrightarrow> o_contents ob' = ''''"
  using assms unfolding swept_def by (auto dest!: bspec[OF _ assms(2)])

lemma swept_badgeD:
  assumes "swept s vs ob ob'" "(v, r) \<in> set vs" "c_obj v = o_name ob" "o_kind ob \<in> {Tool, Sanitiser}"
    "c_badge v = Some b"
  shows "Write \<in> r \<Longrightarrow> \<not> has_badge_right s (o_name ob) b Write \<Longrightarrow> b \<notin> fst ` set (o_queue ob')"
    and "Call \<in> r \<Longrightarrow> \<not> has_badge_right s (o_name ob) b Call \<Longrightarrow> b \<notin> fst ` set (o_inflight ob')"
  using assms unfolding swept_def by (auto dest!: bspec[OF _ assms(2)])

lemma cleanup_one_swept:
  assumes "m_objects s oid = Some ob" "o_name ob = oid"
  shows "\<exists>ob'. m_objects (cleanup_one v r s) oid = Some ob' \<and> sim ob ob' \<and> swept s [(v, r)] ob ob'"
proof (cases "c_obj v = oid")
  case False
  then show ?thesis using assms by (auto simp: cleanup_one_def Let_def swept_def split: option.split)
next
  case True
  show ?thesis
  proof (cases "o_kind ob = Buffer")
    case b: True
    then show ?thesis using assms True
      by (auto simp: cleanup_one_def Let_def swept_def sim_def)
  next
    case False
    show ?thesis
    proof (cases "c_badge v")
      case None
      then show ?thesis using assms True False
        by (auto simp: cleanup_one_def Let_def swept_def)
    next
      case (Some b)
      then show ?thesis using assms True False
        by (auto simp: cleanup_one_def Let_def swept_def sim_def)
    qed
  qed
qed

lemma cleanups_swept:
  "m_objects s oid = Some ob \<Longrightarrow> o_name ob = oid \<Longrightarrow>
    \<exists>ob'. m_objects (cleanups vs s) oid = Some ob' \<and> sim ob ob' \<and> swept s vs ob ob'"
proof (induction vs arbitrary: s ob)
  case Nil
  then show ?case by (simp add: swept_def)
next
  case (Cons a vs)
  obtain v r where a: "a = (v, r)" by (cases a)
  let ?s1 = "cleanup_one v r s"
  obtain ob1 where ob1: "m_objects ?s1 oid = Some ob1" "sim ob ob1" "swept s [(v, r)] ob ob1"
    using cleanup_one_swept[OF Cons.prems] by blast
  then have n: "o_name ob1 = oid" using Cons.prems by (simp add: sim_def)
  obtain ob' where ob': "m_objects (cleanups vs ?s1) oid = Some ob'" "sim ob1 ob'" "swept ?s1 vs ob1 ob'"
    using Cons.IH[OF ob1(1) n] by blast
  have same: "has_rw_cap ?s1 = has_rw_cap s" "has_badge_right ?s1 = has_badge_right s" "taint_of ?s1 = taint_of s"
    by (rule has_rw_cong has_badge_cong taint_of_cong; simp)+
  have eq: "o_name ob1 = o_name ob" "o_kind ob1 = o_kind ob" "o_label ob1 = o_label ob"
    "server_set ob1 = server_set ob" using ob1(2) sim_server by (auto simp: sim_def)
  have sub: "o_mapped ob1 \<subseteq> o_mapped ob" "o_mapped ob' \<subseteq> o_mapped ob1"
    "set (o_queue ob') \<subseteq> set (o_queue ob1)" "set (o_inflight ob') \<subseteq> set (o_inflight ob1)"
    "o_contents ob1 = '''' \<longrightarrow> o_contents ob' = ''''"
    using ob1(2) ob'(2) by (auto simp: sim_def)
  have "\<forall>h \<in> o_mapped ob. has_rw_cap s h (o_name ob) \<longrightarrow> h \<in> o_mapped ob'"
    using ob1(3) ob'(3) unfolding swept_def same eq by blast
  moreover have "swept s [(v, r)] ob ob'"
  proof -
    have "b \<notin> fst ` set (o_queue ob1) \<longrightarrow> b \<notin> fst ` set (o_queue ob')"
      "b \<notin> fst ` set (o_inflight ob1) \<longrightarrow> b \<notin> fst ` set (o_inflight ob')" for b
      using sub(3,4) by blast+
    then show ?thesis
      using ob1(3) sub(2,5) calculation unfolding swept_def by (simp add: subset_iff) metis
  qed
  moreover have "swept s vs ob ob'"
  proof -
    have "o_mapped ob - server_set ob \<subseteq> H \<longrightarrow> o_mapped ob1 - server_set ob \<subseteq> H" for H
      using sub(1) by blast
    then show ?thesis using ob'(3) calculation(1) unfolding swept_def same eq by (simp add: case_prod_unfold)
  qed
  ultimately have "swept s (a # vs) ob ob'" unfolding a swept_def by simp
  then show ?case using ob'(1) sim_trans[OF ob1(2) ob'(2)] a by auto
qed

lemma cleanups_objs_sim:
  assumes "\<And>oid ob. m_objects s oid = Some ob \<Longrightarrow> o_name ob = oid"
  shows "objs_sim s (cleanups vs s)"
proof -
  have none: "m_objects (cleanup_one v r u) oid = None" if "m_objects u oid = None" for v r u oid
    using that by (auto simp: cleanup_one_def Let_def split: option.split)
  have "m_objects (cleanups vs u) oid = None" if "m_objects u oid = None" for u oid
    using that by (induction vs arbitrary: u) (auto simp: none)
  then show ?thesis unfolding objs_sim_def
    using cleanups_swept[OF _ assms] by (metis option.exhaust option.rel_intros)
qed

text \<open>
  \<open>loss s K vs\<close>: replacing the capabilities of \<open>s\<close> by \<open>K\<close> only takes rights away, and \<open>vs\<close>
  lists every right that is lost.
\<close>

definition loss :: "monitor_state \<Rightarrow> (cap_id \<rightharpoonup> cap) \<Rightarrow> (cap \<times> right set) list \<Rightarrow> bool" where
  "loss s K vs \<equiv>
    caps_fewer s (s\<lparr>m_caps := K\<rparr>) \<and> inv_rights_derived (s\<lparr>m_caps := K\<rparr>) \<and>
    (\<forall>cid c pid. K cid = Some c \<and> c_parent c = Some pid \<longrightarrow> K pid \<noteq> None) \<and>
    (\<forall>cid c. m_caps s cid = Some c \<and> c_holder c = monitor_pd \<longrightarrow> K cid = Some c) \<and>
    (\<forall>cid c x. m_caps s cid = Some c \<and> x \<in> c_rights c \<and> (\<forall>c'. K cid = Some c' \<longrightarrow> x \<notin> c_rights c') \<longrightarrow>
      (\<exists>(v, r) \<in> set vs. x \<in> r \<and> c_obj v = c_obj c \<and> c_holder v = c_holder c \<and> c_badge v = c_badge c))"

lemma lossD:
  assumes "loss s K vs" "m_caps s cid = Some c" "x \<in> c_rights c" "\<And>c'. K cid = Some c' \<Longrightarrow> x \<notin> c_rights c'"
  obtains v r where "(v, r) \<in> set vs" "x \<in> r" "c_obj v = c_obj c" "c_holder v = c_holder c" "c_badge v = c_badge c"
  using assms unfolding loss_def by blast

lemma base_invD:
  assumes "base_inv s"
  shows "wf_state s" "inv_cdt_revocable s" "inv_badge_unique s" "inv_rights_derived s"
    "inv_buffer_mapped s" "inv_holder_mapped s" "inv_single_client s"
  using assms by (simp_all add: base_inv_def)

lemma core_base: "core_inv s \<Longrightarrow> base_inv s"
  and core_flow: "core_inv s \<Longrightarrow> inv_flow_admissible s"
  and core_wf: "core_inv s \<Longrightarrow> wf_state s"
  by (simp_all add: core_inv_def base_inv_def)

lemma obj_name: "wf_state s \<Longrightarrow> m_objects s oid = Some ob \<Longrightarrow> o_name ob = oid"
  by (auto dest: wf_objD simp: wf_obj_def)

context
  fixes s K vs t
  assumes base: "base_inv s" and loss: "loss s K vs" and t: "t = cleanups vs (s\<lparr>m_caps := K\<rparr>)"
begin

lemma loss_caps: "caps_fewer s t"
  using loss t by (simp add: loss_def caps_fewer_def)

lemma loss_objs: "objs_sim s t"
proof -
  have "objs_sim (s\<lparr>m_caps := K\<rparr>) t"
    unfolding t using obj_name[OF base_invD(1)[OF base]] by (intro cleanups_objs_sim) simp
  then show ?thesis by (simp add: objs_sim_def)
qed

lemma loss_bounded: "bounded s" "bounded t"
proof -
  show s: "bounded s" using wf_bounded[OF base_invD(1)[OF base]] .
  have "m_next_id t = m_next_id s" using t by simp
  then show "bounded t" using s loss_caps unfolding bounded_def caps_fewer_def by metis
qed

lemma loss_rw:
  assumes "has_rw_cap s h oid" "\<not> has_rw_cap t h oid"
  obtains v r where "(v, r) \<in> set vs" "c_obj v = oid" "c_holder v = h" "Read \<in> r \<or> Write \<in> r"
proof -
  obtain cid c x where c: "m_caps s cid = Some c" "c_holder c = h" "c_obj c = oid"
    "x \<in> c_rights c" "x = Read \<or> x = Write"
    using assms(1) has_rw_cap_iff[OF loss_bounded(1)] by blast
  have "x \<notin> c_rights c'" if "K cid = Some c'" for c'
  proof
    assume x: "x \<in> c_rights c'"
    have k: "m_caps t cid = Some c'" using that t by simp
    then have "fewer c c'" using caps_fewerD[OF loss_caps k] c(1) by auto
    then have "c_holder c' = h" "c_obj c' = oid" using c by (simp_all add: fewer_def)
    then show False using assms(2) k x c(5) has_rw_cap_iff[OF loss_bounded(2)] by blast
  qed
  then obtain v r where "(v, r) \<in> set vs" "x \<in> r" "c_obj v = c_obj c" "c_holder v = c_holder c"
    using lossD[OF loss c(1,4)] by metis
  then show ?thesis using that c by blast
qed

lemma loss_badge:
  assumes "has_badge_right s oid b x" "\<not> has_badge_right t oid b x"
  obtains v r where "(v, r) \<in> set vs" "c_obj v = oid" "c_badge v = Some b" "x \<in> r"
proof -
  obtain cid c where c: "m_caps s cid = Some c" "c_obj c = oid" "c_badge c = Some b" "x \<in> c_rights c"
    using assms(1) has_badge_right_iff[OF loss_bounded(1)] by blast
  have "x \<notin> c_rights c'" if "K cid = Some c'" for c'
  proof
    assume x: "x \<in> c_rights c'"
    have k: "m_caps t cid = Some c'" using that t by simp
    then have "fewer c c'" using caps_fewerD[OF loss_caps k] c(1) by auto
    then have "c_badge c' = Some b" "c_obj c' = oid" using c by (simp_all add: fewer_def)
    then show False using assms(2) k x has_badge_right_iff[OF loss_bounded(2)] by blast
  qed
  then obtain v r where "(v, r) \<in> set vs" "x \<in> r" "c_obj v = c_obj c" "c_badge v = c_badge c"
    using lossD[OF loss c(1,4)] by metis
  then show ?thesis using that c by metis
qed

lemma loss_rw_mono: "has_rw_cap t h oid \<Longrightarrow> has_rw_cap s h oid"
proof -
  assume "has_rw_cap t h oid"
  then obtain cid c' where c': "m_caps t cid = Some c'" "c_holder c' = h" "c_obj c' = oid"
    "Read \<in> c_rights c' \<or> Write \<in> c_rights c'" using has_rw_cap_iff[OF loss_bounded(2)] by blast
  obtain c where "m_caps s cid = Some c" "fewer c c'" using caps_fewerD[OF loss_caps c'(1)] .
  then show ?thesis using c' has_rw_cap_iff[OF loss_bounded(1)] unfolding fewer_def by (metis subsetD)
qed

lemma loss_swept:
  assumes "m_objects t oid = Some ob'"
  obtains ob where "m_objects s oid = Some ob" "o_name ob = oid" "sim ob ob'" "swept t vs ob ob'"
proof -
  obtain ob where ob: "m_objects s oid = Some ob" using objs_simD[OF loss_objs assms] .
  have n: "o_name ob = oid" using obj_name[OF base_invD(1)[OF base] ob] .
  let ?u = "s\<lparr>m_caps := K\<rparr>"
  have "sim ob ob'" "swept ?u vs ob ob'" using cleanups_swept[of ?u oid ob vs] ob n assms t by auto
  moreover have "swept t vs ob ob' = swept ?u vs ob ob'"
    using has_rw_cong[of t ?u] has_badge_cong[of t ?u] taint_of_cong[of t ?u] t by (simp add: swept_def)
  ultimately show ?thesis using that ob n by blast
qed

lemma loss_base: "base_inv t"
proof (rule lose_base[OF base loss_caps loss_objs])
  show "m_pds t = m_pds s" "m_originals t = m_originals s" "m_next_id t = m_next_id s"
    using t by simp_all
  show "\<And>cid c pid. m_caps t cid = Some c \<Longrightarrow> c_parent c = Some pid \<Longrightarrow> m_caps t pid \<noteq> None"
    "\<And>cid c. m_caps s cid = Some c \<Longrightarrow> c_holder c = monitor_pd \<Longrightarrow> m_caps t cid = Some c"
    using loss t by (auto simp: loss_def)
  have "inv_rights_derived t = inv_rights_derived (s\<lparr>m_caps := K\<rparr>)"
    using t by (simp add: inv_rights_derived_def)
  then show "inv_rights_derived t" using loss by (simp add: loss_def)
  show "inv_buffer_mapped t"
    unfolding inv_buffer_mapped_def
  proof (intro allI impI, elim conjE)
    fix oid ob' p
    assume ob': "m_objects t oid = Some ob'" and *: "o_kind ob' = Buffer" "p \<in> o_mapped ob'"
      "p \<noteq> monitor_pd" "p \<notin> server_set ob'"
    obtain ob where ob: "m_objects s oid = Some ob" "o_name ob = oid" "sim ob ob'" "swept t vs ob ob'"
      using loss_swept[OF ob'] .
    then have k: "o_kind ob = Buffer" "p \<in> o_mapped ob" "p \<notin> server_set ob"
      using * sim_server[OF ob(3)] by (auto simp: sim_def)
    then have rw: "has_rw_cap s p oid"
      using base_invD(5)[OF base] ob(1) *(3) unfolding inv_buffer_mapped_def by blast
    show "has_rw_cap t p oid"
    proof (rule ccontr)
      assume no: "\<not> has_rw_cap t p oid"
      obtain v r where v: "(v, r) \<in> set vs" "c_obj v = oid" "c_holder v = p" "Read \<in> r \<or> Write \<in> r"
        using loss_rw[OF rw no] .
      then show False using swept_bufferD(1)[OF ob(4) v(1) _ k(1) v(4)] ob(2) no *(2) by simp
    qed
  qed
  show "inv_holder_mapped t"
    unfolding inv_holder_mapped_def
  proof (intro allI impI, elim conjE)
    fix oid ob' p
    assume ob': "m_objects t oid = Some ob'" and *: "o_kind ob' = Buffer" "has_rw_cap t p oid" "p \<noteq> monitor_pd"
    obtain ob where ob: "m_objects s oid = Some ob" "o_name ob = oid" "sim ob ob'" "swept t vs ob ob'"
      using loss_swept[OF ob'] .
    then have "p \<in> o_mapped ob"
      using base_invD(6)[OF base] loss_rw_mono[OF *(2)] * unfolding inv_holder_mapped_def sim_def by metis
    then show "p \<in> o_mapped ob'" using ob(2,4) *(2) unfolding swept_def by blast
  qed
qed

end

section \<open>Clean-up after lost rights (I7)\<close>

definition lost :: "cap \<Rightarrow> monitor_state \<Rightarrow> right set" where
  "lost c s' \<equiv> c_rights c - (case m_caps s' (c_id c) of None \<Rightarrow> {} | Some c' \<Rightarrow> c_rights c')"

definition cleaned :: "cap \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "cleaned c s' \<equiv> \<forall>ob. m_objects s' (c_obj c) = Some ob \<longrightarrow>
    (o_kind ob = Buffer \<and> lost c s' \<inter> {Read, Write} \<noteq> {} \<longrightarrow>
       (has_rw_cap s' (c_holder c) (c_obj c) \<or> c_holder c \<notin> o_mapped ob) \<and>
       (c_holder c \<notin> server_set ob \<and> taint_of s' (c_holder c) \<subseteq> o_label ob \<and>
        o_mapped ob \<subseteq> server_set ob \<longrightarrow> o_contents ob = '''')) \<and>
    (o_kind ob \<in> {Tool, Sanitiser} \<longrightarrow> (\<forall>b. c_badge c = Some b \<longrightarrow>
       (Write \<in> lost c s' \<and> \<not> has_badge_right s' (c_obj c) b Write \<longrightarrow>
          b \<notin> fst ` set (o_queue ob)) \<and>
       (Call \<in> lost c s' \<and> \<not> has_badge_right s' (c_obj c) b Call \<longrightarrow>
          b \<notin> fst ` set (o_inflight ob))))"

lemma cleaned_kept: "c_rights c \<subseteq> c_rights c' \<Longrightarrow> m_caps t (c_id c) = Some c' \<Longrightarrow> cleaned c t"
  by (auto simp: cleaned_def lost_def)

text \<open>
  \<open>settled s t\<close>: between \<open>s\<close> and \<open>t\<close> domains only lost rights, and everything lost has been
  cleaned up. It composes, so it covers a run of cut-offs.
\<close>

definition settled :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "settled s t \<equiv>
    base_inv t \<and> objs_sim s t \<and> caps_fewer s t \<and>
    (\<forall>cid c. m_caps s cid = Some c \<and> c_holder c = monitor_pd \<longrightarrow> m_caps t cid = Some c) \<and>
    (\<forall>cid c. m_caps s cid = Some c \<longrightarrow> cleaned c t)"

lemma settled_refl: "base_inv s \<Longrightarrow> settled s s"
  using cap_id[OF base_invD(1), of s]
  by (auto simp: settled_def objs_sim_refl caps_fewer_def intro!: cleaned_kept)

lemma settledD:
  assumes "settled s t"
  shows "base_inv t" "objs_sim s t" "caps_fewer s t"
    "\<And>cid c. m_caps s cid = Some c \<Longrightarrow> c_holder c = monitor_pd \<Longrightarrow> m_caps t cid = Some c"
    "\<And>cid c. m_caps s cid = Some c \<Longrightarrow> cleaned c t"
  using assms by (auto simp: settled_def)

lemma caps_fewer_trans: "caps_fewer s t \<Longrightarrow> caps_fewer t u \<Longrightarrow> caps_fewer s u"
  unfolding caps_fewer_def by (meson fewer_trans)

context
  fixes s t K vs u cid c ob'
  assumes s: "base_inv s" and st: "settled s t" and loss: "loss t K vs"
    and u: "u = cleanups vs (t\<lparr>m_caps := K\<rparr>)"
    and c: "m_caps s cid = Some c" and ob': "m_objects u (c_obj c) = Some ob'"
begin

lemmas facts = settledD(1)[OF st] loss u

lemma settled_cap:
  assumes "m_caps t cid = Some c'"
  shows "c_obj c' = c_obj c" "c_holder c' = c_holder c" "c_badge c' = c_badge c"
  using caps_fewerD[OF settledD(3)[OF st] assms] c by (auto simp: fewer_def)

lemma settled_lost:
  assumes "x \<in> c_rights c" "\<And>c'. m_caps t cid = Some c' \<Longrightarrow> x \<notin> c_rights c'"
  shows "x \<in> lost c t"
  using assms cap_id[OF base_invD(1)[OF s] c] by (auto simp: lost_def split: option.splits)

lemma settled_bounded: "bounded t"
  using wf_bounded[OF base_invD(1)[OF settledD(1)[OF st]]] .

lemma settled_buffer:
  assumes B: "o_kind ob' = Buffer" and l: "lost c u \<inter> {Read, Write} \<noteq> {}"
    and nonmon: "c_holder c \<noteq> monitor_pd"
  shows "has_rw_cap u (c_holder c) (c_obj c) \<or> c_holder c \<notin> o_mapped ob'" (is ?unmapped)
    and "c_holder c \<notin> server_set ob' \<Longrightarrow> taint_of u (c_holder c) \<subseteq> o_label ob' \<Longrightarrow>
      o_mapped ob' \<subseteq> server_set ob' \<Longrightarrow> o_contents ob' = ''''" (is "?ns \<Longrightarrow> ?tn \<Longrightarrow> ?em \<Longrightarrow> ?wiped")
proof -
  let ?h = "c_holder c" and ?o = "c_obj c"
  obtain ob where ob: "m_objects t ?o = Some ob" "o_name ob = ?o" "sim ob ob'" "swept u vs ob ob'"
    using loss_swept[OF facts ob'] .
  have kind: "o_kind ob = Buffer" "o_label ob' = o_label ob" "server_set ob' = server_set ob"
    "o_mapped ob' \<subseteq> o_mapped ob" "o_contents ob = '''' \<longrightarrow> o_contents ob' = ''''"
    using ob(3) B sim_server by (auto simp: sim_def)
  have taint: "taint_of u = taint_of t" using u by (intro taint_of_cong) simp
  have "?unmapped \<and> (?ns \<longrightarrow> ?tn \<longrightarrow> ?em \<longrightarrow> ?wiped)"
  proof (cases "has_rw_cap t ?h ?o")
    case False
    obtain x where x: "x \<in> c_rights c" "x = Read \<or> x = Write" using l by (auto simp: lost_def)
    have "x \<notin> c_rights c'" if "m_caps t cid = Some c'" for c'
      using False that settled_cap[OF that] x(2) has_rw_cap_iff[OF settled_bounded] by blast
    then have "lost c t \<inter> {Read, Write} \<noteq> {}" using settled_lost[OF x(1)] x(2) by blast
    then have un: "?h \<notin> o_mapped ob" and
      wiped: "?h \<notin> server_set ob \<and> taint_of t ?h \<subseteq> o_label ob \<and> o_mapped ob \<subseteq> server_set ob \<longrightarrow>
        o_contents ob = ''''"
      using settledD(5)[OF st c] ob(1) kind(1) False unfolding cleaned_def by auto
    have "p \<in> server_set ob" if ns: "?h \<notin> server_set ob" and p: "p \<in> o_mapped ob" for p
    proof (rule ccontr)
      assume np: "p \<notin> server_set ob"
      obtain ob0 where ob0: "m_objects s ?o = Some ob0" "sim ob0 ob"
        using objs_simD[OF settledD(2)[OF st] ob(1)] .
      have rw: "has_rw_cap s ?h ?o"
        using c x has_rw_cap_iff[OF wf_bounded[OF base_invD(1)[OF s]]] by blast
      have k0: "o_kind ob0 = Buffer" "server_set ob0 = server_set ob" "p \<in> o_mapped ob0"
        using ob0(2) kind(1) p sim_server[OF ob0(2)] by (auto simp: sim_def)
      have "?h \<in> o_mapped ob0"
        using base_invD(6)[OF s] ob0(1) k0(1) rw nonmon unfolding inv_holder_mapped_def by blast
      then have "p = ?h"
        using base_invD(7)[OF s] ob0(1) k0 ns np unfolding inv_single_client_def by blast
      then show False using p un by blast
    qed
    then show ?thesis using un wiped kind taint by auto
  next
    case rw: True
    then have m: "?h \<in> o_mapped ob"
      using base_invD(6)[OF settledD(1)[OF st]] ob(1) kind(1) nonmon unfolding inv_holder_mapped_def by blast
    show ?thesis
    proof (cases "has_rw_cap u ?h ?o")
      case True
      then have "?h \<in> o_mapped ob'"
        using base_invD(6)[OF loss_base[OF facts]] ob' B nonmon unfolding inv_holder_mapped_def by blast
      then show ?thesis using True by blast
    next
      case False
      obtain v r where v: "(v, r) \<in> set vs" "c_obj v = ?o" "c_holder v = ?h" "Read \<in> r \<or> Write \<in> r"
        using loss_rw[OF facts rw False] .
      have "o_mapped ob - server_set ob \<subseteq> {?h}" if "?h \<notin> server_set ob"
        using base_invD(7)[OF settledD(1)[OF st]] ob(1) kind(1) m that unfolding inv_single_client_def by blast
      then show ?thesis
        using swept_bufferD[OF ob(4) v(1) _ kind(1) v(4)] v(2,3) False ob(2) kind by simp
    qed
  qed
  then show ?unmapped and "?ns \<Longrightarrow> ?tn \<Longrightarrow> ?em \<Longrightarrow> ?wiped" by blast+
qed

lemma settled_badge:
  assumes T: "o_kind ob' \<in> {Tool, Sanitiser}" and b: "c_badge c = Some b"
  shows "Write \<in> lost c u \<Longrightarrow> \<not> has_badge_right u (c_obj c) b Write \<Longrightarrow> b \<notin> fst ` set (o_queue ob')"
    and "Call \<in> lost c u \<Longrightarrow> \<not> has_badge_right u (c_obj c) b Call \<Longrightarrow> b \<notin> fst ` set (o_inflight ob')"
proof -
  let ?o = "c_obj c"
  obtain ob where ob: "m_objects t ?o = Some ob" "o_name ob = ?o" "sim ob ob'" "swept u vs ob ob'"
    using loss_swept[OF facts ob'] .
  have T': "o_kind ob \<in> {Tool, Sanitiser}"
    and sub: "set (o_queue ob') \<subseteq> set (o_queue ob)" "set (o_inflight ob') \<subseteq> set (o_inflight ob)"
    using ob(3) T by (auto simp: sim_def)
  have cl: "(Write \<in> lost c t \<and> \<not> has_badge_right t ?o b Write \<longrightarrow> b \<notin> fst ` set (o_queue ob)) \<and>
      (Call \<in> lost c t \<and> \<not> has_badge_right t ?o b Call \<longrightarrow> b \<notin> fst ` set (o_inflight ob))"
    using settledD(5)[OF st c] ob(1) T' b unfolding cleaned_def by blast
  have before: "x \<in> lost c t" if l: "x \<in> lost c u" and no: "\<not> has_badge_right t ?o b x" for x
  proof (rule settled_lost)
    show "x \<in> c_rights c" using l by (simp add: lost_def)
    show "x \<notin> c_rights c'" if "m_caps t cid = Some c'" for c'
      using no that settled_cap[OF that] b has_badge_right_iff[OF settled_bounded] by metis
  qed
  show "b \<notin> fst ` set (o_queue ob')" if l: "Write \<in> lost c u" and no: "\<not> has_badge_right u ?o b Write"
  proof (cases "has_badge_right t ?o b Write")
    case True
    obtain v r where "(v, r) \<in> set vs" "c_obj v = ?o" "c_badge v = Some b" "Write \<in> r"
      using loss_badge[OF facts True no] .
    then show ?thesis using swept_badgeD(1)[OF ob(4) _ _ T'] no ob(2) by simp
  next
    case False
    then show ?thesis using cl before[OF l] sub(1) by blast
  qed
  show "b \<notin> fst ` set (o_inflight ob')" if l: "Call \<in> lost c u" and no: "\<not> has_badge_right u ?o b Call"
  proof (cases "has_badge_right t ?o b Call")
    case True
    obtain v r where "(v, r) \<in> set vs" "c_obj v = ?o" "c_badge v = Some b" "Call \<in> r"
      using loss_badge[OF facts True no] .
    then show ?thesis using swept_badgeD(2)[OF ob(4) _ _ T'] no ob(2) by simp
  next
    case False
    then show ?thesis using cl before[OF l] sub(2) by blast
  qed
qed

end

lemma settled_loss:
  assumes s: "base_inv s" and st: "settled s t" and loss: "loss t K vs"
    and u: "u = cleanups vs (t\<lparr>m_caps := K\<rparr>)"
  shows "settled s u"
proof -
  note t = settledD[OF st]
  note facts = t(1) loss u
  have u_mon: "m_caps u cid = Some c" if "m_caps s cid = Some c" "c_holder c = monitor_pd" for cid c
    using t(4)[OF that] that(2) loss u by (simp add: loss_def)
  have "cleaned c u" if c: "m_caps s cid = Some c" for cid c
  proof (cases "c_holder c = monitor_pd")
    case True
    then show ?thesis using u_mon[OF c] cap_id[OF base_invD(1)[OF s] c] by (auto intro: cleaned_kept)
  next
    case False
    show ?thesis unfolding cleaned_def
      by (intro allI impI conjI; elim conjE;
        rule settled_buffer[OF s st loss u c _ _ _ False] settled_badge[OF s st loss u c]; assumption)
  qed
  then show ?thesis
    using loss_base[OF facts] objs_sim_trans[OF t(2) loss_objs[OF facts]]
      caps_fewer_trans[OF t(3) loss_caps[OF facts]] u_mon
    unfolding settled_def by blast
qed

end
