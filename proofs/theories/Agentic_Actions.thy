(*
 * Every action of the monitor, a domain or a tool server keeps the core invariant.
 * Each action is restated in terms of a few helpers, which are treated first.
 *)

theory Agentic_Actions
  imports Agentic_Core_Invariant
begin

section \<open>Revoking and narrowing\<close>

lemma delete_map_keys_apply:
  "delete_map_keys ids caps cid = (if cid \<in> set ids then None else caps cid)"
  unfolding delete_map_keys_def by (induction ids arbitrary: caps) auto

lemma cleanup_one_empty [simp]: "cleanup_one v {} s = s"
  by (simp add: cleanup_one_def Let_def split: option.split)

definition victims :: "monitor_state \<Rightarrow> (cap_id \<Rightarrow> bool) \<Rightarrow> cap list" where
  "victims s D = filter (\<lambda>c. D (c_id c)) (live_caps s)"

lemma set_victims:
  assumes "wf_state s"
  shows "v \<in> set (victims s D) \<longleftrightarrow> (\<exists>cid. m_caps s cid = Some v \<and> D cid)"
  using set_live_caps[OF wf_bounded[OF assms]] cap_id[OF assms] by (auto simp: victims_def)

lemma set_victim_ids:
  assumes "wf_state s" "\<And>cid. D cid \<Longrightarrow> m_caps s cid \<noteq> None"
  shows "set (map c_id (victims s D)) = {cid. D cid}"
proof -
  have "(\<exists>v cid'. m_caps s cid' = Some v \<and> D cid' \<and> c_id v = cid) \<longleftrightarrow> D cid" for cid
    using assms(2)[of cid] cap_id[OF assms(1)] by auto
  then show ?thesis using set_victims[OF assms(1), of _ D]
    by (simp only: set_map set_eq_iff image_iff mem_Collect_eq Bex_def) metis
qed

lemma inv_rights_derivedI:
  assumes "\<And>cid c pid p. m_caps t cid = Some c \<Longrightarrow> c_parent c = Some pid \<Longrightarrow> m_caps t pid = Some p \<Longrightarrow>
      c_issued c \<subseteq> c_issued p"
    and "\<And>cid c. m_caps t cid = Some c \<Longrightarrow> c_rights c \<subseteq> c_issued c"
  shows "inv_rights_derived t"
  unfolding inv_rights_derived_def using assms by blast

lemma inv_rights_derived_sub:
  "inv_rights_derived s \<Longrightarrow> (\<And>cid c. m_caps t cid = Some c \<Longrightarrow> m_caps s cid = Some c) \<Longrightarrow> inv_rights_derived t"
  unfolding inv_rights_derived_def by blast

definition all_lost :: "cap list \<Rightarrow> (cap \<times> right set) list" where
  "all_lost cs = map (\<lambda>v. (v, c_rights v)) cs"

lemma cleanups_all_lost: "cleanups (all_lost cs) s = fold (\<lambda>v. cleanup_one v (c_rights v)) cs s"
  unfolding all_lost_def by (induction cs arbitrary: s) simp_all

text \<open>Delete the capabilities in \<open>D\<close>, which contains everything derived from its members.\<close>

lemma delete_loss:
  assumes base: "base_inv s"
    and live: "\<And>cid. D cid \<Longrightarrow> \<exists>c. m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd"
    and up: "\<And>cid c pid. m_caps s cid = Some c \<Longrightarrow> c_parent c = Some pid \<Longrightarrow> D pid \<Longrightarrow> D cid"
  shows "loss s (\<lambda>cid. if D cid then None else m_caps s cid) (all_lost (victims s D))"
proof -
  note wf = base_invD(1)[OF base]
  let ?K = "\<lambda>cid. if D cid then None else m_caps s cid"
  have "?K pid \<noteq> None" if "?K cid = Some c" "c_parent c = Some pid" for cid c pid
  proof -
    have c: "\<not> D cid" "m_caps s cid = Some c" using that(1) by (auto split: if_splits)
    then have "\<not> D pid" using up that(2) by blast
    then show ?thesis using cap_parent[OF wf c(2) that(2)] by auto
  qed
  moreover have "\<exists>(v, r) \<in> set (all_lost (victims s D)). x \<in> r \<and> c_obj v = c_obj c \<and>
      c_holder v = c_holder c \<and> c_badge v = c_badge c"
    if "m_caps s cid = Some c" "x \<in> c_rights c" "\<forall>c'. ?K cid = Some c' \<longrightarrow> x \<notin> c_rights c'" for cid c x
  proof -
    have "D cid" using that by (metis (full_types))
    then have "c \<in> set (victims s D)" using that(1) set_victims[OF wf] by blast
    then show ?thesis using that(2) by (auto simp: all_lost_def)
  qed
  moreover have "caps_fewer s (s\<lparr>m_caps := ?K\<rparr>)"
    by (auto simp: caps_fewer_def split: if_splits)
  moreover have "inv_rights_derived (s\<lparr>m_caps := ?K\<rparr>)"
    by (rule inv_rights_derived_sub[OF base_invD(4)[OF base]]) (simp split: if_splits)
  moreover have "?K cid = Some c" if "m_caps s cid = Some c" "c_holder c = monitor_pd" for cid c
    using that live[of cid] by auto
  ultimately show ?thesis unfolding loss_def by blast
qed

lemma lossI:
  assumes "caps_fewer s (s\<lparr>m_caps := K\<rparr>)" "inv_rights_derived (s\<lparr>m_caps := K\<rparr>)"
    and "\<And>cid c pid. K cid = Some c \<Longrightarrow> c_parent c = Some pid \<Longrightarrow> K pid \<noteq> None"
    and "\<And>cid c. m_caps s cid = Some c \<Longrightarrow> c_holder c = monitor_pd \<Longrightarrow> K cid = Some c"
    and "\<And>cid c x. m_caps s cid = Some c \<Longrightarrow> x \<in> c_rights c \<Longrightarrow> \<forall>c'. K cid = Some c' \<longrightarrow> x \<notin> c_rights c' \<Longrightarrow>
      \<exists>(v, r) \<in> set vs. x \<in> r \<and> c_obj v = c_obj c \<and> c_holder v = c_holder c \<and> c_badge v = c_badge c"
  shows "loss s K vs"
  unfolding loss_def by (intro conjI allI impI; (elim conjE)?; rule assms; assumption)

lemma loss_accounts:
  assumes "loss s K vs" "m_caps s cid = Some c" "x \<in> c_rights c" "\<And>c'. K cid = Some c' \<Longrightarrow> x \<notin> c_rights c'"
  shows "\<exists>(v, r) \<in> set vs. x \<in> r \<and> c_obj v = c_obj c \<and> c_holder v = c_holder c \<and> c_badge v = c_badge c"
  using assms unfolding loss_def by blast

lemma bex_append: "\<exists>a \<in> set as. P a \<Longrightarrow> \<exists>a \<in> set (as @ bs). P a"
  by auto

text \<open>
  Delete the capabilities in \<open>D\<close> and take rights from one other. If it is issued with less,
  \<open>D\<close> must contain everything derived from it.
\<close>

lemma change_loss:
  assumes base: "base_inv s"
    and live: "\<And>cid. D cid \<Longrightarrow> \<exists>c. m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd"
    and up: "\<And>cid c pid. m_caps s cid = Some c \<Longrightarrow> c_parent c = Some pid \<Longrightarrow> D pid \<Longrightarrow> D cid"
    and r: "m_caps s root = Some r" "c_holder r \<noteq> monitor_pd" "\<not> D root"
    and r': "fewer r r'" "c_rights r' \<subseteq> c_issued r'" "c_issued r' \<subseteq> c_issued r"
    and children: "\<And>cid c. m_caps s cid = Some c \<Longrightarrow> c_parent c = Some root \<Longrightarrow>
      D cid \<or> c_issued r' = c_issued r"
  shows "loss s ((\<lambda>cid. if D cid then None else m_caps s cid)(root \<mapsto> r'))
    (all_lost (victims s D) @ [(r', c_rights r - c_rights r')])"
proof -
  note wf = base_invD(1)[OF base]
  let ?M = "\<lambda>cid. if D cid then None else m_caps s cid"
  let ?K = "?M(root \<mapsto> r')"
  have del0: "loss s ?M (all_lost (victims s D))" by (rule delete_loss[OF base live up])
  note del = del0[unfolded loss_def]
  have derived0: "inv_rights_derived s" using base_invD(4)[OF base] .
  have "caps_fewer s (s\<lparr>m_caps := ?K\<rparr>)"
    using r(1) r'(1) by (auto simp: caps_fewer_def)
  moreover have "inv_rights_derived (s\<lparr>m_caps := ?K\<rparr>)"
  proof -
    have "c_issued c \<subseteq> c_issued p"
      if c: "m_caps (s\<lparr>m_caps := ?K\<rparr>) cid = Some c" and par: "c_parent c = Some pid"
        and p: "m_caps (s\<lparr>m_caps := ?K\<rparr>) pid = Some p" for cid c pid p
    proof -
      obtain c0 where c0: "m_caps s cid = Some c0" "c_parent c0 = Some pid" "c_issued c \<subseteq> c_issued c0"
        using c par r(1) r' by (cases "cid = root") (auto simp: fewer_def split: if_splits)
      obtain p0 where p0: "m_caps s pid = Some p0" "pid \<noteq> root \<longrightarrow> p0 = p"
        using p r(1) by (cases "pid = root") (auto split: if_splits)
      have le: "c_issued c0 \<subseteq> c_issued p0" using derived0 c0 p0(1) unfolding inv_rights_derived_def by blast
      show ?thesis
      proof (cases "pid = root")
        case True
        then have "cid \<noteq> root" using cap_parent[OF wf c0(1,2)] by blast
        then have "\<not> D cid" using c by (auto split: if_splits)
        then have "c_issued r' = c_issued r" using children c0 True by blast
        then show ?thesis using le c0(3) p p0(1) r(1) True by auto
      next
        case False
        then show ?thesis using le c0(3) p0(2) by blast
      qed
    qed
    moreover have "c_rights c \<subseteq> c_issued c" if "m_caps (s\<lparr>m_caps := ?K\<rparr>) cid = Some c" for cid c
      using that r'(2) derived0 unfolding inv_rights_derived_def by (auto split: if_splits)
    ultimately show ?thesis by (rule inv_rights_derivedI)
  qed
  moreover have "?K pid \<noteq> None" if c: "?K cid = Some c" and par: "c_parent c = Some pid" for cid c pid
  proof (cases "cid = root")
    case True
    then have pr: "c_parent r = Some pid" using c par r'(1) by (simp add: fewer_def)
    obtain p where "m_caps s pid = Some p" using cap_parent[OF wf r(1) pr] .
    moreover have "\<not> D pid" using up[OF r(1) pr] r(3) by blast
    ultimately show ?thesis by simp
  next
    case False
    then have "?M cid = Some c" using c by simp
    then have "?M pid \<noteq> None" using del par by blast
    then show ?thesis by (simp split: if_splits)
  qed
  moreover have "?K cid = Some c" if "m_caps s cid = Some c" "c_holder c = monitor_pd" for cid c
    using that r live[of cid] by auto
  moreover have "\<exists>(v, q) \<in> set (all_lost (victims s D) @ [(r', c_rights r - c_rights r')]).
      x \<in> q \<and> c_obj v = c_obj c \<and> c_holder v = c_holder c \<and> c_badge v = c_badge c"
    if c: "m_caps s cid = Some c" "x \<in> c_rights c" and no: "\<forall>c'. ?K cid = Some c' \<longrightarrow> x \<notin> c_rights c'" for cid c x
  proof (cases "cid = root")
    case True
    then show ?thesis using c no r(1) r'(1) by (auto simp: fewer_def)
  next
    case False
    then have keep: "x \<notin> c_rights c'" if "?M cid = Some c'" for c' using no that by simp
    show ?thesis by (rule bex_append[OF loss_accounts[OF del0 c keep]])
  qed
  ultimately show ?thesis by (rule lossI)
qed

lemma descends_up:
  "m_caps s cid = Some c \<Longrightarrow> c_parent c = Some pid \<Longrightarrow> descends s pid root \<Longrightarrow> descends s cid root"
  by (rule descends_step)

lemma tree_live:
  assumes "wf_state s" "m_caps s root = Some r" "c_holder r \<noteq> monitor_pd" "descends s cid root"
  shows "\<exists>c. m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd"
  using descends_live[OF assms(4)] descends_holder[OF assms(1,4) _ assms(2,3)] by blast

lemma revoke_tree_eq:
  assumes "wf_state s"
  shows "revoke_tree root s = cleanups (all_lost (victims s (\<lambda>cid. descends s cid root)))
    (s\<lparr>m_caps := \<lambda>cid. if descends s cid root then None else m_caps s cid\<rparr>)"
proof -
  let ?D = "\<lambda>cid. descends s cid root"
  have v: "filter (\<lambda>c. descends_b (m_caps s) (c_id c) root) (live_caps s) = victims s ?D"
    by (simp add: victims_def descends_b_iff[OF assms])
  have ids: "set (map c_id (victims s ?D)) = {cid. ?D cid}"
    by (rule set_victim_ids[OF assms]) (use descends_live in blast)
  have "delete_map_keys (map c_id (victims s ?D)) (m_caps s) = (\<lambda>cid. if ?D cid then None else m_caps s cid)"
    by (intro ext) (simp only: delete_map_keys_apply ids mem_Collect_eq)
  then show ?thesis
    unfolding revoke_tree_def delete_caps_def Let_def v cleanups_all_lost by simp
qed

lemma revoke_loss:
  assumes "base_inv s" "m_caps s root = Some r" "c_holder r \<noteq> monitor_pd"
  shows "loss s (\<lambda>cid. if descends s cid root then None else m_caps s cid)
    (all_lost (victims s (\<lambda>cid. descends s cid root)))"
  using tree_live[OF base_invD(1)[OF assms(1)] assms(2,3)] descends_up
  by (intro delete_loss[OF assms(1)]) blast+

lemma narrow_cap_eq:
  fixes rs
  assumes wf: "wf_state s" and c: "m_caps s (c_id c) = Some c"
  defines "D \<equiv> \<lambda>cid. cid \<noteq> c_id c \<and> descends s cid (c_id c)"
    and "c' \<equiv> c\<lparr>c_rights := c_rights c \<inter> rs, c_issued := rs\<rparr>"
  shows "narrow_cap c rs s = cleanups (all_lost (victims s D) @ [(c', c_rights c - c_rights c')])
    (s\<lparr>m_caps := (\<lambda>cid. if D cid then None else m_caps s cid)(c_id c \<mapsto> c')\<rparr>)"
proof -
  have v: "filter (\<lambda>v. c_id v \<noteq> c_id c \<and> descends_b (m_caps s) (c_id v) (c_id c)) (live_caps s) = victims s D"
    by (simp add: victims_def descends_b_iff[OF wf] D_def)
  have ids: "set (map c_id (victims s D)) = {cid. D cid}"
    by (rule set_victim_ids[OF wf]) (use descends_live in \<open>auto simp: D_def\<close>)
  have k: "delete_map_keys (map c_id (victims s D)) (m_caps s) = (\<lambda>cid. if D cid then None else m_caps s cid)"
    by (intro ext) (simp only: delete_map_keys_apply ids mem_Collect_eq)
  have r: "c_rights c - c_rights c' = c_rights c - rs" by (auto simp: c'_def)
  show ?thesis
    unfolding narrow_cap_def Let_def v k cleanups_append cleanups_all_lost r
    by (cases "c_rights c - rs = {}") (simp_all add: c'_def Diff_eq_empty_iff[THEN iffD2])
qed

lemma narrow_loss:
  fixes rs
  assumes base: "base_inv s" and c: "m_caps s (c_id c) = Some c" "c_holder c \<noteq> monitor_pd"
    and rs: "rs \<subseteq> c_issued c"
  defines "D \<equiv> \<lambda>cid. cid \<noteq> c_id c \<and> descends s cid (c_id c)"
    and "c' \<equiv> c\<lparr>c_rights := c_rights c \<inter> rs, c_issued := rs\<rparr>"
  shows "loss s ((\<lambda>cid. if D cid then None else m_caps s cid)(c_id c \<mapsto> c'))
    (all_lost (victims s D) @ [(c', c_rights c - c_rights c')])"
proof (rule change_loss[OF base _ _ c])
  note wf = base_invD(1)[OF base]
  show "\<exists>c. m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd" if "D cid" for cid
    using that tree_live[OF wf c] by (simp add: D_def)
  show "D cid" if d: "m_caps s cid = Some d" "c_parent d = Some pid" "D pid" for cid d pid
  proof -
    have "descends s cid (c_id c)" using d descends_up[of s cid d pid] by (simp add: D_def)
    moreover have "pid < cid" "c_id c \<le> pid"
      using cap_parent[OF wf d(1,2)] descends_le[OF wf, of pid "c_id c"] d(3) by (auto simp: D_def)
    ultimately show ?thesis by (simp add: D_def)
  qed
  show "D cid \<or> c_issued c' = c_issued c" if d: "m_caps s cid = Some d" "c_parent d = Some (c_id c)" for cid d
    using descends_up[OF d descends_refl[of s, OF c(1)]] cap_parent[OF wf d] by (auto simp: D_def)
qed (use rs in \<open>auto simp: D_def c'_def fewer_def\<close>)

section \<open>Raising a taint\<close>

lemma cut_cap_eq:
  "cut_cap c s = cleanups [(c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>, c_rights c \<inter> {Write, Call})]
    (s\<lparr>m_caps := (m_caps s)(c_id c \<mapsto> c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>)\<rparr>)"
  by (simp add: cut_cap_def Let_def)

lemma cut_loss:
  assumes base: "base_inv s" and c: "m_caps s (c_id c) = Some c" "c_holder c \<noteq> monitor_pd"
  shows "loss s ((m_caps s)(c_id c \<mapsto> c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>))
    [(c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>, c_rights c \<inter> {Write, Call})]"
proof -
  let ?c' = "c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>"
  have "c_rights c - {Write, Call} \<subseteq> c_issued c"
    using base_invD(4)[OF base] c(1) unfolding inv_rights_derived_def by blast
  then have "loss s ((\<lambda>cid. if False then None else m_caps s cid)(c_id c \<mapsto> ?c'))
      (all_lost (victims s (\<lambda>_. False)) @ [(?c', c_rights c - c_rights ?c')])"
    by (intro change_loss[OF base _ _ c]) (auto simp: fewer_def)
  moreover have "victims s (\<lambda>_. False) = []" by (simp add: victims_def)
  moreover have "c_rights c - c_rights ?c' = c_rights c \<inter> {Write, Call}" by auto
  ultimately show ?thesis by (simp add: all_lost_def)
qed

text \<open>Domains may be added, and taints may rise.\<close>

definition pds_grow :: "(pd_id \<rightharpoonup> pd_state) \<Rightarrow> (pd_id \<rightharpoonup> pd_state) \<Rightarrow> bool" where
  "pds_grow P Q \<equiv>
    (\<forall>pn p. P pn = Some p \<longrightarrow> (\<exists>q. Q pn = Some q \<and> p_slots q = p_slots p \<and> p_taint p \<subseteq> p_taint q)) \<and>
    (\<forall>pn q. Q pn = Some q \<longrightarrow> p_name q = pn \<and> p_running q)"

lemma pds_grow_taint:
  assumes grow: "pds_grow P Q" and pd: "Q p = Some pd"
  shows "pds_grow P (Q(p \<mapsto> pd\<lparr>p_taint := p_taint pd \<union> l\<rparr>))" (is "pds_grow P ?R")
  unfolding pds_grow_def
proof (rule conjI; intro allI impI)
  fix pn q assume "P pn = Some q"
  then obtain q' where "Q pn = Some q'" "p_slots q' = p_slots q" "p_taint q \<subseteq> p_taint q'"
    using grow unfolding pds_grow_def by blast
  then show "\<exists>q'. ?R pn = Some q' \<and> p_slots q' = p_slots q \<and> p_taint q \<subseteq> p_taint q'"
    using pd by (cases "pn = p") auto
next
  fix pn q assume "?R pn = Some q"
  moreover have "p_name q' = pn \<and> p_running q'" if "Q pn = Some q'" for q'
    using grow that unfolding pds_grow_def by blast
  ultimately show "p_name q = pn \<and> p_running q" using pd by (cases "pn = p") auto
qed

lemma grow_base:
  assumes base: "base_inv s" and grow: "pds_grow (m_pds s) Q"
  shows "base_inv (s\<lparr>m_pds := Q\<rparr>)"
proof -
  let ?t = "s\<lparr>m_pds := Q\<rparr>"
  note wf = base_invD(1)[OF base]
  have dom: "Q pn \<noteq> None" "next_slot ?t pn = next_slot s pn" if "m_pds s pn \<noteq> None" for pn
    using grow that unfolding pds_grow_def next_slot_def by fastforce+
  have "wf_cap ?t cid c" if "m_caps s cid = Some c" for cid c
  proof -
    have w: "wf_cap s cid c" using wf_capD[OF wf that] .
    then have "m_pds s (c_holder c) \<noteq> None" by (simp add: wf_cap_def)
    then show ?thesis using w dom[of "c_holder c"] unfolding wf_cap_def by simp
  qed
  moreover have "wf_obj ?t oid ob" if "m_objects s oid = Some ob" for oid ob
    using wf_objD[OF wf that] dom(1) unfolding wf_obj_def by auto
  ultimately have "wf_state ?t"
    using wf dom grow unfolding wf_state_parts pds_grow_def by simp
  moreover have d: "descends ?t = descends s"
    by (intro ext iffI; rule descends_mono; auto)
  moreover have rw: "has_rw_cap ?t = has_rw_cap s" by (rule has_rw_cong) simp_all
  moreover have "inv_cdt_revocable ?t = inv_cdt_revocable s"
    unfolding inv_cdt_revocable_def d by simp
  moreover have "inv_badge_unique ?t = inv_badge_unique s"
    unfolding inv_badge_unique_def same_subtree_def d by simp
  moreover have "inv_rights_derived ?t = inv_rights_derived s"
    unfolding inv_rights_derived_def by simp
  moreover have "inv_buffer_mapped ?t = inv_buffer_mapped s" "inv_holder_mapped ?t = inv_holder_mapped s"
    unfolding inv_buffer_mapped_def inv_holder_mapped_def rw by simp_all
  moreover have "inv_single_client ?t = inv_single_client s"
    unfolding inv_single_client_def by simp
  ultimately show ?thesis using base unfolding base_inv_def by blast
qed

lemma grow_settled:
  assumes st: "settled s t" and grow: "pds_grow (m_pds t) Q"
  shows "settled s (t\<lparr>m_pds := Q\<rparr>)"
proof -
  let ?u = "t\<lparr>m_pds := Q\<rparr>"
  have "taint_of t h \<subseteq> taint_of ?u h" for h
  proof (cases "m_pds t h")
    case (Some p)
    then obtain q where "Q h = Some q" "p_taint p \<subseteq> p_taint q" using grow unfolding pds_grow_def by blast
    then show ?thesis using Some by (simp add: taint_of_def)
  qed (simp add: taint_of_def)
  moreover have "has_rw_cap ?u = has_rw_cap t" "has_badge_right ?u = has_badge_right t"
    by (rule has_rw_cong has_badge_cong; simp)+
  moreover have "lost c ?u = lost c t" for c by (simp add: lost_def)
  ultimately have "cleaned c ?u" if "cleaned c t" for c
    using that unfolding cleaned_def by simp (meson subset_trans)
  then show ?thesis
    using st grow_base[OF settledD(1)[OF st] grow]
    by (simp add: settled_def objs_sim_def caps_fewer_def)
qed

lemma ensure_grow:
  assumes "wf_state s"
  obtains Q where "ensure_pd p s = s\<lparr>m_pds := Q\<rparr>" "pds_grow (m_pds s) Q" "Q p \<noteq> None"
    "\<And>q pd. m_pds s q = Some pd \<Longrightarrow> Q q = Some pd"
    "\<And>q. m_pds s q = None \<Longrightarrow> Q q = None \<or> q = p \<and> Q q = Some \<lparr>p_name = p, p_taint = {}, p_running = True, p_slots = 0\<rparr>"
proof (cases "m_pds s p")
  case None
  let ?Q = "(m_pds s)(p \<mapsto> \<lparr>p_name = p, p_taint = {}, p_running = True, p_slots = 0\<rparr>)"
  show ?thesis
    by (rule that[of ?Q]) (use assms None in \<open>auto simp: ensure_pd_def pds_grow_def wf_state_parts\<close>)
next
  case (Some pd)
  show ?thesis
    by (rule that[of "m_pds s"]) (use assms Some in \<open>auto simp: ensure_pd_def pds_grow_def wf_state_parts\<close>)
qed

lemma taint_of_ensure: "taint_of (ensure_pd p s) = taint_of s"
  and next_slot_ensure: "next_slot (ensure_pd p s) q = next_slot s q"
  by (auto simp: ensure_pd_def taint_of_def next_slot_def fun_eq_iff split: option.split)

lemma ensure_pd_same [simp]:
  "m_caps (ensure_pd p s) = m_caps s" "m_objects (ensure_pd p s) = m_objects s"
  "m_originals (ensure_pd p s) = m_originals s" "m_next_id (ensure_pd p s) = m_next_id s"
  by (simp_all add: ensure_pd_def split: option.split)

lemma ensure_pd_core:
  assumes "core_inv s"
  shows "core_inv (ensure_pd p s)"
proof -
  note base = core_base[OF assms] and flow = core_flow[OF assms]
  obtain Q where Q: "ensure_pd p s = s\<lparr>m_pds := Q\<rparr>" "pds_grow (m_pds s) Q"
    "\<And>q pd. m_pds s q = Some pd \<Longrightarrow> Q q = Some pd"
    using ensure_grow[OF base_invD(1)[OF base], of p] by metis
  have "inv_flow_admissible (ensure_pd p s)"
    unfolding inv_flow_admissible_def
  proof (intro allI impI, elim conjE)
    fix cid c ob pd
    assume c: "m_caps (ensure_pd p s) cid = Some c" "c_holder c \<noteq> monitor_pd"
      "m_objects (ensure_pd p s) (c_obj c) = Some ob" "m_pds (ensure_pd p s) (c_holder c) = Some pd"
      "Write \<in> c_rights c \<or> Call \<in> c_rights c"
    then have "m_caps s cid = Some c" by simp
    then obtain pd0 where "m_pds s (c_holder c) = Some pd0"
      using wf_capD[OF base_invD(1)[OF base]] unfolding wf_cap_def by blast
    then show "admits ob (p_taint pd)"
      using flow c Q unfolding inv_flow_admissible_def by simp
  qed
  then show ?thesis using grow_base[OF base Q(2)] Q(1) by (simp add: core_inv_def)
qed

text \<open>The cut-off loop, after it has looked at the capabilities below \<open>n\<close>.\<close>

lemma cut_loop:
  fixes l
  assumes s: "base_inv s" and st: "settled s t" and pd: "pd \<noteq> monitor_pd"
  defines "u \<equiv> \<lambda>n. fold (taint_cut_one pd l) [0..<n] t"
  shows "settled s (u n) \<and> settled t (u n) \<and> m_pds (u n) = m_pds t \<and> m_next_id (u n) = m_next_id t \<and>
    m_originals (u n) = m_originals t \<and>
    (\<forall>cid c. m_caps t cid = Some c \<and> c_holder c \<noteq> pd \<longrightarrow> m_caps (u n) cid = Some c) \<and>
    (\<forall>cid c ob. m_caps (u n) cid = Some c \<and> c_holder c = pd \<and> cid < n \<and>
      m_objects (u n) (c_obj c) = Some ob \<and> (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<longrightarrow> admits ob l)"
proof (induction n)
  case 0
  then show ?case using st settled_refl[OF settledD(1)[OF st]] by (simp add: u_def)
next
  case (Suc n)
  let ?v = "u n"
  have step: "u (Suc n) = taint_cut_one pd l n ?v" by (simp add: u_def)
  have t: "base_inv t" using settledD(1)[OF st] .
  have base: "base_inv ?v" using Suc.IH settledD(1) by blast
  show ?case
  proof (cases "\<exists>c ob. m_caps ?v n = Some c \<and> c_holder c = pd \<and> (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and>
      m_objects ?v (c_obj c) = Some ob \<and> \<not> admits ob l")
    case False
    then have eq: "u (Suc n) = ?v" unfolding step taint_cut_one_def by (auto split: option.split)
    have "admits ob l" if "m_caps ?v cid = Some c" "c_holder c = pd" "cid < Suc n"
      "m_objects ?v (c_obj c) = Some ob" "Write \<in> c_rights c \<or> Call \<in> c_rights c" for cid c ob
    proof (cases "cid = n")
      case True
      then show ?thesis using False that by blast
    next
      case False
      then have "cid < n" using that(3) by simp
      then show ?thesis using Suc.IH that by blast
    qed
    then show ?thesis unfolding eq using Suc.IH by blast
  next
    case True
    then obtain c ob where c: "m_caps ?v n = Some c" "c_holder c = pd" "Write \<in> c_rights c \<or> Call \<in> c_rights c"
      "m_objects ?v (c_obj c) = Some ob" "\<not> admits ob l" by blast
    have id: "c_id c = n" using cap_id[OF base_invD(1)[OF base] c(1)] .
    have w: "u (Suc n) = cut_cap c ?v" unfolding step taint_cut_one_def using c by simp
    let ?c' = "c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>"
    have live: "m_caps ?v (c_id c) = Some c" "c_holder c \<noteq> monitor_pd" using c id pd by auto
    note loss = cut_loss[OF base live] cut_cap_eq
    have "settled s (cut_cap c ?v)" "settled t (cut_cap c ?v)"
      using settled_loss[OF s _ loss] settled_loss[OF t _ loss] Suc.IH by blast+
    moreover have caps: "m_caps (cut_cap c ?v) = (m_caps ?v)(n \<mapsto> ?c')"
      by (simp add: cut_cap_eq id)
    moreover have "m_pds (cut_cap c ?v) = m_pds t" "m_next_id (cut_cap c ?v) = m_next_id t"
        "m_originals (cut_cap c ?v) = m_originals t"
      using Suc.IH by (simp_all add: cut_cap_eq)
    moreover have "admits ob' l"
      if d: "m_caps (cut_cap c ?v) cid = Some d" "c_holder d = pd" "cid < Suc n"
        "m_objects (cut_cap c ?v) (c_obj d) = Some ob'" "Write \<in> c_rights d \<or> Call \<in> c_rights d" for cid d ob'
    proof -
      have "cid \<noteq> n" using d(1,5) caps by auto
      then have "m_caps ?v cid = Some d" "cid < n" using d(1,3) caps by auto
      moreover obtain ob0 where "m_objects ?v (c_obj d) = Some ob0" "sim ob0 ob'"
        using objs_simD[OF loss_objs[OF base loss] d(4)] .
      ultimately show ?thesis using Suc.IH d(2,5) sim_admits by metis
    qed
    moreover have "m_caps (cut_cap c ?v) cid = Some d" if "m_caps t cid = Some d" "c_holder d \<noteq> pd" for cid d
      using that Suc.IH caps c(1,2) by (metis fun_upd_other option.inject)
    ultimately show ?thesis unfolding w by blast
  qed
qed

lemma taint_cuts_pds: "m_pds (fold (taint_cut_one p l) is s) = m_pds s"
proof (induction "is" arbitrary: s)
  case (Cons i "is")
  have "m_pds (taint_cut_one p l i s) = m_pds s"
    by (simp add: taint_cut_one_def cut_cap_def Let_def split: option.split)
  then show ?case using Cons.IH by simp
qed simp

lemma do_taint_facts:
  assumes s: "base_inv s" and st: "settled s t"
  shows "settled s (do_taint p l t)" (is ?settled)
    and "inv_flow_admissible t \<Longrightarrow> inv_flow_admissible (do_taint p l t)" (is "_ \<Longrightarrow> ?flow")
    and "m_caps t cid = Some c \<Longrightarrow> c_holder c \<noteq> p \<Longrightarrow> m_caps (do_taint p l t) cid = Some c" (is "_ \<Longrightarrow> _ \<Longrightarrow> ?others")
proof -
  note t = settledD(1)[OF st]
  have refl: "do_taint p l t = t" if "p = monitor_pd" using that by (simp add: do_taint_def)
  obtain Q where Q: "ensure_pd p t = t\<lparr>m_pds := Q\<rparr>" "pds_grow (m_pds t) Q" "Q p \<noteq> None"
    using ensure_grow[OF base_invD(1)[OF t], of p] by metis
  then obtain pd where pd: "Q p = Some pd" by blast
  let ?l = "p_taint pd \<union> l"
  let ?R = "Q(p \<mapsto> pd\<lparr>p_taint := ?l\<rparr>)"
  let ?t2 = "t\<lparr>m_pds := ?R\<rparr>"
  let ?u = "fold (taint_cut_one p ?l) [0..<m_next_id t] ?t2"
  have eq: "do_taint p l t = (if p = monitor_pd then t else if l \<subseteq> p_taint pd then ensure_pd p t else ?u)"
    using Q(1) pd by (simp add: do_taint_def Let_def)
  have grow: "pds_grow (m_pds t) ?R" by (rule pds_grow_taint[OF Q(2) pd])
  note loop = cut_loop[OF s grow_settled[OF st grow], of p ?l "m_next_id t"]
  have ens: "settled s (ensure_pd p t)" using grow_settled[OF st Q(2)] Q(1) by simp
  show ?settled using st ens loop unfolding eq by simp
  show ?others if "m_caps t cid = Some c" "c_holder c \<noteq> p"
    using that loop unfolding eq by simp
  show ?flow if flow: "inv_flow_admissible t"
  proof -
    have "inv_flow_admissible (ensure_pd p t)"
      using ensure_pd_core[of t p] t flow by (simp add: core_inv_def)
    moreover have "inv_flow_admissible ?u" if p: "p \<noteq> monitor_pd"
      unfolding inv_flow_admissible_def
    proof (intro allI impI, elim conjE)
      fix cid c ob d
      assume c: "m_caps ?u cid = Some c" "c_holder c \<noteq> monitor_pd" "m_objects ?u (c_obj c) = Some ob"
        "m_pds ?u (c_holder c) = Some d" "Write \<in> c_rights c \<or> Call \<in> c_rights c"
      have base: "base_inv ?u" using loop p settledD(1) by blast
      show "admits ob (p_taint d)"
      proof (cases "c_holder c = p")
        case True
        have "cid < m_next_id t" using cap_bound[OF base_invD(1)[OF base] c(1)] loop p by simp
        moreover have "p_taint d = ?l"
        proof -
          have "m_pds ?u = ?R" using loop p by simp
          then have "?R p = Some d" using c(4) True by metis
          then show ?thesis by auto
        qed
        ultimately show ?thesis using loop p c True by auto
      next
        case False
        have rel: "caps_fewer ?t2 ?u" "objs_sim ?t2 ?u" using loop p settledD(2,3) by blast+
        obtain c0 where c0: "m_caps ?t2 cid = Some c0" "fewer c0 c" using caps_fewerD[OF rel(1) c(1)] .
        obtain ob0 where ob0: "m_objects ?t2 (c_obj c) = Some ob0" "sim ob0 ob" using objs_simD[OF rel(2) c(3)] .
        have "m_pds (ensure_pd p t) (c_holder c) = Some d" using c(4) loop p False Q(1) by simp
        then have "admits ob0 (p_taint d)"
          using \<open>inv_flow_admissible (ensure_pd p t)\<close> c0 ob0 c(2,5) unfolding inv_flow_admissible_def fewer_def
          by simp blast
        then show ?thesis using sim_admits[OF ob0(2)] by simp
      qed
    qed
    ultimately show ?thesis using flow unfolding eq by simp
  qed
qed

lemma do_taint_core: "core_inv s \<Longrightarrow> core_inv (do_taint p l s)"
  using do_taint_facts(1,2)[OF _ settled_refl] settledD(1) unfolding core_inv_def by blast

lemma do_taint_leaves_others:
  "\<lbrakk> core_inv s; m_caps s cid = Some c; c_holder c \<noteq> p \<rbrakk> \<Longrightarrow> m_caps (do_taint p l s) cid = Some c"
  using do_taint_facts(3)[OF _ settled_refl] unfolding core_inv_def by blast

section \<open>Changing the client of a buffer\<close>

context
  fixes s oid p t ob
  assumes core: "core_inv s" and ob: "m_objects s oid = Some ob" and t: "t = change_client oid p s"
begin

private abbreviation "keep \<equiv> insert p (server_set ob)"

lemma change_same: "m_pds t = m_pds s" "m_originals t = m_originals s" "m_next_id t = m_next_id s"
  using ob t by (simp_all add: change_client_def Let_def)

lemma change_objects:
  "m_objects t = (m_objects s)(oid \<mapsto> ob\<lparr>o_mapped := o_mapped ob \<inter> keep, o_contents := ''''\<rparr>)"
  using ob t by (simp add: change_client_def Let_def)

lemma change_caps:
  "m_caps t cid = map_option (\<lambda>c. if c_obj c = oid \<and> c_holder c \<notin> insert monitor_pd keep
    then c\<lparr>c_rights := {}\<rparr> else c) (m_caps s cid)"
  using ob t by (simp add: change_client_def Let_def)

lemma change_client_core_ctx: "core_inv t"
proof -
  note base = core_base[OF core] and flow = core_flow[OF core]
  have caps: "caps_fewer s t" by (auto simp: caps_fewer_def change_caps fewer_def)
  have objs: "objs_sim s t"
    unfolding objs_sim_def change_objects using ob by (auto simp: sim_def option.rel_refl)
  have bs: "bounded s" using wf_bounded[OF base_invD(1)[OF base]] .
  then have bt: "bounded t" using change_same(3) by (auto simp: bounded_def change_caps)
  have rw: "has_rw_cap t h o' \<longleftrightarrow> has_rw_cap s h o' \<and> \<not> (o' = oid \<and> h \<notin> insert monitor_pd keep)" for h o'
    unfolding has_rw_cap_iff[OF bs] has_rw_cap_iff[OF bt] change_caps by (fastforce split: if_splits)
  have "base_inv t"
  proof (rule lose_base[OF base caps objs change_same])
    show "m_caps t pid \<noteq> None" if c: "m_caps t cid = Some c" "c_parent c = Some pid" for cid c pid
    proof -
      obtain c0 where "m_caps s cid = Some c0" "fewer c0 c" using caps_fewerD[OF caps c(1)] .
      then show ?thesis
        using cap_parent[OF base_invD(1)[OF base], of cid c0 pid] c(2) by (auto simp: fewer_def change_caps)
    qed
    show "m_caps t cid = Some c" if "m_caps s cid = Some c" "c_holder c = monitor_pd" for cid c
      using that by (simp add: change_caps)
    show "inv_rights_derived t"
      using base_invD(4)[OF base] unfolding inv_rights_derived_def change_caps by (fastforce split: if_splits)
    show "inv_buffer_mapped t"
      using base_invD(5)[OF base] ob unfolding inv_buffer_mapped_def change_objects rw
      by (auto simp: server_set_def)
    show "inv_holder_mapped t"
      using base_invD(6)[OF base] ob unfolding inv_holder_mapped_def change_objects rw by auto
  qed
  then show ?thesis using lose_flow[OF flow caps objs change_same(1)] by (simp add: core_inv_def)
qed

end

lemma change_client_core: "core_inv s \<Longrightarrow> core_inv (change_client x p s)"
  using change_client_core_ctx[of s x] by (cases "m_objects s x") (auto simp: change_client_def)

section \<open>Issuing a capability\<close>

text \<open>
  \<open>issue\<close> is what grant, mint, declassify, copy and transfer have in common: a new child of
  the capability \<open>pid\<close>, and a mapping if it is a buffer.
\<close>

definition issue :: "pd_id \<Rightarrow> obj_id \<Rightarrow> right set \<Rightarrow> badge option \<Rightarrow> cap_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "issue h oid rs b pid s = map_buffer_if_rw h oid rs (snd (new_cap h oid rs b pid s))"

lemma fst_new_cap [simp]: "fst (new_cap h oid rs b pid s) = m_next_id s"
  by (simp add: new_cap_def Let_def)

context
  fixes s h oid rs b pid p pd ob t c
  assumes core: "core_inv s" and p: "m_caps s pid = Some p" "c_obj p = oid" and h: "h \<noteq> monitor_pd"
    and pd: "m_pds s h = Some pd" and ob: "m_objects s oid = Some ob"
    and rs: "rs \<subseteq> c_issued p"
    and admits: "Write \<in> rs \<or> Call \<in> rs \<Longrightarrow> admits ob (p_taint pd)"
    and badge: "c_holder p \<noteq> monitor_pd \<and> b = c_badge p \<or>
      m_originals s oid = Some pid \<and> set_option b \<subseteq> o_badges ob \<and>
      (\<forall>cid c. m_caps s cid = Some c \<and> c_obj c = oid \<and> b \<noteq> None \<longrightarrow> c_badge c \<noteq> b)"
    and client: "o_kind ob = Buffer \<Longrightarrow> Read \<in> rs \<or> Write \<in> rs \<Longrightarrow>
      h \<in> server_set ob \<or> o_mapped ob - server_set ob \<subseteq> {h}"
    and t: "t = issue h oid rs b pid s"
    and c: "c = \<lparr>c_id = m_next_id s, c_slot = Suc (p_slots pd), c_holder = h, c_obj = oid,
      c_rights = rs, c_issued = rs, c_badge = b, c_parent = Some pid\<rparr>"
begin

private abbreviation "n \<equiv> m_next_id s"
private abbreviation "maps \<equiv> o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs)"
private abbreviation "ob' \<equiv> ob\<lparr>o_mapped := (if maps then insert h (o_mapped ob) else o_mapped ob)\<rparr>"

lemma issue_fields:
  "m_caps t = (m_caps s)(n \<mapsto> c)" "m_pds t = (m_pds s)(h \<mapsto> pd\<lparr>p_slots := Suc (p_slots pd)\<rparr>)"
  "m_objects t = (m_objects s)(oid \<mapsto> ob')" "m_originals t = m_originals s" "m_next_id t = Suc n"
  unfolding t c using pd ob
  by (auto simp: issue_def new_cap_def map_buffer_if_rw_def next_slot_def use_slot_def Let_def fun_eq_iff)

lemma issue_base: "base_inv s"
  using core by (simp add: core_inv_def)

lemmas wf = base_invD(1)[OF issue_base]

lemma issue_old: "m_caps s cid = Some d \<Longrightarrow> cid \<noteq> n \<and> m_caps t cid = Some d"
  using cap_fresh[OF wf] issue_fields(1) by (cases "cid = n") auto

lemma issue_pid: "pid \<noteq> n" "pid < n"
  using issue_old[OF p(1)] cap_bound[OF wf p(1)] by auto

lemma issue_descends: "descends s x y \<Longrightarrow> descends t x y"
  using descends_mono[of s t] issue_old by blast

lemma issue_new_descends: "descends s pid y \<Longrightarrow> descends t n y"
  using descends_step[of t n c pid y] issue_descends issue_fields(1) c by simp

lemma issue_rw:
  "has_rw_cap t q o' \<longleftrightarrow> has_rw_cap s q o' \<or> q = h \<and> o' = oid \<and> (Read \<in> rs \<or> Write \<in> rs)"
proof -
  have bs: "bounded s" using wf_bounded[OF wf] .
  then have "bounded t" using issue_fields(1,5) by (auto simp: bounded_def less_Suc_eq)
  moreover have "(\<exists>cid d. m_caps t cid = Some d \<and> P d) \<longleftrightarrow> (\<exists>cid d. m_caps s cid = Some d \<and> P d) \<or> P c" for P
    using issue_old issue_fields(1) by (metis fun_upd_apply option.inject)
  from this[of "\<lambda>d. c_holder d = q \<and> c_obj d = o' \<and> (Read \<in> c_rights d \<or> Write \<in> c_rights d)"]
  show ?thesis
    unfolding has_rw_cap_iff[OF bs] has_rw_cap_iff[OF \<open>bounded t\<close>] using c by simp blast
qed

lemma issue_parent_original:
  assumes "m_originals s oid = Some pid"
  shows "c_holder p = monitor_pd"
  using wf_objD[OF wf ob] assms p(1) by (auto simp: wf_obj_def is_original_def)

lemma issue_slots:
  "next_slot t q = (if q = h then Suc (Suc (p_slots pd)) else next_slot s q)" "next_slot s h = Suc (p_slots pd)"
  using issue_fields(2) pd by (auto simp: next_slot_def)

lemma issue_badge_ok: "set_option b \<subseteq> o_badges ob"
  using badge cap_object[OF wf p(1)] p(2) ob by (metis option.inject)

lemma issue_wf: "wf_state t"
proof -
  have "wf_cap t cid d" if d: "m_caps t cid = Some d" for cid d
  proof (cases "cid = n")
    case True
    then have dc: "d = c" using d issue_fields(1) by simp
    have "cid' = n" if "m_caps t cid' = Some c'" "c_holder c' = h" "c_slot c' = Suc (p_slots pd)" for cid' c'
    proof (rule ccontr)
      assume "cid' \<noteq> n"
      then have "m_caps s cid' = Some c'" using that issue_fields(1) by simp
      then have "c_slot c' < next_slot s h" using wf_capD[OF wf] that(2) unfolding wf_cap_def by blast
      then show False using that(3) issue_slots(2) by simp
    qed
    moreover have "\<exists>q. m_caps t pid = Some q \<and> c_obj q = oid \<and> (c_holder q \<noteq> monitor_pd \<longrightarrow> b = c_badge q)"
      using issue_old[OF p(1)] p(2) badge issue_parent_original by auto
    moreover have "c_id c = n" "c_holder c = h" "c_obj c = oid" "c_slot c = Suc (p_slots pd)" "c_badge c = b"
      "c_parent c = Some pid" using c by simp_all
    moreover have "m_pds t h \<noteq> None" "\<exists>o1. m_objects t oid = Some o1 \<and> set_option b \<subseteq> o_badges o1"
      "next_slot t h = Suc (Suc (p_slots pd))" "m_next_id t = Suc n"
      using issue_fields(2,3,5) issue_badge_ok issue_slots(1) by simp_all
    ultimately show ?thesis unfolding wf_cap_def dc True using h issue_pid by simp
  next
    case False
    then have d': "m_caps s cid = Some d" using d issue_fields(1) by simp
    have w: "wf_cap s cid d" using wf_capD[OF wf d'] .
    have slot: "c_slot d < next_slot s (c_holder d)" using w by (simp add: wf_cap_def)
    have "cid' = cid" if c': "m_caps t cid' = Some c'" "c_holder c' = c_holder d" "c_slot c' = c_slot d" for cid' c'
    proof (cases "cid' = n")
      case True
      then have "c' = c" using c'(1) issue_fields(1) by simp
      then show ?thesis using c'(2,3) c slot issue_slots(2) by auto
    next
      case False
      then show ?thesis using w c' issue_fields(1) unfolding wf_cap_def by simp
    qed
    moreover have "\<exists>o'. m_objects t (c_obj d) = Some o' \<and> set_option (c_badge d) \<subseteq> o_badges o'"
    proof -
      obtain o1 where "m_objects s (c_obj d) = Some o1" "set_option (c_badge d) \<subseteq> o_badges o1"
        using cap_object[OF wf d'] .
      then show ?thesis using ob issue_fields(3) by (cases "c_obj d = oid") simp_all
    qed
    moreover have "c_slot d < next_slot t (c_holder d)" using slot issue_slots by auto
    moreover have "\<exists>q. m_caps t pid' = Some q \<and> c_obj q = c_obj d \<and>
        (c_holder q \<noteq> monitor_pd \<longrightarrow> c_badge d = c_badge q)" if par: "c_parent d = Some pid'" for pid'
      using cap_parent[OF wf d' par] issue_old by metis
    ultimately show ?thesis using w issue_fields(2,5) unfolding wf_cap_def by auto
  qed
  moreover have "wf_obj t x o'" if o': "m_objects t x = Some o'" for x o'
  proof -
    obtain o0 where o0: "m_objects s x = Some o0" "o_name o' = o_name o0" "o_kind o' = o_kind o0"
      "o_clearance o' = o_clearance o0" "o_server o' = o_server o0"
      using o' ob issue_fields(3) by (cases "x = oid") auto
    have w: "wf_obj s x o0" using wf_objD[OF wf o0(1)] .
    then obtain orig oc where "m_originals s x = Some orig" "m_caps s orig = Some oc" "is_original x oc"
      unfolding wf_obj_def by blast
    then show ?thesis using w o0 issue_old[of orig oc] issue_fields(2,4) unfolding wf_obj_def by auto
  qed
  ultimately show ?thesis
    using wf issue_fields(2,3,4,5) pd unfolding wf_state_parts by auto
qed

lemma issue_subtree:
  assumes j: "m_caps s j = Some d" "c_obj d = oid" "c_badge d = b" and b: "b \<noteq> None"
  shows "same_subtree t oid n j"
proof -
  have p': "c_holder p \<noteq> monitor_pd" "c_badge p = b" using badge j b by blast+
  then obtain orig where orig: "m_originals s oid = Some orig" "descends s pid orig"
    using base_invD(2)[OF issue_base] p unfolding inv_cdt_revocable_def by blast
  have "\<exists>root r. m_caps s root = Some r \<and> c_parent r = Some orig \<and> descends s pid root \<and> descends s j root"
  proof (cases "pid = j")
    case True
    obtain oc where "m_caps s orig = Some oc" "is_original oid oc"
      using wf_objD[OF wf ob] orig(1) unfolding wf_obj_def by auto
    then have "pid \<noteq> orig" using p(1) p'(1) by (auto simp: is_original_def)
    then show ?thesis using descends_child[OF wf orig(2)] True by blast
  next
    case False
    then have "same_subtree s oid pid j"
      using base_invD(3)[OF issue_base] p j p'(2) b unfolding inv_badge_unique_def by (metis option.exhaust)
    then show ?thesis using orig(1) unfolding same_subtree_def by auto
  qed
  then show ?thesis
    using orig(1) issue_old issue_descends issue_new_descends issue_fields(4) unfolding same_subtree_def by metis
qed

lemma same_subtree_sym: "same_subtree u x i j \<Longrightarrow> same_subtree u x j i"
  unfolding same_subtree_def by blast

lemma issue_core: "core_inv t"
proof -
  note inv = base_invD[OF issue_base]
  have obj_t: "\<exists>o0. m_objects s x = Some o0 \<and> o_kind o' = o_kind o0 \<and> server_set o' = server_set o0 \<and>
      admits o' = admits o0 \<and> o_mapped o' = (if x = oid \<and> maps then insert h (o_mapped o0) else o_mapped o0)"
    if "m_objects t x = Some o'" for x o'
  proof (cases "x = oid")
    case True
    then have "o' = ob'" using that issue_fields(3) by simp
    then show ?thesis using True ob by simp
  next
    case False
    then show ?thesis using that issue_fields(3) by auto
  qed
  have "inv_cdt_revocable t"
    unfolding inv_cdt_revocable_def
  proof (intro allI impI, elim conjE)
    fix cid d assume d: "m_caps t cid = Some d" "c_holder d \<noteq> monitor_pd"
    show "\<exists>orig. m_originals t (c_obj d) = Some orig \<and> descends t cid orig"
    proof (cases "cid = n")
      case True
      have "\<exists>orig. m_originals s oid = Some orig \<and> descends s pid orig"
        using badge inv(2) p descends_refl[of s pid p] unfolding inv_cdt_revocable_def by blast
      then show ?thesis using d True issue_fields(1,4) issue_new_descends c by auto
    next
      case False
      then have "m_caps s cid = Some d" using d issue_fields(1) by simp
      then show ?thesis using inv(2) d(2) issue_descends issue_fields(4) unfolding inv_cdt_revocable_def by metis
    qed
  qed
  moreover have "inv_badge_unique t"
    unfolding inv_badge_unique_def
  proof (intro allI impI, elim conjE)
    fix i c1 j c2 x
    assume c1: "m_caps t i = Some c1" and c2: "m_caps t j = Some c2" and eq: "c_obj c1 = c_obj c2"
      and x: "c_badge c1 = Some x" "c_badge c2 = Some x"
    consider "i = j" | "i = n" "j \<noteq> n" | "i \<noteq> n" "j = n" | "i \<noteq> n" "j \<noteq> n" by blast
    then show "i = j \<or> same_subtree t (c_obj c1) i j"
    proof cases
      case 2
      then have "c1 = c" "m_caps s j = Some c2" using c1 c2 issue_fields(1) by simp_all
      then show ?thesis using issue_subtree[of j c2] eq x 2 c by simp
    next
      case 3
      then have "c2 = c" "m_caps s i = Some c1" using c1 c2 issue_fields(1) by simp_all
      then show ?thesis using issue_subtree[of i c1] same_subtree_sym eq x 3 c by simp
    next
      case 4
      then have "m_caps s i = Some c1" "m_caps s j = Some c2" using c1 c2 issue_fields(1) by simp_all
      then have "i = j \<or> same_subtree s (c_obj c1) i j" using inv(3) eq x unfolding inv_badge_unique_def by blast
      then show ?thesis using issue_old issue_descends issue_fields(4) unfolding same_subtree_def by metis
    qed simp
  qed
  moreover have "inv_rights_derived t"
  proof -
    have "c_rights d \<subseteq> c_issued d" if "m_caps t cid = Some d" for cid d
      using that inv(4) issue_fields(1) c unfolding inv_rights_derived_def by (auto split: if_splits)
    moreover have "c_issued d \<subseteq> c_issued q"
      if d: "m_caps t cid = Some d" "c_parent d = Some pid'" "m_caps t pid' = Some q" for cid d pid' q
    proof (cases "cid = n")
      case True
      then have dc: "d = c" using d(1) issue_fields(1) by simp
      then have "pid' = pid" using d(2) c by simp
      then have "q = p" using d(3) issue_old[OF p(1)] by simp
      then show ?thesis using dc rs c by simp
    next
      case False
      then have d': "m_caps s cid = Some d" using d issue_fields(1) by simp
      obtain q' where "m_caps s pid' = Some q'" using cap_parent[OF wf d' d(2)] .
      then show ?thesis using inv(4) d' d(2,3) issue_old unfolding inv_rights_derived_def by (metis option.inject)
    qed
    ultimately show ?thesis unfolding inv_rights_derived_def by blast
  qed
  moreover have "inv_buffer_mapped t"
    using inv(5) obj_t unfolding inv_buffer_mapped_def issue_rw by (metis insert_iff)
  moreover have "inv_holder_mapped t"
    using inv(6) obj_t ob unfolding inv_holder_mapped_def issue_rw by (metis insert_iff option.inject)
  moreover have "inv_single_client t"
    unfolding inv_single_client_def
  proof (intro allI impI, elim conjE)
    fix x o' q r
    assume o': "m_objects t x = Some o'" and k: "o_kind o' = Buffer" "{q, r} \<subseteq> o_mapped o' - server_set o'"
    obtain o0 where o0: "m_objects s x = Some o0" "o_kind o0 = Buffer" "server_set o' = server_set o0"
      "o_mapped o' = (if x = oid \<and> maps then insert h (o_mapped o0) else o_mapped o0)"
      using obj_t[OF o'] k(1) by metis
    show "q = r"
    proof (cases "x = oid \<and> maps \<and> h \<notin> server_set o0")
      case True
      then have "o_mapped o0 - server_set o0 \<subseteq> {h}" using client o0(1) ob by auto
      then show ?thesis using k(2) o0(3,4) True by auto
    next
      case False
      then have "{q, r} \<subseteq> o_mapped o0 - server_set o0" using k(2) o0(3,4) by (auto split: if_splits)
      then show ?thesis using inv(7) o0(1,2) unfolding inv_single_client_def by blast
    qed
  qed
  moreover have "inv_flow_admissible t"
    unfolding inv_flow_admissible_def
  proof (intro allI impI, elim conjE)
    fix cid d o' q
    assume d: "m_caps t cid = Some d" "c_holder d \<noteq> monitor_pd" "m_objects t (c_obj d) = Some o'"
      "m_pds t (c_holder d) = Some q" "Write \<in> c_rights d \<or> Call \<in> c_rights d"
    obtain o0 where o0: "m_objects s (c_obj d) = Some o0" "admits o' = admits o0" using obj_t[OF d(3)] by blast
    obtain q0 where q0: "m_pds s (c_holder d) = Some q0" "p_taint q = p_taint q0"
      using d(4) pd issue_fields(2) by (cases "c_holder d = h") auto
    show "admits o' (p_taint q)"
    proof (cases "cid = n")
      case True
      then have "d = c" using d(1) issue_fields(1) by simp
      then show ?thesis using admits d(5) o0 q0 ob pd c by simp
    next
      case False
      then have "m_caps s cid = Some d" using d(1) issue_fields(1) by simp
      then show ?thesis using core d(2,5) o0 q0 unfolding core_inv_def inv_flow_admissible_def by metis
    qed
  qed
  ultimately show ?thesis using issue_wf by (simp add: core_inv_def base_inv_def)
qed

end

section \<open>What each action does\<close>

text \<open>
  These lemmas restate \<open>exec_raw\<close> in terms of \<open>issue\<close>, \<open>do_taint\<close> and changes that leave
  the parts of an object used by the invariants alone.
\<close>

definition shape :: "obj_state \<Rightarrow> obj_state \<Rightarrow> bool" where
  "shape ob ob' \<equiv>
    o_name ob' = o_name ob \<and> o_kind ob' = o_kind ob \<and> o_label ob' = o_label ob \<and>
    o_clearance ob' = o_clearance ob \<and> o_server ob' = o_server ob \<and> o_mapped ob' = o_mapped ob \<and>
    o_badges ob \<subseteq> o_badges ob'"

definition reshape :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "reshape s t \<equiv> \<exists>x ob ob'. m_objects s x = Some ob \<and> shape ob ob' \<and>
    t = s\<lparr>m_objects := (m_objects s)(x \<mapsto> ob')\<rparr>"

lemma reshapeI:
  "m_objects s x = Some ob \<Longrightarrow> shape ob ob' \<Longrightarrow> reshape s (s\<lparr>m_objects := (m_objects s)(x \<mapsto> ob')\<rparr>)"
  unfolding reshape_def by blast

lemmas step_simps = raw_step_def exec_raw_def Let_def

lemma grant_form:
  assumes "raw_step s (OpGrant r h x rs) s'"
  obtains ob orig pd s1 where "h \<noteq> monitor_pd" "m_objects s x = Some ob" "m_originals s x = Some orig"
    "Call \<notin> rs"
    "s1 = (if o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob
      then change_client x h (ensure_pd h s) else ensure_pd h s)"
    "m_pds s1 h = Some pd"
    "s' = s1 \<or> (Write \<in> rs \<longrightarrow> admits ob (p_taint pd)) \<and>
      (s' = issue h x rs None orig s1 \<or> s' = do_taint h (o_label ob) (issue h x rs None orig s1))"
proof -
  obtain ob orig where f: "h \<noteq> monitor_pd" "m_objects s x = Some ob" "m_originals s x = Some orig" "Call \<notin> rs"
    and k: "r = monitor_pd" "rs \<noteq> {}" "o_kind ob \<noteq> Tool" "o_kind ob \<noteq> Sanitiser"
    using assms by (auto simp: raw_step_def exec_raw_def split: if_split_asm option.split_asm)
  define s1 where "s1 = (if o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob
      then change_client x h (ensure_pd h s) else ensure_pd h s)"
  have "m_pds (change_client x h t) = m_pds t" for t
    by (simp add: change_client_def Let_def split: option.split)
  then have "m_pds s1 h \<noteq> None" by (simp add: s1_def ensure_pd_def split: option.split)
  then obtain pd where pd: "m_pds s1 h = Some pd" by blast
  show ?thesis
  proof (rule that[OF f s1_def pd])
    show "s' = s1 \<or> (Write \<in> rs \<longrightarrow> admits ob (p_taint pd)) \<and>
        (s' = issue h x rs None orig s1 \<or> s' = do_taint h (o_label ob) (issue h x rs None orig s1))"
      using assms f k pd unfolding s1_def
      by (cases "o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob";
          cases "Write \<in> rs \<and> \<not> admits ob (p_taint pd)"; cases "Read \<in> rs")
        (simp_all add: step_simps issue_def split_def)
  qed
qed

lemma mint_form:
  assumes "raw_step s (OpMint r h x rs b) s'"
  obtains ob orig pd s1 where "h \<noteq> monitor_pd" "m_objects s x = Some ob" "m_originals s x = Some orig"
    "o_kind ob = Tool" "badge_free s x b" "s1 = use_badge x b (ensure_pd h s)" "m_pds s1 h = Some pd"
    "s' = s1 \<or> (Write \<in> rs \<or> Call \<in> rs \<longrightarrow> admits ob (p_taint pd)) \<and>
      (s' = snd (new_cap h x rs (Some b) orig s1) \<or>
       s' = do_taint h (o_label ob) (snd (new_cap h x rs (Some b) orig s1)))"
  using assms by (auto simp: step_simps split_def split: if_split_asm option.split_asm)

lemma declassify_form:
  assumes "raw_step s (OpDeclassify r h x b) s'"
  obtains ob orig where "h \<noteq> monitor_pd" "m_objects s x = Some ob" "m_originals s x = Some orig"
    "o_kind ob = Sanitiser" "badge_free s x b"
    "s' = snd (new_cap h x {Call} (Some b) orig (use_badge x b (ensure_pd h s)))"
  using assms by (auto simp: step_simps split_def split: if_split_asm option.split_asm)

lemma narrow_form:
  assumes "raw_step s (OpNarrow r cid rs) s'"
  obtains c where "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd" "rs \<subseteq> c_issued c" "s' = narrow_cap c rs s"
  using assms by (auto simp: step_simps split: if_split_asm option.split_asm)

lemma revoke_form:
  assumes "raw_step s (OpRevoke r cid) s'"
  obtains c where "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd" "s' = revoke_tree cid s"
  using assms by (auto simp: step_simps split: if_split_asm option.split_asm)

lemma taint_form: "raw_step s (OpTaint r h l) s' \<Longrightarrow> s' = do_taint h l s"
  by (auto simp: step_simps split: if_split_asm option.split_asm)

lemma read_form: "raw_step s (ActRead h cid) s' \<Longrightarrow> \<exists>l. s' = do_taint h l s"
  by (auto simp: step_simps split: if_split_asm option.split_asm)

lemma write_form: "raw_step s (ActWrite h cid d) s' \<Longrightarrow> reshape s s'"
  by (auto simp: step_simps shape_def split: if_split_asm option.split_asm intro!: reshapeI)

lemma callI:
  "s' = do_taint h l t \<Longrightarrow> reshape s t \<Longrightarrow> \<exists>t. reshape s t \<and> (s' = t \<or> (\<exists>l. s' = do_taint h l t))"
  "s' = t \<Longrightarrow> reshape s t \<Longrightarrow> \<exists>t. reshape s t \<and> (s' = t \<or> (\<exists>l. s' = do_taint h l t))"
  by blast+

lemma call_form: "raw_step s (ActCall h cid d hold) s' \<Longrightarrow> \<exists>t. reshape s t \<and> (s' = t \<or> (\<exists>l. s' = do_taint h l t))"
  by (auto simp: step_simps split: if_split_asm option.split_asm)
    (rule callI, (assumption | rule refl), rule reshapeI, assumption, simp add: shape_def)+

lemma send_form: "raw_step s (ActSend h cid d) s' \<Longrightarrow> reshape s s'"
  by (auto simp: step_simps shape_def split: if_split_asm option.split_asm intro!: reshapeI)

lemma copy_form:
  assumes "raw_step s (ActCopy h cid opt) s'"
  obtains c rs where "h \<noteq> monitor_pd" "m_caps s cid = Some c" "c_holder c = h" "rs \<subseteq> c_rights c"
    "s' = snd (new_cap h (c_obj c) rs (c_badge c) cid s)"
  using assms by (auto simp: step_simps split_def split: if_split_asm option.split_asm)

lemma transfer_form:
  assumes "raw_step s (ActTransfer h cid via q) s'"
  obtains c ob pd s1 where "h \<noteq> monitor_pd" "q \<noteq> monitor_pd" "m_caps s cid = Some c" "c_holder c = h"
    "m_objects s (c_obj c) = Some ob" "s1 = ensure_pd q s" "m_pds s1 q = Some pd"
    "s' = s1 \<or> (Write \<in> c_rights c \<or> Call \<in> c_rights c \<longrightarrow> admits ob (p_taint pd)) \<and>
      buffer_open_to ob q (c_rights c) \<and>
      (s' = issue q (c_obj c) (c_rights c) (c_badge c) cid s1 \<or>
       s' = do_taint q (o_label ob) (issue q (c_obj c) (c_rights c) (c_badge c) cid s1))"
  using assms by (auto simp: step_simps issue_def split_def split: if_split_asm option.split_asm)

lemma process_form: "raw_step s (SrvProcess x) s' \<Longrightarrow> reshape s s'"
  by (auto simp: step_simps shape_def split: if_split_asm option.split_asm intro!: reshapeI)

definition reply_taints :: "label \<Rightarrow> (badge \<times> pd_id \<times> string) list \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "reply_taints l calls s =
    fold (\<lambda>(_, caller, _) st. if m_pds st caller \<noteq> None then do_taint caller l st else st) calls s"

lemma reply_form:
  assumes "raw_step s (SrvReply x) s'"
  shows "\<exists>t l calls. reshape s t \<and> s' = reply_taints l calls t"
proof -
  obtain ob where ob: "m_objects s x = Some ob"
    using assms by (auto simp: raw_step_def exec_raw_def split: option.split_asm)
  let ?ob = "ob\<lparr>o_received := o_received ob @ map (\<lambda>(_, _, d). d) (o_inflight ob), o_inflight := []\<rparr>"
  have "s' = reply_taints (o_label ob) (o_inflight ob) (s\<lparr>m_objects := (m_objects s)(x \<mapsto> ?ob)\<rparr>)"
    using assms ob by (simp add: step_simps reply_taints_def)
  moreover have "reshape s (s\<lparr>m_objects := (m_objects s)(x \<mapsto> ?ob)\<rparr>)"
    by (rule reshapeI[OF ob]) (simp add: shape_def)
  ultimately show ?thesis by blast
qed

section \<open>Every action keeps the invariant\<close>

lemma reshape_core:
  assumes core: "core_inv s" and re: "reshape s t"
  shows "core_inv t"
proof -
  obtain x ob ob' where ob: "m_objects s x = Some ob" and sh: "shape ob ob'"
    and t: "t = s\<lparr>m_objects := (m_objects s)(x \<mapsto> ob')\<rparr>" using re unfolding reshape_def by blast
  note wf = core_wf[OF core] and inv = base_invD[OF core_base[OF core]]
  have prior: "\<exists>o0. m_objects s y = Some o0 \<and> shape o0 o1" if "m_objects t y = Some o1" for y o1
    using that ob sh t by (cases "y = x") (auto simp: shape_def)
  have after_: "\<exists>o1. m_objects t y = Some o1 \<and> shape o0 o1" if "m_objects s y = Some o0" for y o0
    using that ob sh t by (cases "y = x") (auto simp: shape_def)
  have same: "m_caps t = m_caps s" "m_pds t = m_pds s" "m_originals t = m_originals s" "m_next_id t = m_next_id s"
    using t by simp_all
  have shapeD: "o_kind o1 = o_kind o0" "server_set o1 = server_set o0" "o_mapped o1 = o_mapped o0" "admits o1 = admits o0"
    if "shape o0 o1" for o0 o1
    using that by (simp_all add: shape_def server_set_def admits_def eff_clearance_def fun_eq_iff cong: option.case_cong)
  have rw: "has_rw_cap t = has_rw_cap s" using same by (intro has_rw_cong) auto
  have d: "descends t = descends s"
    by (intro ext iffI; rule descends_mono; use same in auto)
  have "wf_cap t cid c" if c: "m_caps s cid = Some c" for cid c
  proof -
    obtain o0 where o0: "m_objects s (c_obj c) = Some o0" "set_option (c_badge c) \<subseteq> o_badges o0"
      using cap_object[OF wf c] .
    then obtain o1 where "m_objects t (c_obj c) = Some o1" "shape o0 o1" using after_ by blast
    then have "\<exists>o1. m_objects t (c_obj c) = Some o1 \<and> set_option (c_badge c) \<subseteq> o_badges o1"
      using o0(2) by (auto simp: shape_def)
    then show ?thesis using wf_capD[OF wf c] same unfolding wf_cap_def next_slot_def by simp
  qed
  moreover have "wf_obj t y o1" if o1: "m_objects t y = Some o1" for y o1
  proof -
    obtain o0 where o0: "m_objects s y = Some o0" "shape o0 o1" using prior[OF o1] by blast
    have "wf_obj s y o0" using wf_objD[OF wf o0(1)] .
    then show ?thesis using o0(2) same by (simp add: wf_obj_def shape_def)
  qed
  moreover have "m_objects t y \<noteq> None" if "m_originals s y = Some orig" for y orig
    using wf that after_ unfolding wf_state_parts by fastforce
  ultimately have "wf_state t" using wf same unfolding wf_state_parts by simp
  moreover have "inv_cdt_revocable t" "inv_badge_unique t" "inv_rights_derived t"
    using inv(2-4) unfolding inv_cdt_revocable_def inv_badge_unique_def inv_rights_derived_def same_subtree_def
      d same by - assumption+
  moreover have "inv_buffer_mapped t"
    unfolding inv_buffer_mapped_def rw
  proof (intro allI impI, elim conjE)
    fix y o1 p
    assume o1: "m_objects t y = Some o1" and p: "o_kind o1 = Buffer" "p \<in> o_mapped o1" "p \<noteq> monitor_pd"
      "p \<notin> server_set o1"
    obtain o0 where "m_objects s y = Some o0" "shape o0 o1" using prior[OF o1] by blast
    then show "has_rw_cap s p y" using inv(5) p shapeD unfolding inv_buffer_mapped_def by simp
  qed
  moreover have "inv_holder_mapped t"
    using inv(6) prior shapeD unfolding inv_holder_mapped_def rw by metis
  moreover have "inv_single_client t"
    unfolding inv_single_client_def
  proof (intro allI impI, elim conjE)
    fix y o1 p q
    assume o1: "m_objects t y = Some o1" and p: "o_kind o1 = Buffer" "{p, q} \<subseteq> o_mapped o1 - server_set o1"
    obtain o0 where o0: "m_objects s y = Some o0" "shape o0 o1" using prior[OF o1] by blast
    then have "o_kind o0 = Buffer" "{p, q} \<subseteq> o_mapped o0 - server_set o0" using p shapeD by simp_all
    then show "p = q" using inv(7) o0(1) unfolding inv_single_client_def by blast
  qed
  moreover have "inv_flow_admissible t"
    unfolding inv_flow_admissible_def same
  proof (intro allI impI, elim conjE)
    fix cid c o1 p
    assume c: "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd" and o1: "m_objects t (c_obj c) = Some o1"
      and p: "m_pds s (c_holder c) = Some p" "Write \<in> c_rights c \<or> Call \<in> c_rights c"
    obtain o0 where o0: "m_objects s (c_obj c) = Some o0" "shape o0 o1" using prior[OF o1] by blast
    have "admits o0 (p_taint p)"
      using core_flow[OF core] c o0(1) p unfolding inv_flow_admissible_def by blast
    then show "admits o1 (p_taint p)" using shapeD(4)[OF o0(2)] by simp
  qed
  ultimately show ?thesis by (simp add: core_inv_def base_inv_def)
qed

lemma use_badge_reshape: "m_objects s x = Some ob \<Longrightarrow> reshape s (use_badge x b s)"
  by (auto simp: use_badge_def shape_def intro!: reshapeI)

lemma issue_no_map:
  assumes "\<And>ob. m_objects s x = Some ob \<Longrightarrow> o_kind ob = Buffer \<Longrightarrow> Read \<in> rs \<or> Write \<in> rs \<Longrightarrow> h \<in> o_mapped ob"
  shows "issue h x rs b pid s = snd (new_cap h x rs b pid s)"
  using assms
  by (auto simp: issue_def new_cap_def map_buffer_if_rw_def use_slot_def Let_def insert_absorb fun_upd_idem
      split: option.split)

lemma issue_original:
  assumes core: "core_inv s" and h: "h \<noteq> monitor_pd" "m_pds s h = Some pd"
    and ob: "m_objects s x = Some ob" and orig: "m_originals s x = Some orig"
    and "Write \<in> rs \<or> Call \<in> rs \<Longrightarrow> admits ob (p_taint pd)"
    and "set_option b \<subseteq> o_badges ob"
    and "\<And>cid c. m_caps s cid = Some c \<Longrightarrow> c_obj c = x \<Longrightarrow> b \<noteq> None \<Longrightarrow> c_badge c \<noteq> b"
    and "o_kind ob = Buffer \<Longrightarrow> Read \<in> rs \<or> Write \<in> rs \<Longrightarrow>
      h \<in> server_set ob \<or> o_mapped ob - server_set ob \<subseteq> {h}"
  shows "core_inv (issue h x rs b orig s)"
proof -
  obtain oc where oc: "m_caps s orig = Some oc" "is_original x oc"
    using wf_objD[OF core_wf[OF core] ob] orig unfolding wf_obj_def by auto
  show ?thesis
    by (rule issue_core[OF core oc(1) _ h ob _ _ _ _ refl refl])
      (use assms oc(2) in \<open>auto simp: is_original_def\<close>)
qed

lemma ensure_pd_live: "m_pds (ensure_pd p s) p \<noteq> None"
  by (simp add: ensure_pd_def split: option.split)

lemma grant_mid_core:
  assumes "core_inv s"
  shows "core_inv (if b then change_client x h (ensure_pd h s) else ensure_pd h s)"
  using change_client_core ensure_pd_core assms by simp

lemma grant_issue_core:
  assumes core: "core_inv s" and h: "h \<noteq> monitor_pd" and ob: "m_objects s x = Some ob"
    and orig: "m_originals s x = Some orig" and call: "Call \<notin> rs"
    and s1: "s1 = (if o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob
      then change_client x h (ensure_pd h s) else ensure_pd h s)"
    and pd: "m_pds s1 h = Some pd" and adm: "Write \<in> rs \<longrightarrow> admits ob (p_taint pd)"
  shows "core_inv (issue h x rs None orig s1)"
proof -
  let ?e = "ensure_pd h s"
  have obe: "m_objects ?e x = Some ob" using ob by simp
  have core1: "core_inv s1" unfolding s1 using grant_mid_core[OF core] .
  show ?thesis
  proof (cases "o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob")
    case True
    then have s1': "s1 = change_client x h ?e" using s1 by simp
    note ch = change_same[OF ensure_pd_core[OF core] obe s1'] change_objects[OF ensure_pd_core[OF core] obe s1']
    let ?ob = "ob\<lparr>o_mapped := o_mapped ob \<inter> insert h (server_set ob), o_contents := ''''\<rparr>"
    have "m_objects s1 x = Some ?ob" using ch by simp
    moreover have "admits ?ob = admits ob" "server_set ?ob = server_set ob"
      by (simp_all add: admits_def eff_clearance_def server_set_def fun_eq_iff)
    ultimately show ?thesis using orig ch(2) adm call
      by (intro issue_original[OF core1 h pd, of x ?ob]) auto
  next
    case False
    then have "s1 = ?e" unfolding s1 by (rule if_not_P)
    then show ?thesis using ob orig adm call False
      by (intro issue_original[OF core1 h pd, of x ob]) auto
  qed
qed

lemma grant_core:
  assumes core: "core_inv s" and st: "raw_step s (OpGrant r h x rs) s'"
  shows "core_inv s'"
  using st
proof (rule grant_form)
  fix ob orig pd s1
  assume f: "h \<noteq> monitor_pd" "m_objects s x = Some ob" "m_originals s x = Some orig" "Call \<notin> rs"
    and s1: "s1 = (if o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob
      then change_client x h (ensure_pd h s) else ensure_pd h s)"
    and pd: "m_pds s1 h = Some pd"
    and s': "s' = s1 \<or> (Write \<in> rs \<longrightarrow> admits ob (p_taint pd)) \<and>
      (s' = issue h x rs None orig s1 \<or> s' = do_taint h (o_label ob) (issue h x rs None orig s1))"
  have "core_inv s1" unfolding s1 using grant_mid_core[OF core] .
  then show ?thesis using s' grant_issue_core[OF core f s1 pd] do_taint_core by blast
qed

lemma badge_unused:
  assumes "core_inv s" "badge_free s x b" "m_caps s cid = Some c" "c_obj c = x"
  shows "c_badge c \<noteq> Some b"
proof -
  obtain ob where "m_objects s (c_obj c) = Some ob" "set_option (c_badge c) \<subseteq> o_badges ob"
    using cap_object[OF core_wf[OF assms(1)] assms(3)] .
  then show ?thesis using assms(2,4) by (auto simp: badge_free_def)
qed

lemma badge_issue_core:
  assumes core: "core_inv s" and h: "h \<noteq> monitor_pd" and ob: "m_objects s x = Some ob" "o_kind ob \<noteq> Buffer"
    and orig: "m_originals s x = Some orig" and free: "badge_free s x b"
    and s1: "s1 = use_badge x b (ensure_pd h s)" and pd: "m_pds s1 h = Some pd"
    and adm: "Write \<in> rs \<or> Call \<in> rs \<longrightarrow> admits ob (p_taint pd)"
  shows "core_inv s1" and "core_inv (snd (new_cap h x rs (Some b) orig s1))"
proof -
  let ?ob = "ob\<lparr>o_badges := insert b (o_badges ob)\<rparr>"
  have obe: "m_objects (ensure_pd h s) x = Some ob" using ob by simp
  show core1: "core_inv s1"
    unfolding s1 using reshape_core[OF ensure_pd_core[OF core] use_badge_reshape[OF obe]] .
  have f: "m_objects s1 x = Some ?ob" "m_caps s1 = m_caps s" "m_originals s1 = m_originals s"
    using obe s1 by (simp_all add: use_badge_def)
  have "admits ?ob = admits ob" by (simp add: admits_def eff_clearance_def fun_eq_iff)
  then have "core_inv (issue h x rs (Some b) orig s1)"
    using badge_unused[OF core free] f orig adm ob(2)
    by (intro issue_original[OF core1 h pd f(1)]) auto
  moreover have "issue h x rs (Some b) orig s1 = snd (new_cap h x rs (Some b) orig s1)"
    using f(1) ob(2) by (intro issue_no_map) auto
  ultimately show "core_inv (snd (new_cap h x rs (Some b) orig s1))" by simp
qed

lemma mint_mid_core:
  assumes "core_inv s" "m_objects s x = Some ob"
  shows "core_inv (use_badge x b (ensure_pd h s))"
  using reshape_core[OF ensure_pd_core[OF assms(1)] use_badge_reshape] assms(2) by simp

lemma mint_core:
  assumes core: "core_inv s" and st: "raw_step s (OpMint r h x rs b) s'"
  shows "core_inv s'"
  using st
proof (rule mint_form)
  fix ob orig pd s1
  assume f: "h \<noteq> monitor_pd" "m_objects s x = Some ob" "m_originals s x = Some orig" "o_kind ob = Tool"
    "badge_free s x b" and s1: "s1 = use_badge x b (ensure_pd h s)" and pd: "m_pds s1 h = Some pd"
    and s': "s' = s1 \<or> (Write \<in> rs \<or> Call \<in> rs \<longrightarrow> admits ob (p_taint pd)) \<and>
      (s' = snd (new_cap h x rs (Some b) orig s1) \<or>
       s' = do_taint h (o_label ob) (snd (new_cap h x rs (Some b) orig s1)))"
  have "o_kind ob \<noteq> Buffer" using f(4) by simp
  note issue = badge_issue_core(2)[OF core f(1,2) this f(3,5) s1 pd]
  have "core_inv s1" unfolding s1 using mint_mid_core[OF core f(2)] .
  then show ?thesis using s' issue do_taint_core by blast
qed

lemma declassify_core:
  assumes core: "core_inv s" and st: "raw_step s (OpDeclassify r h x b) s'"
  shows "core_inv s'"
  using st
proof (rule declassify_form)
  fix ob orig
  assume f: "h \<noteq> monitor_pd" "m_objects s x = Some ob" "m_originals s x = Some orig" "o_kind ob = Sanitiser"
    "badge_free s x b" "s' = snd (new_cap h x {Call} (Some b) orig (use_badge x b (ensure_pd h s)))"
  have "o_clearance ob = None" using wf_objD[OF core_wf[OF core] f(2)] f(4) by (simp add: wf_obj_def)
  then have "admits ob l" for l using f(4) by (simp add: admits_def eff_clearance_def)
  moreover have "m_pds (use_badge x b (ensure_pd h s)) h = m_pds (ensure_pd h s) h"
    by (simp add: use_badge_def split: option.split)
  then obtain pd where "m_pds (use_badge x b (ensure_pd h s)) h = Some pd" using ensure_pd_live[of h s] by auto
  ultimately show ?thesis
    using badge_issue_core(2)[OF core f(1,2) _ f(3,5) refl] f(4,6) by simp
qed

lemma revoke_settled:
  assumes "core_inv s" "raw_step s (OpRevoke r cid) s'"
  shows "settled s s'"
  using assms(2)
proof (rule revoke_form)
  fix c assume c: "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd" and s': "s' = revoke_tree cid s"
  note b = core_base[OF assms(1)]
  show ?thesis
    unfolding s' using settled_loss[OF b settled_refl[OF b] revoke_loss[OF b c] revoke_tree_eq[OF core_wf[OF assms(1)]]] .
qed

lemma narrow_settled:
  assumes "core_inv s" "raw_step s (OpNarrow r cid rs) s'"
  shows "settled s s'"
  using assms(2)
proof (rule narrow_form)
  fix c assume c: "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd" "rs \<subseteq> c_issued c" and s': "s' = narrow_cap c rs s"
  note b = core_base[OF assms(1)] and wf = core_wf[OF assms(1)]
  have c': "m_caps s (c_id c) = Some c" using c(1) cap_id[OF wf c(1)] by simp
  show ?thesis
    unfolding s' using settled_loss[OF b settled_refl[OF b] narrow_loss[OF b c' c(2,3)] narrow_cap_eq[OF wf c']] .
qed

lemma settled_core: "core_inv s \<Longrightarrow> settled s t \<Longrightarrow> m_pds t = m_pds s \<Longrightarrow> core_inv t"
  using lose_flow settledD unfolding core_inv_def by blast

lemma revoke_tree_pds: "m_pds (revoke_tree cid s) = m_pds s"
  and narrow_cap_pds: "m_pds (narrow_cap c rs s) = m_pds s"
proof -
  have f: "m_pds (fold (\<lambda>v. cleanup_one v (c_rights v)) cs t) = m_pds t" for cs t
    using cleanups_same(1)[of "all_lost cs" t] by (simp add: cleanups_all_lost)
  show "m_pds (revoke_tree cid s) = m_pds s" "m_pds (narrow_cap c rs s) = m_pds s"
    by (simp_all add: revoke_tree_def delete_caps_def narrow_cap_def Let_def f)
qed

lemma revoke_tree_next: "m_next_id (revoke_tree cid s) = m_next_id s"
  and narrow_cap_next: "m_next_id (narrow_cap c rs s) = m_next_id s"
proof -
  have f: "m_next_id (fold (\<lambda>v. cleanup_one v (c_rights v)) cs t) = m_next_id t" for cs t
    using cleanups_same(4)[of "all_lost cs" t] by (simp add: cleanups_all_lost)
  show "m_next_id (revoke_tree cid s) = m_next_id s" "m_next_id (narrow_cap c rs s) = m_next_id s"
    by (simp_all add: revoke_tree_def delete_caps_def narrow_cap_def Let_def f)
qed

lemma narrow_core: "\<lbrakk> core_inv s; raw_step s (OpNarrow r cid rs) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  using settled_core[OF _ narrow_settled] narrow_cap_pds by (metis narrow_form)

lemma revoke_core: "\<lbrakk> core_inv s; raw_step s (OpRevoke r cid) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  using settled_core[OF _ revoke_settled] revoke_tree_pds by (metis revoke_form)

lemma copy_issue:
  assumes core: "core_inv s" and c: "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd" "rs \<subseteq> c_rights c"
  shows "core_inv (issue (c_holder c) (c_obj c) rs (c_badge c) cid s)"
    and "issue (c_holder c) (c_obj c) rs (c_badge c) cid s = snd (new_cap (c_holder c) (c_obj c) rs (c_badge c) cid s)"
proof -
  note wf = core_wf[OF core] and inv = base_invD[OF core_base[OF core]]
  obtain ob where ob: "m_objects s (c_obj c) = Some ob" using cap_object[OF wf c(1)] .
  obtain pd where pd: "m_pds s (c_holder c) = Some pd" using wf_capD[OF wf c(1)] unfolding wf_cap_def by blast
  have mapped: "c_holder c \<in> o_mapped ob" if "o_kind ob = Buffer" "Read \<in> rs \<or> Write \<in> rs"
  proof -
    have "has_rw_cap s (c_holder c) (c_obj c)" using has_rw_cap_iff[OF wf_bounded[OF wf]] c that(2) by blast
    then show ?thesis using inv(6) ob that(1) c(2) unfolding inv_holder_mapped_def by blast
  qed
  show "issue (c_holder c) (c_obj c) rs (c_badge c) cid s = snd (new_cap (c_holder c) (c_obj c) rs (c_badge c) cid s)"
    using mapped ob by (intro issue_no_map) auto
  show "core_inv (issue (c_holder c) (c_obj c) rs (c_badge c) cid s)"
  proof (rule issue_core[OF core c(1) refl c(2) pd ob _ _ _ _ refl refl])
    show "rs \<subseteq> c_issued c" using c(1,3) inv(4) unfolding inv_rights_derived_def by blast
    show "admits ob (p_taint pd)" if "Write \<in> rs \<or> Call \<in> rs"
      using core_flow[OF core] c ob pd that unfolding inv_flow_admissible_def by blast
    show "c_holder c \<in> server_set ob \<or> o_mapped ob - server_set ob \<subseteq> {c_holder c}"
      if "o_kind ob = Buffer" "Read \<in> rs \<or> Write \<in> rs"
      using mapped[OF that] inv(7) ob that(1) unfolding inv_single_client_def by blast
  qed (use c(2) in simp)
qed

lemma copy_core: "\<lbrakk> core_inv s; raw_step s (ActCopy h cid rs) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  by (erule copy_form) (use copy_issue in metis)

lemma transfer_issue_core:
  assumes core: "core_inv s" and q: "q \<noteq> monitor_pd" and c: "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd"
    and ob: "m_objects s (c_obj c) = Some ob" and pd: "m_pds (ensure_pd q s) q = Some pd"
    and adm: "Write \<in> c_rights c \<or> Call \<in> c_rights c \<longrightarrow> admits ob (p_taint pd)"
    and open_to: "buffer_open_to ob q (c_rights c)"
  shows "core_inv (issue q (c_obj c) (c_rights c) (c_badge c) cid (ensure_pd q s))"
proof (rule issue_core[OF ensure_pd_core[OF core] _ refl q pd _ _ _ _ _ refl refl])
  note inv = base_invD[OF core_base[OF core]]
  show "m_caps (ensure_pd q s) cid = Some c" "m_objects (ensure_pd q s) (c_obj c) = Some ob"
    using c ob by simp_all
  show "c_rights c \<subseteq> c_issued c" using c(1) inv(4) unfolding inv_rights_derived_def by blast
  show "q \<in> server_set ob \<or> o_mapped ob - server_set ob \<subseteq> {q}"
    if "o_kind ob = Buffer" "Read \<in> c_rights c \<or> Write \<in> c_rights c"
    using open_to inv(7) ob that unfolding inv_single_client_def buffer_open_to_def by blast
qed (use adm c(2) in simp_all)

lemma transfer_core: "\<lbrakk> core_inv s; raw_step s (ActTransfer h cid via q) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  by (erule transfer_form) (use transfer_issue_core ensure_pd_core do_taint_core in metis)

lemma taint_core: "\<lbrakk> core_inv s; raw_step s (OpTaint r h l) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  using taint_form do_taint_core by blast

lemma read_core: "\<lbrakk> core_inv s; raw_step s (ActRead h cid) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  using read_form do_taint_core by blast

lemma write_core: "\<lbrakk> core_inv s; raw_step s (ActWrite h cid d) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  using write_form reshape_core by blast

lemma call_core: "\<lbrakk> core_inv s; raw_step s (ActCall h cid d hold) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  using call_form reshape_core do_taint_core by blast

lemma send_core: "\<lbrakk> core_inv s; raw_step s (ActSend h cid d) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  using send_form reshape_core by blast

lemma process_core: "\<lbrakk> core_inv s; raw_step s (SrvProcess x) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  using process_form reshape_core by blast

lemma reply_taints_settled:
  assumes s: "base_inv s"
  shows "settled s t \<Longrightarrow> inv_flow_admissible t \<Longrightarrow>
    settled s (reply_taints l calls t) \<and> inv_flow_admissible (reply_taints l calls t)"
proof (induction calls arbitrary: t)
  case (Cons a calls)
  obtain b p d where a: "a = (b, p, d)" by (cases a)
  let ?t = "if m_pds t p \<noteq> None then do_taint p l t else t"
  have "settled s ?t" "inv_flow_admissible ?t" using do_taint_facts(1,2)[OF s Cons.prems(1)] Cons.prems by auto
  then have "settled s (reply_taints l calls ?t) \<and> inv_flow_admissible (reply_taints l calls ?t)" by (rule Cons.IH)
  then show ?case unfolding a by (simp add: reply_taints_def)
qed (simp add: reply_taints_def)

lemma reply_core: "\<lbrakk> core_inv s; raw_step s (SrvReply x) s' \<rbrakk> \<Longrightarrow> core_inv s'"
  using reply_form reshape_core reply_taints_settled[OF _ settled_refl] settledD(1) unfolding core_inv_def by metis

end
