(*
 * Invariant predicates (I1-I7) and machine-checked proofs for THM-01 to THM-07,
 * plus concrete reachable non-vacuity witnesses (V4) matching project/plan.toml.
 *
 * Session Agentic_seL4 is checked with Isabelle2025-2 (quick_and_dirty=false).
 *)

theory Agentic_Invariants
  imports Agentic_Semantics
begin

section \<open>Capability derivation helpers\<close>

inductive descends :: "monitor_state \<Rightarrow> cap_id \<Rightarrow> cap_id \<Rightarrow> bool"
  for s :: monitor_state where
  descends_refl:
    "m_caps s cid = Some c \<Longrightarrow> descends s cid cid"
| descends_step:
    "\<lbrakk> m_caps s cid = Some c; c_parent c = Some pid; descends s pid root \<rbrakk>
     \<Longrightarrow> descends s cid root"

lemma descends_dom_l: "descends s cid root \<Longrightarrow> \<exists>c. m_caps s cid = Some c"
  by (induct rule: descends.induct) auto

lemma descends_dom_r: "descends s cid root \<Longrightarrow> \<exists>c. m_caps s root = Some c"
  by (induct rule: descends.induct) auto

lemma descends_trans:
  "\<lbrakk> descends s a b; descends s b c \<rbrakk> \<Longrightarrow> descends s a c"
  by (induct rule: descends.induct) (auto intro: descends.intros)

lemma descends_le:
  assumes "wf_state s" and "descends s cid root"
  shows "root \<le> cid"
  using assms(2)
proof (induct rule: descends.induct)
  case (descends_refl cid c)
  then show ?case by simp
next
  case (descends_step cid c pid root)
  from assms(1) descends_step.hyps(1,2) have "pid < cid"
    unfolding wf_state_def by blast
  with descends_step.hyps(4) show ?case by simp
qed

lemma descends_obj_eq:
  assumes "wf_state s" and "descends s cid root"
      and "m_caps s cid = Some c" and "m_caps s root = Some r"
  shows "c_obj c = c_obj r"
  using assms(2-4)
proof (induct arbitrary: c r rule: descends.induct)
  case (descends_refl cid c')
  then show ?case by simp
next
  case (descends_step cid c' pid root)
  from assms(1) descends_step.hyps(1,2) obtain p where
    hp: "m_caps s pid = Some p" and hobj: "c_obj p = c_obj c'"
    unfolding wf_state_def by blast
  from descends_step.hyps(4)[OF hp descends_step.prems(2)] hobj descends_step.prems(1)
    descends_step.hyps(1)
  show ?case by simp
qed

lemma descends_b_iff_aux:
  assumes "wf_state s"
  shows "descends_b (m_caps s) cid root \<longleftrightarrow> descends s cid root"
proof (induction "m_caps s" cid root rule: descends_b.induct)
  case (1 cid root)
  show ?case
  proof (cases "m_caps s cid")
    case None
    then show ?thesis using descends_dom_l[of s cid root] by auto
  next
    case (Some c)
    show ?thesis
    proof (cases "cid = root")
      case True
      with Some show ?thesis by (auto intro: descends_refl)
    next
      case False
      show ?thesis
      proof (cases "c_parent c")
        case None
        have "\<not> descends s cid root"
        proof
          assume "descends s cid root"
          then show False using Some False None by (cases rule: descends.cases) auto
        qed
        with Some False None show ?thesis by simp
      next
        case (Some pid)
        from assms `m_caps s cid = Some c` Some have hlt: "pid < cid"
          unfolding wf_state_def by blast
        have ih: "descends_b (m_caps s) pid root \<longleftrightarrow> descends s pid root"
          by (rule 1[OF `m_caps s cid = Some c` False Some hlt])
        have rhs: "descends s cid root \<longleftrightarrow> descends s pid root"
        proof
          assume "descends s cid root"
          then show "descends s pid root"
            using `m_caps s cid = Some c` False Some by (cases rule: descends.cases) auto
        next
          assume hd: "descends s pid root"
          show "descends s cid root"
            by (rule descends.descends_step[OF `m_caps s cid = Some c` Some hd])
        qed
        show ?thesis
          using `m_caps s cid = Some c` False Some hlt ih rhs by simp
      qed
    qed
  qed
qed

lemma descends_b_iff:
  "wf_state s \<Longrightarrow> descends_b (m_caps s) cid root \<longleftrightarrow> descends s cid root"
  by (rule descends_b_iff_aux)

lemma descends_direct_child_exists:
  assumes "wf_state s"
      and "m_caps s cid = Some c"
      and "c_holder c \<noteq> monitor_pd"
      and "m_caps s orig = Some oc"
      and "c_parent oc = None"
      and "descends s cid orig"
  shows "\<exists>root r. m_caps s root = Some r \<and> c_parent r = Some orig \<and> descends s cid root"
proof -
  have main: "descends s cid root \<Longrightarrow> root = orig \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow>
              c_holder c \<noteq> monitor_pd \<Longrightarrow>
              \<exists>r0 r. m_caps s r0 = Some r \<and> c_parent r = Some orig \<and> descends s cid r0"
    for cid root c
  proof (induct arbitrary: c rule: descends.induct)
    case (descends_refl cid c')
    then have "cid = orig" by simp
    with assms(4,5) descends_refl.prems(2) have "c_parent c = None" by simp
    with assms(1) descends_refl.prems(2) have "c_holder c = monitor_pd"
      unfolding wf_state_def by blast
    with descends_refl.prems(3) show ?case by contradiction
  next
    case (descends_step cid c' pid root)
    from descends_step.hyps(1) descends_step.prems(2) have [simp]: "c' = c" by simp
    show ?case
    proof (cases "pid = orig")
      case True
      with descends_step.hyps(1,2) show ?thesis
        by (intro exI[of _ cid] exI[of _ c']) (auto intro: descends.descends_refl)
    next
      case False
      from descends_dom_l[OF descends_step.hyps(3)] obtain p where hp: "m_caps s pid = Some p" by blast
      have hp_nonmon: "c_holder p \<noteq> monitor_pd"
      proof
        assume "c_holder p = monitor_pd"
        with assms(1) hp have "c_parent p = None" unfolding wf_state_def by blast
        with descends_step.hyps(3) hp False descends_step.prems(1) show False
          by (cases rule: descends.cases) auto
      qed
      from descends_step.hyps(4)[OF descends_step.prems(1) hp hp_nonmon] obtain r0 r where
        hr: "m_caps s r0 = Some r" "c_parent r = Some orig" "descends s pid r0" by blast
      show ?thesis
        using hr descends_step.hyps(1,2) by (intro exI[of _ r0] exI[of _ r]) (auto intro: descends.descends_step)
    qed
  qed
  from main[OF assms(6) refl assms(2,3)] show ?thesis .
qed

lemma descends_direct_child_unique:
  assumes "wf_state s"
      and "m_caps s r1 = Some c1" and "c_parent c1 = Some orig"
      and "m_caps s r2 = Some c2" and "c_parent c2 = Some orig"
      and "m_caps s orig = Some oc" and "c_parent oc = None"
      and "descends s a r1" and "descends s a r2"
  shows "r1 = r2"
proof -
  have main: "descends s a r \<Longrightarrow> r = r1 \<Longrightarrow> descends s a r2 \<Longrightarrow> r1 = r2" for a r
  proof (induct rule: descends.induct)
    case (descends_refl cid c)
    from descends_refl.prems(2) show ?case
    proof (cases rule: descends.cases)
      case descends_refl
      with descends_refl.prems(1) show ?thesis by simp
    next
      case (descends_step c' pid)
      from assms(2) descends_step(1) descends_refl.prems(1) have "c' = c1" by simp
      with descends_step(2) assms(3) have "pid = orig" by simp
      with descends_step(3) assms(6,7) have "orig = r2"
        by (cases rule: descends.cases) auto
      with assms(4,5,6,7) have False by simp
      then show ?thesis ..
    qed
  next
    case (descends_step cid c pid root)
    show ?case
    proof (cases "cid = r2")
      case True
      from descends_step.hyps(1,2) True assms(4,5) have "pid = orig" by simp
      with descends_step.hyps(3) assms(6,7) have "orig = root"
        by (cases rule: descends.cases) auto
      with assms(2,3,6,7) descends_step.prems(1) have False by simp
      then show ?thesis ..
    next
      case False
      from descends_step.prems(2) descends_step.hyps(1,2) False have "descends s pid r2"
        by (cases rule: descends.cases) auto
      from descends_step.hyps(4)[OF descends_step.prems(1) this] show ?thesis .
    qed
  qed
  from main[OF assms(8) refl assms(9)] show ?thesis .
qed

section \<open>Invariant predicates (I2 to I7)\<close>

(* I2: Every non-monitor capability descends from the monitor's original. *)
definition inv_cdt_revocable :: "monitor_state \<Rightarrow> bool" where
  "inv_cdt_revocable s \<equiv>
    \<forall>cid c. m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<longrightarrow>
      (\<exists>orig. m_originals s (c_obj c) = Some orig \<and> descends s cid orig)"

(* I3: No two live capabilities to the same object share a badge unless they
   descend from the same direct child of the monitor's original. *)
definition same_subtree :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> cap_id \<Rightarrow> cap_id \<Rightarrow> bool" where
  "same_subtree s oid a b \<equiv>
    \<exists>root r orig.
      m_originals s oid = Some orig \<and>
      m_caps s root = Some r \<and>
      c_parent r = Some orig \<and>
      descends s a root \<and>
      descends s b root"

definition inv_badge_unique :: "monitor_state \<Rightarrow> bool" where
  "inv_badge_unique s \<equiv>
    \<forall>id1 c1 id2 c2 b.
      m_caps s id1 = Some c1 \<and> m_caps s id2 = Some c2 \<and>
      c_obj c1 = c_obj c2 \<and>
      c_badge c1 = Some b \<and> c_badge c2 = Some b \<longrightarrow>
        id1 = id2 \<or> same_subtree s (c_obj c1) id1 id2"

(* I4: Every derived capability has rights no wider than its parent. *)
definition inv_rights_monotonic :: "monitor_state \<Rightarrow> bool" where
  "inv_rights_monotonic s \<equiv>
    \<forall>cid c pid p.
      m_caps s cid = Some c \<and> c_parent c = Some pid \<and> m_caps s pid = Some p \<longrightarrow>
        c_rights c \<subseteq> c_rights p"

(* I5: A non-monitor domain holds Write or Call only if its taint is admitted
   by the target object's clearance. *)
definition inv_flow_admissible :: "monitor_state \<Rightarrow> bool" where
  "inv_flow_admissible s \<equiv>
    \<forall>cid c obj pd.
      m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
      m_objects s (c_obj c) = Some obj \<and>
      m_pds s (c_holder c) = Some pd \<and>
      (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<longrightarrow>
        admits obj (p_taint pd)"

(* I6: Domain taint never decreases across a transition from s to s'. *)
definition inv_taint_monotonic :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "inv_taint_monotonic s s' \<equiv>
    \<forall>pd_name p. m_pds s pd_name = Some p \<longrightarrow>
      (\<exists>p'. m_pds s' pd_name = Some p' \<and> p_taint p \<subseteq> p_taint p')"

(* Buffer mapping consistency: every non-monitor, non-server mapped domain
   holds a live Read or Write capability to the buffer. *)
definition inv_buffer_mapped :: "monitor_state \<Rightarrow> bool" where
  "inv_buffer_mapped s \<equiv>
    \<forall>oid obj pd.
      m_objects s oid = Some obj \<and> o_kind obj = Buffer \<and>
      pd \<in> o_mapped obj \<and> pd \<noteq> monitor_pd \<and> o_server obj \<noteq> Some pd \<longrightarrow>
        (\<exists>cid c. m_caps s cid = Some c \<and> c_holder c = pd \<and> c_obj c = oid \<and>
                 (Read \<in> c_rights c \<or> Write \<in> c_rights c))"

definition all_invariants :: "monitor_state \<Rightarrow> bool" where
  "all_invariants s \<equiv>
    wf_state s \<and>
    inv_cdt_revocable s \<and>
    inv_badge_unique s \<and>
    inv_rights_monotonic s \<and>
    inv_flow_admissible s \<and>
    inv_buffer_mapped s"

(* Capabilities accessed by a domain action (for THM-01 CSpace confinement). *)
definition action_uses_caps :: "action \<Rightarrow> (pd_id \<times> cap_id) set" where
  "action_uses_caps act \<equiv>
    case act of
      ActRead h cid        \<Rightarrow> {(h, cid)}
    | ActWrite h cid _     \<Rightarrow> {(h, cid)}
    | ActCall h cid _ _    \<Rightarrow> {(h, cid)}
    | ActSend h cid _      \<Rightarrow> {(h, cid)}
    | ActCopy h cid _      \<Rightarrow> {(h, cid)}
    | ActTransfer h c v _  \<Rightarrow> {(h, c), (h, v)}
    | _                    \<Rightarrow> {}"

(* Clean-up postcondition for revocation and narrowing (I7, THM-07). *)
definition victim_cleanup_ok :: "monitor_state \<Rightarrow> cap \<Rightarrow> right set \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "victim_cleanup_ok s v removed s' \<equiv>
    case m_objects s (c_obj v) of
      None \<Rightarrow> True
    | Some obj \<Rightarrow>
        (o_kind obj = Buffer \<and> (Read \<in> removed \<or> Write \<in> removed) \<longrightarrow>
          (\<forall>obj'. m_objects s' (c_obj v) = Some obj' \<longrightarrow>
            (c_holder v \<noteq> monitor_pd \<and> o_server obj' \<noteq> Some (c_holder v) \<and>
             \<not> has_rw_cap s' (c_holder v) (c_obj v) \<longrightarrow> c_holder v \<notin> o_mapped obj') \<and>
            (o_mapped obj' - server_set obj' = {} \<longrightarrow>
              o_contents obj' = '''' \<and> o_label obj' = o_base_label obj'))) \<and>
        ((o_kind obj = Tool \<or> o_kind obj = Sanitiser) \<longrightarrow>
          (\<forall>b obj'. c_badge v = Some b \<and> m_objects s' (c_obj v) = Some obj' \<longrightarrow>
            (Write \<in> removed \<and> \<not> has_badge_right s' (c_obj v) b Write \<longrightarrow>
              (\<forall>(b', _, _) \<in> set (o_queue obj'). b' \<noteq> b)) \<and>
            (Call \<in> removed \<and> \<not> has_badge_right s' (c_obj v) b Call \<longrightarrow>
              (\<forall>(b', _, _) \<in> set (o_inflight obj'). b' \<noteq> b))))"

definition cleanup_holds_after :: "monitor_state \<Rightarrow> action \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "cleanup_holds_after s act s' \<equiv>
    case act of
      OpRevoke _ cid \<Rightarrow>
        (\<forall>vid. m_caps s' vid \<noteq> None \<longrightarrow> \<not> descends s vid cid) \<and>
        m_caps s' cid = None \<and>
        inv_buffer_mapped s' \<and>
        (\<forall>vid v. m_caps s vid = Some v \<and> descends s vid cid \<longrightarrow>
          victim_cleanup_ok s v (c_rights v) s') \<and>
        (\<forall>pn p. m_pds s' pn = Some p \<longrightarrow> p_running p)
    | OpNarrow _ cid rs \<Rightarrow>
        (case m_caps s cid of
          None \<Rightarrow> True
        | Some cap \<Rightarrow>
            (\<forall>vid. vid \<noteq> cid \<and> m_caps s' vid \<noteq> None \<longrightarrow> \<not> descends s vid cid) \<and>
            m_caps s' cid = Some (cap\<lparr> c_rights := rs \<rparr>) \<and>
            inv_buffer_mapped s' \<and>
            (\<forall>vid v. m_caps s vid = Some v \<and> vid \<noteq> cid \<and> descends s vid cid \<longrightarrow>
              victim_cleanup_ok s v (c_rights v) s') \<and>
            victim_cleanup_ok s cap (c_rights cap - rs) s' \<and>
            (\<forall>pn p. m_pds s' pn = Some p \<longrightarrow> p_running p))
    | _ \<Rightarrow> True"

section \<open>Basic helper lemmas\<close>

lemma set_live_caps_iff:
  assumes "wf_state s"
  shows "c \<in> set (live_caps s) \<longleftrightarrow> m_caps s (c_id c) = Some c"
proof
  assume "c \<in> set (live_caps s)"
  then obtain cid where "cid < m_next_id s" and "m_caps s cid = Some c"
    unfolding live_caps_def List.map_filter_def by auto
  with assms have "c_id c = cid" unfolding wf_state_def by blast
  with `m_caps s cid = Some c` show "m_caps s (c_id c) = Some c" by simp
next
  assume h: "m_caps s (c_id c) = Some c"
  with assms have hlt: "c_id c < m_next_id s" unfolding wf_state_def by blast
  show "c \<in> set (live_caps s)"
    unfolding live_caps_def List.map_filter_def set_map
    by (rule image_eqI[of _ _ "c_id c"]) (auto simp: h hlt)
qed

lemma has_rw_cap_iff:
  assumes "wf_state s"
  shows "has_rw_cap s holder oid \<longleftrightarrow>
    (\<exists>cid c. m_caps s cid = Some c \<and> c_holder c = holder \<and> c_obj c = oid \<and>
             (Read \<in> c_rights c \<or> Write \<in> c_rights c))"
  unfolding has_rw_cap_def Bex_def set_live_caps_iff[OF assms]
  using assms unfolding wf_state_def by blast

lemma badge_free_iff:
  assumes "wf_state s"
  shows "badge_free s oid b \<longleftrightarrow>
    (\<forall>cid c. m_caps s cid = Some c \<longrightarrow> \<not> (c_obj c = oid \<and> c_badge c = Some b))"
  unfolding badge_free_def Ball_def set_live_caps_iff[OF assms]
  using assms unfolding wf_state_def by blast

lemma delete_map_keys_apply:
  "delete_map_keys ids m k = (if k \<in> set ids then None else m k)"
  unfolding delete_map_keys_def
  by (induct ids arbitrary: m) auto

lemma inv_taint_monotonic_refl [simp]: "inv_taint_monotonic s s"
  unfolding inv_taint_monotonic_def by auto

lemma inv_taint_monotonic_trans:
  "\<lbrakk> inv_taint_monotonic s1 s2; inv_taint_monotonic s2 s3 \<rbrakk> \<Longrightarrow> inv_taint_monotonic s1 s3"
  unfolding inv_taint_monotonic_def by (meson subset_trans)

lemma inv_taint_monotonic_of_eq_pds:
  "m_pds s' = m_pds s \<Longrightarrow> inv_taint_monotonic s s'"
  unfolding inv_taint_monotonic_def by auto

lemma descends_mono_caps:
  assumes "\<forall>cid c. m_caps s cid = Some c \<longrightarrow> m_caps s' cid = Some c"
  shows "descends s a b \<Longrightarrow> descends s' a b"
  by (induct rule: descends.induct) (auto intro: descends.intros dest: assms[rule_format])

lemma descends_cong_caps:
  "m_caps s' = m_caps s \<Longrightarrow> descends s' a b = descends s a b"
  by (rule iffI; rule descends_mono_caps) auto

lemma invs_update_obj_fields:
  assumes "all_invariants s"
      and "m_objects s oid = Some obj"
      and "o_name obj' = o_name obj"
      and "o_kind obj' = o_kind obj"
      and "o_clearance obj' = o_clearance obj"
      and "o_server obj' = o_server obj"
      and "o_kind obj = Buffer \<longrightarrow> o_mapped obj' \<subseteq> o_mapped obj"
  shows "all_invariants (s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj') \<rparr>)"
proof -
  let ?s' = "s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj') \<rparr>"
  have desc_eq: "\<And>a b. descends ?s' a b = descends s a b"
    by (rule descends_cong_caps) simp
  have wf': "wf_state ?s'"
    using assms(1-6) unfolding all_invariants_def wf_state_def by auto
  have cdt': "inv_cdt_revocable ?s'"
  proof -
    have "inv_cdt_revocable s" using assms(1) unfolding all_invariants_def by blast
    then show ?thesis unfolding inv_cdt_revocable_def by (simp add: desc_eq)
  qed
  have badge': "inv_badge_unique ?s'"
  proof -
    have "inv_badge_unique s" using assms(1) unfolding all_invariants_def by blast
    then show ?thesis unfolding inv_badge_unique_def same_subtree_def by (simp add: desc_eq)
  qed
  have rights': "inv_rights_monotonic ?s'"
  proof -
    have "inv_rights_monotonic s" using assms(1) unfolding all_invariants_def by blast
    then show ?thesis unfolding inv_rights_monotonic_def by simp
  qed
  have flow': "inv_flow_admissible ?s'"
    using assms(1,2,5) unfolding all_invariants_def inv_flow_admissible_def admits_def
    by (auto split: if_splits)
  have map': "inv_buffer_mapped ?s'"
    using assms(1,2,4,6,7) unfolding all_invariants_def inv_buffer_mapped_def
    by (auto split: if_splits)
  show ?thesis
    using wf' cdt' badge' rights' flow' map' unfolding all_invariants_def by blast
qed

section \<open>Initial state and object registration\<close>

lemma init_state_all_invariants: "all_invariants init_state"
  unfolding all_invariants_def wf_state_def inv_cdt_revocable_def inv_badge_unique_def
    inv_rights_monotonic_def inv_flow_admissible_def inv_buffer_mapped_def init_state_def
  by simp

lemma ensure_pd_taint_mono: "inv_taint_monotonic s (ensure_pd pn s)"
  unfolding ensure_pd_def inv_taint_monotonic_def
  by (cases "m_pds s pn") auto

lemma ensure_pd_all_invariants:
  assumes "all_invariants s"
  shows "all_invariants (ensure_pd pn s)"
proof (cases "m_pds s pn")
  case (Some p)
  then show ?thesis using assms unfolding ensure_pd_def by simp
next
  case None
  let ?s' = "s\<lparr> m_pds := (m_pds s)(pn \<mapsto> \<lparr> p_name = pn, p_taint = {}, p_running = True \<rparr>) \<rparr>"
  have desc_eq: "\<And>a b. descends ?s' a b = descends s a b"
    by (rule descends_cong_caps) simp
  have "all_invariants ?s'"
    using assms None desc_eq
    unfolding all_invariants_def wf_state_def inv_cdt_revocable_def inv_badge_unique_def
      same_subtree_def inv_rights_monotonic_def inv_flow_admissible_def inv_buffer_mapped_def
    by (auto simp: admits_def split: option.splits if_splits)
  with None show ?thesis unfolding ensure_pd_def by simp
qed

lemma add_object_preserves_all_invariants:
  assumes "all_invariants s" and "add_object obj s = Some s'"
  shows "all_invariants s'"
proof -
  let ?oid = "o_name obj"
  from assms(2) have hnew: "?oid \<notin> dom (m_objects s)"
    unfolding add_object_def Let_def by (auto split: if_splits)
  define clr where "clr = (
    if o_kind obj = Sanitiser then None
    else if o_external obj \<and> o_clearance obj = None then Some {}
    else o_clearance obj)"
  define mapped where "mapped = (
    case o_server obj of
      Some srv \<Rightarrow> if o_kind obj = Buffer then {srv} else {}
    | None \<Rightarrow> {})"
  define obj' where "obj' = obj\<lparr>
    o_base_label := o_label obj,
    o_clearance  := clr,
    o_mapped     := mapped,
    o_queue      := [],
    o_inflight   := [],
    o_received   := []
  \<rparr>"
  define s1 where "s1 = (case o_server obj of Some srv \<Rightarrow> ensure_pd srv s | None \<Rightarrow> s)"
  define cid where "cid = m_next_id s1"
  define orig_cap where "orig_cap = \<lparr>
    c_id     = cid,
    c_holder = monitor_pd,
    c_obj    = ?oid,
    c_rights = all_rights,
    c_badge  = None,
    c_parent = None
  \<rparr>"
  have s'_eq: "s' = s1\<lparr>
    m_objects   := (m_objects s1)(?oid \<mapsto> obj'),
    m_caps      := (m_caps s1)(cid \<mapsto> orig_cap),
    m_originals := (m_originals s1)(?oid \<mapsto> cid),
    m_next_id   := Suc cid
  \<rparr>"
    using assms(2) hnew
    unfolding add_object_def Let_def clr_def mapped_def obj'_def s1_def cid_def orig_cap_def
    by simp
  have hs1: "all_invariants s1"
    using assms(1) unfolding s1_def
    by (cases "o_server obj") (auto intro: ensure_pd_all_invariants)
  have hobj_s1_none: "m_objects s1 ?oid = None"
    using hnew unfolding s1_def ensure_pd_def dom_def
    by (cases "o_server obj") (auto split: option.splits)
  have hcap_fresh: "m_caps s1 cid = None"
    using hs1 unfolding all_invariants_def wf_state_def cid_def
    by (metis less_irrefl option.exhaust)
  have hcaps_mono: "\<forall>k c. m_caps s1 k = Some c \<longrightarrow> m_caps s' k = Some c"
    using s'_eq hcap_fresh by auto
  have horig_none: "m_originals s1 ?oid = None"
    using hs1 hobj_s1_none unfolding all_invariants_def wf_state_def
    by (meson option.exhaust)
  have hs1_srv: "\<forall>srv. o_server obj' = Some srv \<longrightarrow> m_pds s' srv \<noteq> None"
    using s'_eq unfolding s1_def obj'_def ensure_pd_def
    by (auto split: option.splits)
  have hwf: "wf_state s'"
  proof -
    have h1: "m_pds s' monitor_pd \<noteq> None"
      using hs1 s'_eq unfolding all_invariants_def wf_state_def by simp
    have h2: "\<forall>pn p. m_pds s' pn = Some p \<longrightarrow> p_name p = pn \<and> p_running p"
      using hs1 s'_eq unfolding all_invariants_def wf_state_def by simp
    have h3: "1 \<le> m_next_id s'"
      using hs1 s'_eq unfolding all_invariants_def wf_state_def cid_def by simp
    have h4: "\<forall>k c. m_caps s' k = Some c \<longrightarrow>
      c_id c = k \<and> k < m_next_id s' \<and> m_objects s' (c_obj c) \<noteq> None \<and>
      m_pds s' (c_holder c) \<noteq> None \<and> (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
      (\<forall>pid. c_parent c = Some pid \<longrightarrow>
        pid < k \<and> (\<exists>p. m_caps s' pid = Some p \<and> c_obj p = c_obj c \<and>
                       (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))"
    proof (intro allI impI)
      fix k c assume hk: "m_caps s' k = Some c"
      show "c_id c = k \<and> k < m_next_id s' \<and> m_objects s' (c_obj c) \<noteq> None \<and>
        m_pds s' (c_holder c) \<noteq> None \<and> (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
        (\<forall>pid. c_parent c = Some pid \<longrightarrow>
          pid < k \<and> (\<exists>p. m_caps s' pid = Some p \<and> c_obj p = c_obj c \<and>
                         (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))"
      proof (cases "k = cid")
        case True
        with hk s'_eq have [simp]: "c = orig_cap" by simp
        show ?thesis using hs1 s'_eq True
          unfolding all_invariants_def wf_state_def cid_def orig_cap_def by auto
      next
        case False
        with hk s'_eq have hks1: "m_caps s1 k = Some c" by simp
        from hs1 hks1 have hwf_c:
          "c_id c = k \<and> k < cid \<and> m_objects s1 (c_obj c) \<noteq> None \<and>
           m_pds s1 (c_holder c) \<noteq> None \<and> (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
           (\<forall>pid. c_parent c = Some pid \<longrightarrow>
             pid < k \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
                            (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))"
          unfolding all_invariants_def wf_state_def cid_def by blast
        have "m_objects s' (c_obj c) \<noteq> None" using hwf_c s'_eq by auto
        moreover have "(\<forall>pid. c_parent c = Some pid \<longrightarrow>
          pid < k \<and> (\<exists>p. m_caps s' pid = Some p \<and> c_obj p = c_obj c \<and>
                         (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))"
        proof (intro allI impI)
          fix pid assume hp: "c_parent c = Some pid"
          from hwf_c hp obtain p where
            hlt: "pid < k" and hps: "m_caps s1 pid = Some p" and
            ho: "c_obj p = c_obj c" and hb: "c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p"
            by blast
          have "m_caps s' pid = Some p" using hps hcaps_mono by blast
          then show "pid < k \<and> (\<exists>p. m_caps s' pid = Some p \<and> c_obj p = c_obj c \<and>
            (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p))"
            using hlt ho hb by blast
        qed
        ultimately show ?thesis using hwf_c s'_eq by auto
      qed
    qed
    have h5: "\<forall>oid0 o0. m_objects s' oid0 = Some o0 \<longrightarrow>
      o_name o0 = oid0 \<and>
      (\<exists>orig oc. m_originals s' oid0 = Some orig \<and> m_caps s' orig = Some oc \<and>
        c_holder oc = monitor_pd \<and> c_obj oc = oid0 \<and> c_parent oc = None \<and>
        c_rights oc = all_rights \<and> c_badge oc = None) \<and>
      (o_kind o0 = Sanitiser \<longrightarrow> o_clearance o0 = None) \<and>
      (\<forall>srv. o_server o0 = Some srv \<longrightarrow> m_pds s' srv \<noteq> None)"
    proof (intro allI impI)
      fix oid0 o0 assume ho0: "m_objects s' oid0 = Some o0"
      show "o_name o0 = oid0 \<and>
        (\<exists>orig oc. m_originals s' oid0 = Some orig \<and> m_caps s' orig = Some oc \<and>
          c_holder oc = monitor_pd \<and> c_obj oc = oid0 \<and> c_parent oc = None \<and>
          c_rights oc = all_rights \<and> c_badge oc = None) \<and>
        (o_kind o0 = Sanitiser \<longrightarrow> o_clearance o0 = None) \<and>
        (\<forall>srv. o_server o0 = Some srv \<longrightarrow> m_pds s' srv \<noteq> None)"
      proof (cases "oid0 = ?oid")
        case True
        with ho0 s'_eq have "o0 = obj'" by simp
        with True s'_eq hs1_srv show ?thesis
          unfolding obj'_def clr_def orig_cap_def by auto
      next
        case False
        with ho0 s'_eq have ho_s1: "m_objects s1 oid0 = Some o0" by simp
        from hs1 ho_s1 obtain orig oc where
          "m_originals s1 oid0 = Some orig" "m_caps s1 orig = Some oc"
          "c_holder oc = monitor_pd" "c_obj oc = oid0" "c_parent oc = None"
          "c_rights oc = all_rights" "c_badge oc = None"
          unfolding all_invariants_def wf_state_def by blast
        moreover from hcaps_mono `m_caps s1 orig = Some oc` have "m_caps s' orig = Some oc" by blast
        ultimately show ?thesis
          using hs1 ho_s1 s'_eq False unfolding all_invariants_def wf_state_def by auto
      qed
    qed
    have h6: "\<forall>oid0 orig. m_originals s' oid0 = Some orig \<longrightarrow> m_objects s' oid0 \<noteq> None"
      using hs1 s'_eq unfolding all_invariants_def wf_state_def by (auto split: if_splits)
    show ?thesis using h1 h2 h3 h4 h5 h6 unfolding wf_state_def by blast
  qed
  have hcdt: "inv_cdt_revocable s'"
  proof (unfold inv_cdt_revocable_def, intro allI impI)
    fix k c assume "m_caps s' k = Some c \<and> c_holder c \<noteq> monitor_pd"
    with s'_eq have hc: "m_caps s1 k = Some c" and hn: "c_holder c \<noteq> monitor_pd"
      unfolding orig_cap_def by (auto split: if_splits)
    from hs1 hc hn obtain orig where
      ho: "m_originals s1 (c_obj c) = Some orig" and hd: "descends s1 k orig"
      unfolding all_invariants_def inv_cdt_revocable_def by blast
    from ho horig_none have "c_obj c \<noteq> ?oid" by auto
    with ho s'_eq have "m_originals s' (c_obj c) = Some orig" by simp
    moreover have "descends s' k orig" by (rule descends_mono_caps[OF hcaps_mono hd])
    ultimately show "\<exists>orig. m_originals s' (c_obj c) = Some orig \<and> descends s' k orig" by blast
  qed
  have hbadge: "inv_badge_unique s'"
  proof (unfold inv_badge_unique_def, intro allI impI)
    fix id1 c1 id2 c2 b
    assume h: "m_caps s' id1 = Some c1 \<and> m_caps s' id2 = Some c2 \<and>
      c_obj c1 = c_obj c2 \<and> c_badge c1 = Some b \<and> c_badge c2 = Some b"
    from h s'_eq have hc1: "m_caps s1 id1 = Some c1" and hc2: "m_caps s1 id2 = Some c2"
      unfolding orig_cap_def by (auto split: if_splits)
    from hs1 hc1 hc2 h have "id1 = id2 \<or> same_subtree s1 (c_obj c1) id1 id2"
      unfolding all_invariants_def inv_badge_unique_def by blast
    moreover {
      assume "same_subtree s1 (c_obj c1) id1 id2"
      then obtain root r orig where
        ho: "m_originals s1 (c_obj c1) = Some orig" and hr: "m_caps s1 root = Some r" and
        hp: "c_parent r = Some orig" and d1: "descends s1 id1 root" and d2: "descends s1 id2 root"
        unfolding same_subtree_def by blast
      from ho horig_none have "c_obj c1 \<noteq> ?oid" by auto
      with ho s'_eq have "m_originals s' (c_obj c1) = Some orig" by simp
      then have "same_subtree s' (c_obj c1) id1 id2"
        using hr hp d1 d2 hcaps_mono
        unfolding same_subtree_def by (auto intro: descends_mono_caps)
    }
    ultimately show "id1 = id2 \<or> same_subtree s' (c_obj c1) id1 id2" by blast
  qed
  have hrights: "inv_rights_monotonic s'"
    using hs1 s'_eq unfolding all_invariants_def inv_rights_monotonic_def orig_cap_def
    by (simp split: if_splits) (blast)
  have hflow: "inv_flow_admissible s'"
  proof (unfold inv_flow_admissible_def, intro allI impI)
    fix k c o0 pd
    assume h: "m_caps s' k = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
      m_objects s' (c_obj c) = Some o0 \<and> m_pds s' (c_holder c) = Some pd \<and>
      (Write \<in> c_rights c \<or> Call \<in> c_rights c)"
    from h s'_eq have hc: "m_caps s1 k = Some c" unfolding orig_cap_def by (auto split: if_splits)
    from hs1 hc have "m_objects s1 (c_obj c) \<noteq> None" unfolding all_invariants_def wf_state_def by blast
    with hobj_s1_none have "c_obj c \<noteq> ?oid" by auto
    have ho1: "m_objects s1 (c_obj c) = Some o0" and hpd1: "m_pds s1 (c_holder c) = Some pd"
      using h s'_eq `c_obj c \<noteq> ?oid` by simp_all
    from hs1 hc h ho1 hpd1 show "admits o0 (p_taint pd)"
      unfolding all_invariants_def inv_flow_admissible_def by blast
  qed
  have hmap: "inv_buffer_mapped s'"
  proof (unfold inv_buffer_mapped_def, intro allI impI)
    fix oid0 o0 pd
    assume h: "m_objects s' oid0 = Some o0 \<and> o_kind o0 = Buffer \<and>
      pd \<in> o_mapped o0 \<and> pd \<noteq> monitor_pd \<and> o_server o0 \<noteq> Some pd"
    have "oid0 \<noteq> ?oid"
    proof
      assume "oid0 = ?oid"
      with h s'_eq have "pd \<in> mapped" and "o_kind obj = Buffer" and "o_server obj \<noteq> Some pd"
        unfolding obj'_def by auto
      then show False unfolding mapped_def by (cases "o_server obj") auto
    qed
    with h s'_eq have "m_objects s1 oid0 = Some o0" by simp
    with hs1 h hcaps_mono show "\<exists>k c. m_caps s' k = Some c \<and> c_holder c = pd \<and> c_obj c = oid0 \<and>
      (Read \<in> c_rights c \<or> Write \<in> c_rights c)"
      unfolding all_invariants_def inv_buffer_mapped_def by blast
  qed
  show ?thesis using hwf hcdt hbadge hrights hflow hmap unfolding all_invariants_def by blast
qed

section \<open>Clean-up, revocation and tainting preservation\<close>

lemma cleanup_one_preserves_meta:
  "m_caps (cleanup_one v rem s) = m_caps s"
  "m_pds (cleanup_one v rem s) = m_pds s"
  "m_originals (cleanup_one v rem s) = m_originals s"
  "m_next_id (cleanup_one v rem s) = m_next_id s"
  unfolding cleanup_one_def Let_def
  by (auto split: option.splits if_splits)

lemma cleanup_one_preserves_obj_meta:
  "m_objects (cleanup_one v rem s) oid = None \<longleftrightarrow> m_objects s oid = None"
  "\<lbrakk> m_objects s oid = Some obj; m_objects (cleanup_one v rem s) oid = Some obj' \<rbrakk> \<Longrightarrow>
     o_name obj' = o_name obj \<and> o_kind obj' = o_kind obj \<and>
     o_base_label obj' = o_base_label obj \<and>
     o_clearance obj' = o_clearance obj \<and> o_server obj' = o_server obj \<and>
     o_mapped obj' \<subseteq> o_mapped obj \<and>
     (o_mapped obj - server_set obj = {} \<and>
      o_contents obj = '''' \<and> o_label obj = o_base_label obj \<longrightarrow>
        o_contents obj' = '''' \<and> o_label obj' = o_base_label obj') \<and>
     set (o_queue obj') \<subseteq> set (o_queue obj) \<and>
     set (o_inflight obj') \<subseteq> set (o_inflight obj)"
proof -
  show "m_objects (cleanup_one v rem s) oid = None \<longleftrightarrow> m_objects s oid = None"
  proof (cases "m_objects s (c_obj v)")
    case None
    then show ?thesis unfolding cleanup_one_def Let_def by simp
  next
    case (Some ob)
    show ?thesis
    proof (cases "o_kind ob")
      case Buffer
      with Some show ?thesis unfolding cleanup_one_def Let_def by (auto split: if_splits)
    next
      case Store
      with Some show ?thesis unfolding cleanup_one_def Let_def by simp
    next
      case Tool
      with Some show ?thesis unfolding cleanup_one_def Let_def by (cases "c_badge v") auto
    next
      case Sanitiser
      with Some show ?thesis unfolding cleanup_one_def Let_def by (cases "c_badge v") auto
    qed
  qed
next
  assume h0: "m_objects s oid = Some obj"
     and h1: "m_objects (cleanup_one v rem s) oid = Some obj'"
  show "o_name obj' = o_name obj \<and> o_kind obj' = o_kind obj \<and>
     o_base_label obj' = o_base_label obj \<and>
     o_clearance obj' = o_clearance obj \<and> o_server obj' = o_server obj \<and>
     o_mapped obj' \<subseteq> o_mapped obj \<and>
     (o_mapped obj - server_set obj = {} \<and>
      o_contents obj = '''' \<and> o_label obj = o_base_label obj \<longrightarrow>
        o_contents obj' = '''' \<and> o_label obj' = o_base_label obj') \<and>
     set (o_queue obj') \<subseteq> set (o_queue obj) \<and>
     set (o_inflight obj') \<subseteq> set (o_inflight obj)"
  proof (cases "oid = c_obj v")
    case False
    with h0 h1 have "obj' = obj"
      unfolding cleanup_one_def Let_def by (auto split: option.splits if_splits)
    then show ?thesis by simp
  next
    case True
    with h0 have hcv: "m_objects s (c_obj v) = Some obj" by simp
    show ?thesis
    proof (cases "o_kind obj")
      case Buffer
      with hcv h1 True show ?thesis
        unfolding cleanup_one_def Let_def server_set_def
        by (cases "Read \<in> rem \<or> Write \<in> rem") (auto split: if_splits)
    next
      case Store
      with hcv h1 True show ?thesis
        unfolding cleanup_one_def Let_def by simp
    next
      case Tool
      with hcv h1 True show ?thesis
        unfolding cleanup_one_def Let_def
        by (cases "c_badge v") (auto split: if_splits)
    next
      case Sanitiser
      with hcv h1 True show ?thesis
        unfolding cleanup_one_def Let_def
        by (cases "c_badge v") (auto split: if_splits)
    qed
  qed
qed

lemma cleanup_one_preserves_struct_invs:
  assumes "wf_state s"
      and "inv_cdt_revocable s"
      and "inv_badge_unique s"
      and "inv_rights_monotonic s"
  shows "wf_state (cleanup_one v rem s) \<and>
         inv_cdt_revocable (cleanup_one v rem s) \<and>
         inv_badge_unique (cleanup_one v rem s) \<and>
         inv_rights_monotonic (cleanup_one v rem s)"
proof -
  let ?s' = "cleanup_one v rem s"
  have meta: "m_caps ?s' = m_caps s" "m_pds ?s' = m_pds s"
    "m_originals ?s' = m_originals s" "m_next_id ?s' = m_next_id s"
    by (simp_all add: cleanup_one_preserves_meta)
  have desc_eq: "\<And>a b. descends ?s' a b = descends s a b"
    by (rule descends_cong_caps) (simp add: meta(1))
  have ometa:
    "\<And>oid. (m_objects ?s' oid = None) = (m_objects s oid = None)"
    "\<And>oid obj obj'. m_objects s oid = Some obj \<Longrightarrow> m_objects ?s' oid = Some obj' \<Longrightarrow>
       o_name obj' = o_name obj \<and> o_kind obj' = o_kind obj \<and>
       o_clearance obj' = o_clearance obj \<and> o_server obj' = o_server obj"
    using cleanup_one_preserves_obj_meta by blast+
  have wf': "wf_state ?s'"
  proof (unfold wf_state_def, intro conjI)
    show "m_pds ?s' monitor_pd \<noteq> None" using assms(1) meta(2) unfolding wf_state_def by simp
  next
    show "\<forall>pn p. m_pds ?s' pn = Some p \<longrightarrow> p_name p = pn \<and> p_running p"
      using assms(1) meta(2) unfolding wf_state_def by simp
  next
    show "1 \<le> m_next_id ?s'" using assms(1) meta(4) unfolding wf_state_def by simp
  next
    show "\<forall>cid c. m_caps ?s' cid = Some c \<longrightarrow>
      c_id c = cid \<and> cid < m_next_id ?s' \<and> m_objects ?s' (c_obj c) \<noteq> None \<and>
      m_pds ?s' (c_holder c) \<noteq> None \<and> (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
      (\<forall>pid. c_parent c = Some pid \<longrightarrow>
        pid < cid \<and> (\<exists>p. m_caps ?s' pid = Some p \<and> c_obj p = c_obj c \<and>
                       (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))"
      using assms(1) meta ometa(1) unfolding wf_state_def by auto
  next
    show "\<forall>oid obj'. m_objects ?s' oid = Some obj' \<longrightarrow>
      o_name obj' = oid \<and>
      (\<exists>orig oc. m_originals ?s' oid = Some orig \<and> m_caps ?s' orig = Some oc \<and>
        c_holder oc = monitor_pd \<and> c_obj oc = oid \<and> c_parent oc = None \<and>
        c_rights oc = all_rights \<and> c_badge oc = None) \<and>
      (o_kind obj' = Sanitiser \<longrightarrow> o_clearance obj' = None) \<and>
      (\<forall>srv. o_server obj' = Some srv \<longrightarrow> m_pds ?s' srv \<noteq> None)"
    proof (intro allI impI)
      fix oid obj' assume ho': "m_objects ?s' oid = Some obj'"
      with ometa(1)[of oid] have "m_objects s oid \<noteq> None" by simp
      then obtain obj where ho: "m_objects s oid = Some obj" by auto
      from ometa(2)[OF ho ho'] assms(1) ho meta(1,2,3) show
        "o_name obj' = oid \<and>
         (\<exists>orig oc. m_originals ?s' oid = Some orig \<and> m_caps ?s' orig = Some oc \<and>
           c_holder oc = monitor_pd \<and> c_obj oc = oid \<and> c_parent oc = None \<and>
           c_rights oc = all_rights \<and> c_badge oc = None) \<and>
         (o_kind obj' = Sanitiser \<longrightarrow> o_clearance obj' = None) \<and>
         (\<forall>srv. o_server obj' = Some srv \<longrightarrow> m_pds ?s' srv \<noteq> None)"
        unfolding wf_state_def by auto
    qed
  next
    show "\<forall>oid orig. m_originals ?s' oid = Some orig \<longrightarrow> m_objects ?s' oid \<noteq> None"
      using assms(1) meta(3) ometa(1) unfolding wf_state_def by auto
  qed
  have cdt': "inv_cdt_revocable ?s'"
    using assms(2) meta desc_eq unfolding inv_cdt_revocable_def by simp
  have badge': "inv_badge_unique ?s'"
    using assms(3) meta desc_eq unfolding inv_badge_unique_def same_subtree_def by simp
  have rights': "inv_rights_monotonic ?s'"
    using assms(4) meta unfolding inv_rights_monotonic_def by simp
  show ?thesis using wf' cdt' badge' rights' by blast
qed

lemma fold_cleanup_preserves_meta:
  "m_caps (fold (\<lambda>v st. cleanup_one v (f v) st) vs s) = m_caps s"
  "m_pds (fold (\<lambda>v st. cleanup_one v (f v) st) vs s) = m_pds s"
  "m_originals (fold (\<lambda>v st. cleanup_one v (f v) st) vs s) = m_originals s"
  "m_next_id (fold (\<lambda>v st. cleanup_one v (f v) st) vs s) = m_next_id s"
  by (induct vs arbitrary: s) (simp_all add: cleanup_one_preserves_meta)

lemma fold_cleanup_preserves_obj_meta:
  "m_objects (fold (\<lambda>v st. cleanup_one v (f v) st) vs s) oid = None \<longleftrightarrow> m_objects s oid = None"
  "\<lbrakk> m_objects s oid = Some obj;
     m_objects (fold (\<lambda>v st. cleanup_one v (f v) st) vs s) oid = Some obj' \<rbrakk> \<Longrightarrow>
     o_name obj' = o_name obj \<and> o_kind obj' = o_kind obj \<and>
     o_base_label obj' = o_base_label obj \<and>
     o_clearance obj' = o_clearance obj \<and> o_server obj' = o_server obj \<and>
     o_mapped obj' \<subseteq> o_mapped obj \<and>
     (o_mapped obj - server_set obj = {} \<and>
      o_contents obj = '''' \<and> o_label obj = o_base_label obj \<longrightarrow>
        o_contents obj' = '''' \<and> o_label obj' = o_base_label obj') \<and>
     set (o_queue obj') \<subseteq> set (o_queue obj) \<and>
     set (o_inflight obj') \<subseteq> set (o_inflight obj)"
proof (induct vs arbitrary: s obj)
  case Nil
  { case 1 show ?case by simp }
  { case 2 then show ?case by simp }
next
  case (Cons v vs)
  { case 1
    from Cons.hyps(1)[of "cleanup_one v (f v) s"] cleanup_one_preserves_obj_meta(1)[of v "f v" s oid]
    show ?case by simp }
  { case 2
    have h1: "m_objects (cleanup_one v (f v) s) oid \<noteq> None"
      using 2(1) cleanup_one_preserves_obj_meta(1) by auto
    then obtain mid where hmid: "m_objects (cleanup_one v (f v) s) oid = Some mid" by auto
    have a: "o_name mid = o_name obj \<and> o_kind mid = o_kind obj \<and>
      o_base_label mid = o_base_label obj \<and>
      o_clearance mid = o_clearance obj \<and> o_server mid = o_server obj \<and>
      o_mapped mid \<subseteq> o_mapped obj \<and>
      (o_mapped obj - server_set obj = {} \<and>
       o_contents obj = '''' \<and> o_label obj = o_base_label obj \<longrightarrow>
         o_contents mid = '''' \<and> o_label mid = o_base_label mid) \<and>
      set (o_queue mid) \<subseteq> set (o_queue obj) \<and>
      set (o_inflight mid) \<subseteq> set (o_inflight obj)"
      using cleanup_one_preserves_obj_meta(2)[OF 2(1) hmid] by simp
    have b: "o_name obj' = o_name mid \<and> o_kind obj' = o_kind mid \<and>
      o_base_label obj' = o_base_label mid \<and>
      o_clearance obj' = o_clearance mid \<and> o_server obj' = o_server mid \<and>
      o_mapped obj' \<subseteq> o_mapped mid \<and>
      (o_mapped mid - server_set mid = {} \<and>
       o_contents mid = '''' \<and> o_label mid = o_base_label mid \<longrightarrow>
         o_contents obj' = '''' \<and> o_label obj' = o_base_label mid) \<and>
      set (o_queue obj') \<subseteq> set (o_queue mid) \<and>
      set (o_inflight obj') \<subseteq> set (o_inflight mid)"
      using Cons.hyps(2)[OF hmid] 2(2) by simp
    have srv_eq: "server_set mid = server_set obj"
      using a unfolding server_set_def by simp
    show ?case using a b srv_eq by auto }
qed

lemma fold_cleanup_preserves_struct_invs:
  assumes "wf_state s"
      and "inv_cdt_revocable s"
      and "inv_badge_unique s"
      and "inv_rights_monotonic s"
  shows "wf_state (fold (\<lambda>v st. cleanup_one v (f v) st) vs s) \<and>
         inv_cdt_revocable (fold (\<lambda>v st. cleanup_one v (f v) st) vs s) \<and>
         inv_badge_unique (fold (\<lambda>v st. cleanup_one v (f v) st) vs s) \<and>
         inv_rights_monotonic (fold (\<lambda>v st. cleanup_one v (f v) st) vs s)"
  using assms
proof (induct vs arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons v vs)
  from cleanup_one_preserves_struct_invs[OF Cons.prems]
  show ?case by (simp add: Cons.hyps)
qed

lemma fold_cleanup_preserves_flow:
  assumes "inv_flow_admissible s"
  shows "inv_flow_admissible (fold (\<lambda>v st. cleanup_one v (f v) st) vs s)"
proof (unfold inv_flow_admissible_def, intro allI impI)
  let ?s' = "fold (\<lambda>v st. cleanup_one v (f v) st) vs s"
  fix cid c obj pd
  assume h: "m_caps ?s' cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
    m_objects ?s' (c_obj c) = Some obj \<and> m_pds ?s' (c_holder c) = Some pd \<and>
    (Write \<in> c_rights c \<or> Call \<in> c_rights c)"
  have hcs: "m_caps s cid = Some c" and hps: "m_pds s (c_holder c) = Some pd"
    using h fold_cleanup_preserves_meta by simp_all
  have "m_objects s (c_obj c) \<noteq> None"
    using h fold_cleanup_preserves_obj_meta(1)[where oid = "c_obj c" and vs = vs and f = f and s = s] by simp
  then obtain os where hos: "m_objects s (c_obj c) = Some os" by auto
  have hclr: "o_clearance obj = o_clearance os"
    using fold_cleanup_preserves_obj_meta(2)[OF hos] h by blast
  from assms hcs h hos hps show "admits obj (p_taint pd)"
    unfolding inv_flow_admissible_def admits_def using hclr by simp
qed

lemma fold_cleanup_establishes_buffer_mapped:
  assumes "wf_state s"
      and "inv_buffer_mapped s0"
      and "m_caps s = m_caps s0"
      and "\<And>oid. m_objects s oid \<noteq> None \<longleftrightarrow> m_objects s0 oid \<noteq> None"
      and "\<forall>oid obj obj'. m_objects s0 oid = Some obj \<and> m_objects s oid = Some obj' \<longrightarrow>
             o_kind obj' = o_kind obj \<and> o_server obj' = o_server obj \<and> o_mapped obj' \<subseteq> o_mapped obj"
      and "\<forall>oid obj obj' pd.
             m_objects s0 oid = Some obj \<and> m_objects s oid = Some obj' \<and>
             o_kind obj = Buffer \<and> pd \<in> o_mapped obj' \<and>
             pd \<noteq> monitor_pd \<and> o_server obj \<noteq> Some pd \<and>
             \<not> has_rw_cap s pd oid \<longrightarrow>
               (\<exists>v \<in> set vs. c_holder v = pd \<and> c_obj v = oid \<and>
                 (Read \<in> f v \<or> Write \<in> f v))"
  shows "inv_buffer_mapped (fold (\<lambda>v st. cleanup_one v (f v) st) vs s)"
  using assms
proof (induct vs arbitrary: s)
  case Nil
  show ?case
  proof (unfold inv_buffer_mapped_def, intro allI impI)
    fix oid0 obj' pd
    assume h: "m_objects s oid0 = Some obj' \<and> o_kind obj' = Buffer \<and>
      pd \<in> o_mapped obj' \<and> pd \<noteq> monitor_pd \<and> o_server obj' \<noteq> Some pd"
    have "m_objects s0 oid0 \<noteq> None" using Nil(4) h by auto
    then obtain obj0 where h0: "m_objects s0 oid0 = Some obj0" by auto
    have m: "o_kind obj' = o_kind obj0 \<and> o_server obj' = o_server obj0 \<and> o_mapped obj' \<subseteq> o_mapped obj0"
      using Nil(5) h0 h by blast
    have "has_rw_cap s pd oid0" using Nil(6) h0 h m by auto
    then show "\<exists>cid c. m_caps s cid = Some c \<and> c_holder c = pd \<and> c_obj c = oid0 \<and>
      (Read \<in> c_rights c \<or> Write \<in> c_rights c)"
      using has_rw_cap_iff[OF Nil(1), of pd oid0] Nil(3) by simp
  qed
next
  case (Cons v vs)
  let ?s1 = "cleanup_one v (f v) s"
  have hwf1: "wf_state ?s1"
    using Cons.prems(1) unfolding cleanup_one_def Let_def wf_state_def
    by (auto split: option.splits if_splits)
  have hcaps1: "m_caps ?s1 = m_caps s0"
    using Cons.prems(3) cleanup_one_preserves_meta(1) by simp
  have hdom1: "\<And>oid. m_objects ?s1 oid \<noteq> None \<longleftrightarrow> m_objects s0 oid \<noteq> None"
    using Cons.prems(4) cleanup_one_preserves_obj_meta(1) by simp
  have hmeta1: "\<forall>oid obj obj'. m_objects s0 oid = Some obj \<and> m_objects ?s1 oid = Some obj' \<longrightarrow>
    o_kind obj' = o_kind obj \<and> o_server obj' = o_server obj \<and> o_mapped obj' \<subseteq> o_mapped obj"
  proof (intro allI impI)
    fix oid obj obj'
    assume h0: "m_objects s0 oid = Some obj \<and> m_objects ?s1 oid = Some obj'"
    have "m_objects s oid \<noteq> None" using Cons.prems(4) h0 by auto
    then obtain mid where hm: "m_objects s oid = Some mid" by auto
    have a: "o_kind mid = o_kind obj \<and> o_server mid = o_server obj \<and> o_mapped mid \<subseteq> o_mapped obj"
      using Cons.prems(5) h0 hm by blast
    have b: "o_kind obj' = o_kind mid \<and> o_server obj' = o_server mid \<and> o_mapped obj' \<subseteq> o_mapped mid"
      using cleanup_one_preserves_obj_meta(2)[OF hm] h0 by blast
    show "o_kind obj' = o_kind obj \<and> o_server obj' = o_server obj \<and> o_mapped obj' \<subseteq> o_mapped obj"
      using a b by auto
  qed
  have hrem1: "\<forall>oid obj obj' pd.
    m_objects s0 oid = Some obj \<and> m_objects ?s1 oid = Some obj' \<and>
    o_kind obj = Buffer \<and> pd \<in> o_mapped obj' \<and>
    pd \<noteq> monitor_pd \<and> o_server obj \<noteq> Some pd \<and>
    \<not> has_rw_cap ?s1 pd oid \<longrightarrow>
      (\<exists>w \<in> set vs. c_holder w = pd \<and> c_obj w = oid \<and> (Read \<in> f w \<or> Write \<in> f w))"
  proof (intro allI impI)
    fix oid obj obj' pd
    assume h: "m_objects s0 oid = Some obj \<and> m_objects ?s1 oid = Some obj' \<and>
      o_kind obj = Buffer \<and> pd \<in> o_mapped obj' \<and>
      pd \<noteq> monitor_pd \<and> o_server obj \<noteq> Some pd \<and>
      \<not> has_rw_cap ?s1 pd oid"
    have hnrw: "\<not> has_rw_cap s pd oid"
      using h cleanup_one_preserves_meta(1,4) unfolding has_rw_cap_def live_caps_def by simp
    have "m_objects s oid \<noteq> None" using Cons.prems(4) h by auto
    then obtain mid where hm: "m_objects s oid = Some mid" by auto
    have hpd_mid: "pd \<in> o_mapped mid"
      using cleanup_one_preserves_obj_meta(2)[OF hm] h by blast
    from Cons.prems(6) h hm hpd_mid hnrw obtain w where
      hw: "w \<in> set (v # vs)" "c_holder w = pd" "c_obj w = oid" "Read \<in> f w \<or> Write \<in> f w"
      by blast
    show "\<exists>w \<in> set vs. c_holder w = pd \<and> c_obj w = oid \<and> (Read \<in> f w \<or> Write \<in> f w)"
    proof (cases "w = v")
      case False
      with hw show ?thesis by auto
    next
      case True
      with hw hm h hnrw have "o_kind mid = Buffer"
        using Cons.prems(5) by blast
      with True hw hm h hnrw have "pd \<notin> o_mapped obj'"
        unfolding cleanup_one_def Let_def by (auto split: option.splits if_splits)
      with h show ?thesis by contradiction
    qed
  qed
  from Cons.hyps[OF hwf1 Cons.prems(2) hcaps1 hdom1 hmeta1 hrem1]
  show ?case by simp
qed

lemma cleanup_one_establishes_victim_ok:
  assumes "m_objects s_orig (c_obj v) = Some obj0 \<longrightarrow>
           (\<forall>obj. m_objects s (c_obj v) = Some obj \<longrightarrow>
             o_kind obj = o_kind obj0 \<and> o_server obj = o_server obj0 \<and> o_base_label obj = o_base_label obj0)"
      and "m_objects s_orig (c_obj v) = None \<longleftrightarrow> m_objects s (c_obj v) = None"
      and "m_caps (cleanup_one v rem s) = m_caps s"
      and "m_next_id (cleanup_one v rem s) = m_next_id s"
  shows "victim_cleanup_ok s_orig v rem (cleanup_one v rem s)"
proof (unfold victim_cleanup_ok_def, cases "m_objects s_orig (c_obj v)")
  case None
  then show ?thesis by simp
next
  case (Some obj0)
  have "m_objects s (c_obj v) \<noteq> None" using assms(2) Some by auto
  then obtain obj where hobj: "m_objects s (c_obj v) = Some obj" by auto
  have hmeta: "o_kind obj = o_kind obj0 \<and> o_server obj = o_server obj0 \<and> o_base_label obj = o_base_label obj0"
    using assms(1) Some hobj by blast
  have hrw: "\<And>h o. has_rw_cap (cleanup_one v rem s) h o = has_rw_cap s h o"
    using assms(3,4) unfolding has_rw_cap_def live_caps_def by simp
  have hbr: "\<And>o b r. has_badge_right (cleanup_one v rem s) o b r = has_badge_right s o b r"
    using assms(3,4) unfolding has_badge_right_def live_caps_def by simp
  have hbuf: "o_kind obj0 = Buffer \<and> (Read \<in> rem \<or> Write \<in> rem) \<longrightarrow>
    (\<forall>obj'. m_objects (cleanup_one v rem s) (c_obj v) = Some obj' \<longrightarrow>
      (c_holder v \<noteq> monitor_pd \<and> o_server obj' \<noteq> Some (c_holder v) \<and>
       \<not> has_rw_cap (cleanup_one v rem s) (c_holder v) (c_obj v) \<longrightarrow>
         c_holder v \<notin> o_mapped obj') \<and>
      (o_mapped obj' - server_set obj' = {} \<longrightarrow>
         o_contents obj' = '''' \<and> o_label obj' = o_base_label obj'))"
    using hobj hmeta hrw unfolding cleanup_one_def Let_def server_set_def
    by (auto split: option.splits if_splits)
  have htool: "(o_kind obj0 = Tool \<or> o_kind obj0 = Sanitiser) \<longrightarrow>
    (\<forall>b obj'. c_badge v = Some b \<and> m_objects (cleanup_one v rem s) (c_obj v) = Some obj' \<longrightarrow>
      (Write \<in> rem \<and> \<not> has_badge_right (cleanup_one v rem s) (c_obj v) b Write \<longrightarrow>
        (\<forall>(b', _, _) \<in> set (o_queue obj'). b' \<noteq> b)) \<and>
      (Call \<in> rem \<and> \<not> has_badge_right (cleanup_one v rem s) (c_obj v) b Call \<longrightarrow>
        (\<forall>(b', _, _) \<in> set (o_inflight obj'). b' \<noteq> b)))"
    using hobj hmeta hbr unfolding cleanup_one_def Let_def
    by (auto split: option.splits if_splits)
  show ?thesis using Some hbuf htool by simp
qed

lemma fold_cleanup_buffer_zeroed:
  assumes "m_objects s oid = Some obj"
      and "m_objects (fold (\<lambda>w st. cleanup_one w (f w) st) vs s) oid = Some obj'"
      and "o_kind obj = Buffer"
      and "o_mapped obj' - server_set obj' = {}"
      and "o_mapped obj - server_set obj = {} \<longrightarrow>
           o_contents obj = '''' \<and> o_label obj = o_base_label obj"
  shows "o_contents obj' = '''' \<and> o_label obj' = o_base_label obj'"
  using assms
proof (induct vs arbitrary: s obj)
  case Nil
  then show ?case by simp
next
  case (Cons w ws)
  have hn: "m_objects (cleanup_one w (f w) s) oid \<noteq> None"
    using Cons.prems(1) cleanup_one_preserves_obj_meta(1) by auto
  then obtain mid where hmid: "m_objects (cleanup_one w (f w) s) oid = Some mid" by auto
  have hk_mid: "o_kind mid = Buffer"
    using cleanup_one_preserves_obj_meta(2)[OF Cons.prems(1) hmid] Cons.prems(3) by simp
  have hzero_mid: "o_mapped mid - server_set mid = {} \<longrightarrow>
    o_contents mid = '''' \<and> o_label mid = o_base_label mid"
    using Cons.prems(1) hmid Cons.prems(3,5)
    unfolding cleanup_one_def Let_def server_set_def
    by (auto split: option.splits if_splits)
  from Cons.hyps[OF hmid _ hk_mid Cons.prems(4) hzero_mid] Cons.prems(2)
  show ?case by simp
qed

lemma fold_cleanup_establishes_all_victims_ok:
  assumes "m_caps s = m_caps s_fin"
      and "m_next_id s = m_next_id s_fin"
      and "s_fin = fold (\<lambda>w st. cleanup_one w (f w) st) vs s"
      and "\<forall>oid. m_objects s_orig oid = None \<longleftrightarrow> m_objects s oid = None"
      and "\<forall>oid obj0 obj. m_objects s_orig oid = Some obj0 \<and> m_objects s oid = Some obj \<longrightarrow>
             o_kind obj = o_kind obj0 \<and> o_server obj = o_server obj0 \<and> o_base_label obj = o_base_label obj0"
      and "v \<in> set vs"
  shows "victim_cleanup_ok s_orig v (f v) s_fin"
  using assms
proof (induct vs arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons w ws)
  let ?s1 = "cleanup_one w (f w) s"
  have hcaps1: "m_caps ?s1 = m_caps s" and hnext1: "m_next_id ?s1 = m_next_id s"
    by (simp_all add: cleanup_one_preserves_meta)
  have hdom1: "\<forall>oid. m_objects s_orig oid = None \<longleftrightarrow> m_objects ?s1 oid = None"
    using Cons.prems(4) cleanup_one_preserves_obj_meta(1) by simp
  have hmeta1: "\<forall>oid obj0 obj. m_objects s_orig oid = Some obj0 \<and> m_objects ?s1 oid = Some obj \<longrightarrow>
    o_kind obj = o_kind obj0 \<and> o_server obj = o_server obj0 \<and> o_base_label obj = o_base_label obj0"
  proof (intro allI impI)
    fix oid obj0 obj
    assume h: "m_objects s_orig oid = Some obj0 \<and> m_objects ?s1 oid = Some obj"
    have "m_objects s oid \<noteq> None" using Cons.prems(4) h by auto
    then obtain mid where hm: "m_objects s oid = Some mid" by auto
    show "o_kind obj = o_kind obj0 \<and> o_server obj = o_server obj0 \<and> o_base_label obj = o_base_label obj0"
      using Cons.prems(5) h hm cleanup_one_preserves_obj_meta(2)[OF hm] by blast
  qed
  show ?case
  proof (cases "v = w")
    case False
    with Cons.prems(6) have "v \<in> set ws" by simp
    from Cons.hyps[OF _ _ _ hdom1 hmeta1 this] Cons.prems(1-3) hcaps1 hnext1
    show ?thesis by simp
  next
    case True
    have hok1: "victim_cleanup_ok s_orig w (f w) ?s1"
      by (rule cleanup_one_establishes_victim_ok)
         (simp_all add: Cons.prems(4,5) cleanup_one_preserves_meta)
    have hfin: "s_fin = fold (\<lambda>u st. cleanup_one u (f u) st) ws ?s1"
      using Cons.prems(3) by simp
    have hrw: "\<And>h o. has_rw_cap s_fin h o = has_rw_cap ?s1 h o"
      using Cons.prems(1,2) hcaps1 hnext1 unfolding has_rw_cap_def live_caps_def by simp
    have hbr: "\<And>o b r. has_badge_right s_fin o b r = has_badge_right ?s1 o b r"
      using Cons.prems(1,2) hcaps1 hnext1 unfolding has_badge_right_def live_caps_def by simp
    have "victim_cleanup_ok s_orig w (f w) s_fin"
    proof (unfold victim_cleanup_ok_def, cases "m_objects s_orig (c_obj w)")
      case None
      then show ?thesis by simp
    next
      case (Some obj0)
      show ?thesis
      proof (simp add: Some, intro conjI impI allI)
        fix obj2
        assume hbuf: "o_kind obj0 = Buffer" "Read \<in> f w \<or> Write \<in> f w"
           and ho2: "m_objects s_fin (c_obj w) = Some obj2"
        have "m_objects ?s1 (c_obj w) \<noteq> None"
          using hfin fold_cleanup_preserves_obj_meta(1)[where oid = "c_obj w" and vs = ws and f = f and s = ?s1] ho2 by simp
        then obtain obj1 where ho1: "m_objects ?s1 (c_obj w) = Some obj1" by auto
        have hk1: "o_kind obj1 = Buffer"
          using hmeta1 Some ho1 hbuf(1) by blast
        have hm: "o_server obj2 = o_server obj1 \<and> o_mapped obj2 \<subseteq> o_mapped obj1"
          using hfin fold_cleanup_preserves_obj_meta(2)[OF ho1] ho2 by blast
        have hok1': "(c_holder w \<noteq> monitor_pd \<and> o_server obj1 \<noteq> Some (c_holder w) \<and>
            \<not> has_rw_cap ?s1 (c_holder w) (c_obj w) \<longrightarrow> c_holder w \<notin> o_mapped obj1) \<and>
          (o_mapped obj1 - server_set obj1 = {} \<longrightarrow>
            o_contents obj1 = '''' \<and> o_label obj1 = o_base_label obj1)"
          using hok1 Some hbuf ho1 unfolding victim_cleanup_ok_def by simp
        have hz: "o_mapped obj2 - server_set obj2 = {} \<longrightarrow>
          o_contents obj2 = '''' \<and> o_label obj2 = o_base_label obj2"
          using fold_cleanup_buffer_zeroed[OF ho1 _ hk1] hfin ho2 hok1' by blast
        show "(c_holder w \<noteq> monitor_pd \<and> o_server obj2 \<noteq> Some (c_holder w) \<and>
            \<not> has_rw_cap s_fin (c_holder w) (c_obj w) \<longrightarrow> c_holder w \<notin> o_mapped obj2) \<and>
          (o_mapped obj2 - server_set obj2 = {} \<longrightarrow>
            o_contents obj2 = '''' \<and> o_label obj2 = o_base_label obj2)"
          using hok1' hm hrw hz by auto
      next
        fix b obj2
        assume htool: "o_kind obj0 = Tool \<or> o_kind obj0 = Sanitiser"
           and hb: "c_badge w = Some b \<and> m_objects s_fin (c_obj w) = Some obj2"
        have "m_objects ?s1 (c_obj w) \<noteq> None"
          using hfin fold_cleanup_preserves_obj_meta(1)[where oid = "c_obj w" and vs = ws and f = f and s = ?s1] hb by simp
        then obtain obj1 where ho1: "m_objects ?s1 (c_obj w) = Some obj1" by auto
        have hm: "set (o_queue obj2) \<subseteq> set (o_queue obj1) \<and>
          set (o_inflight obj2) \<subseteq> set (o_inflight obj1)"
          using hfin fold_cleanup_preserves_obj_meta(2)[OF ho1] hb by blast
        have hok1': "(Write \<in> f w \<and> \<not> has_badge_right ?s1 (c_obj w) b Write \<longrightarrow>
            (\<forall>(b', _, _) \<in> set (o_queue obj1). b' \<noteq> b)) \<and>
          (Call \<in> f w \<and> \<not> has_badge_right ?s1 (c_obj w) b Call \<longrightarrow>
            (\<forall>(b', _, _) \<in> set (o_inflight obj1). b' \<noteq> b))"
          using hok1 Some htool hb ho1 unfolding victim_cleanup_ok_def by simp
        show "(Write \<in> f w \<and> \<not> has_badge_right s_fin (c_obj w) b Write \<longrightarrow>
            (\<forall>(b', _, _) \<in> set (o_queue obj2). b' \<noteq> b)) \<and>
          (Call \<in> f w \<and> \<not> has_badge_right s_fin (c_obj w) b Call \<longrightarrow>
            (\<forall>(b', _, _) \<in> set (o_inflight obj2). b' \<noteq> b))"
          using hok1' hm hbr by blast
      qed
    qed
    with True show ?thesis by simp
  qed
qed

lemma revoke_tree_core:
  assumes "wf_state s"
      and "inv_cdt_revocable s"
      and "inv_badge_unique s"
      and "inv_rights_monotonic s"
      and "inv_buffer_mapped s"
      and "m_caps s root_id = Some root_cap"
      and "c_holder root_cap \<noteq> monitor_pd"
  shows "wf_state (revoke_tree root_id s) \<and>
         inv_cdt_revocable (revoke_tree root_id s) \<and>
         inv_badge_unique (revoke_tree root_id s) \<and>
         inv_rights_monotonic (revoke_tree root_id s) \<and>
         inv_buffer_mapped (revoke_tree root_id s) \<and>
         inv_taint_monotonic s (revoke_tree root_id s) \<and>
         (\<forall>vid. m_caps (revoke_tree root_id s) vid \<noteq> None \<longrightarrow> \<not> descends s vid root_id) \<and>
         m_caps (revoke_tree root_id s) root_id = None \<and>
         (\<forall>vid v. m_caps s vid = Some v \<and> descends s vid root_id \<longrightarrow>
           victim_cleanup_ok s v (c_rights v) (revoke_tree root_id s)) \<and>
         (\<forall>pn p. m_pds (revoke_tree root_id s) pn = Some p \<longrightarrow> p_running p) \<and>
         m_next_id (revoke_tree root_id s) = m_next_id s \<and>
         m_pds (revoke_tree root_id s) = m_pds s \<and>
         m_originals (revoke_tree root_id s) = m_originals s \<and>
         (\<forall>cid c. m_caps (revoke_tree root_id s) cid = Some c \<longleftrightarrow>
           m_caps s cid = Some c \<and> \<not> descends s cid root_id) \<and>
         (\<forall>oid. m_objects (revoke_tree root_id s) oid = None \<longleftrightarrow> m_objects s oid = None) \<and>
         (\<forall>oid o0 o1. m_objects s oid = Some o0 \<and> m_objects (revoke_tree root_id s) oid = Some o1 \<longrightarrow>
           o_clearance o1 = o_clearance o0)"
proof -
  have wf_s: "wf_state s" using assms(1) .
  define victims where "victims = filter (\<lambda>c. descends_b (m_caps s) (c_id c) root_id) (live_caps s)"
  define s1 where "s1 = s\<lparr> m_caps := delete_map_keys (map c_id victims) (m_caps s) \<rparr>"
  define s' where "s' = fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims s1"
  have rev_eq: "revoke_tree root_id s = s'"
    unfolding revoke_tree_def delete_caps_def Let_def victims_def s1_def s'_def by simp
  have hv_mem: "\<And>v. v \<in> set victims \<longleftrightarrow> m_caps s (c_id v) = Some v \<and> descends s (c_id v) root_id"
    unfolding victims_def using set_live_caps_iff[OF wf_s] descends_b_iff[OF wf_s] by simp
  have hids_mem: "\<And>cid. cid \<in> set (map c_id victims) \<longleftrightarrow>
    (\<exists>v. m_caps s cid = Some v \<and> descends s cid root_id)"
  proof
    fix cid assume "cid \<in> set (map c_id victims)"
    then obtain v where "v \<in> set victims" and "c_id v = cid" by auto
    with hv_mem show "\<exists>v. m_caps s cid = Some v \<and> descends s cid root_id" by auto
  next
    fix cid assume "\<exists>v. m_caps s cid = Some v \<and> descends s cid root_id"
    then obtain v where hv: "m_caps s cid = Some v" and hd: "descends s cid root_id" by blast
    from wf_s hv have hid: "c_id v = cid" unfolding wf_state_def by blast
    then have "v \<in> set victims" using hv hd hv_mem by simp
    with hid show "cid \<in> set (map c_id victims)" by (auto simp: image_iff)
  qed
  have hcaps_s1: "\<And>cid c. m_caps s1 cid = Some c \<longleftrightarrow> m_caps s cid = Some c \<and> \<not> descends s cid root_id"
    unfolding s1_def by (auto simp: delete_map_keys_apply hids_mem)
  have hcaps_s': "m_caps s' = m_caps s1"
    and hpds_s': "m_pds s' = m_pds s"
    and horig_s': "m_originals s' = m_originals s"
    and hnext_s': "m_next_id s' = m_next_id s"
    unfolding s'_def s1_def by (simp_all add: fold_cleanup_preserves_meta)
  have hobj_none_s': "\<And>oid. m_objects s' oid = None \<longleftrightarrow> m_objects s oid = None"
    unfolding s'_def s1_def by (simp add: fold_cleanup_preserves_obj_meta(1))
  have hobj_clr_s': "\<And>oid o0 o1. m_objects s oid = Some o0 \<Longrightarrow> m_objects s' oid = Some o1 \<Longrightarrow>
    o_clearance o1 = o_clearance o0"
    unfolding s'_def s1_def by (blast dest: fold_cleanup_preserves_obj_meta(2))
  have hdesc_s1: "\<And>a b. descends s1 a b \<longleftrightarrow> descends s a b \<and> \<not> descends s a root_id"
  proof
    fix a b assume "descends s1 a b"
    then show "descends s a b \<and> \<not> descends s a root_id"
    proof (induct rule: descends.induct)
      case (descends_refl cid c)
      with hcaps_s1 show ?case by (auto intro: descends.descends_refl)
    next
      case (descends_step cid c pid root)
      with hcaps_s1 show ?case by (auto intro: descends.descends_step)
    qed
  next
    fix a b assume "descends s a b \<and> \<not> descends s a root_id"
    then have hd: "descends s a b" and hnd: "\<not> descends s a root_id" by blast
    show "descends s1 a b"
      using hd hnd
    proof (induct rule: descends.induct)
      case (descends_refl cid c)
      with hcaps_s1 show ?case by (auto intro: descends.descends_refl)
    next
      case (descends_step cid c pid root)
      have hnd_p: "\<not> descends s pid root_id"
        using descends_step.hyps(1,2) descends_step.prems by (blast intro: descends.descends_step)
      have hcid1: "m_caps s1 cid = Some c"
        using descends_step.hyps(1) descends_step.prems hcaps_s1 by simp
      show ?case
        by (rule descends.descends_step[OF hcid1 descends_step.hyps(2) descends_step.hyps(4)[OF hnd_p]])
    qed
  qed
  have hwf_s1: "wf_state s1"
  proof -
    have h1: "m_pds s1 monitor_pd \<noteq> None" using wf_s unfolding s1_def wf_state_def by simp
    have h2: "\<forall>pn p. m_pds s1 pn = Some p \<longrightarrow> p_name p = pn \<and> p_running p"
      using wf_s unfolding s1_def wf_state_def by simp
    have h3: "1 \<le> m_next_id s1" using wf_s unfolding s1_def wf_state_def by simp
    have h4: "\<forall>cid c. m_caps s1 cid = Some c \<longrightarrow>
      c_id c = cid \<and> cid < m_next_id s1 \<and> m_objects s1 (c_obj c) \<noteq> None \<and>
      m_pds s1 (c_holder c) \<noteq> None \<and> (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
      (\<forall>pid. c_parent c = Some pid \<longrightarrow>
        pid < cid \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
                       (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))"
    proof (intro allI impI)
      fix cid c assume hc1: "m_caps s1 cid = Some c"
      with hcaps_s1 have hc: "m_caps s cid = Some c" and hnd: "\<not> descends s cid root_id" by auto
      have hp_ex: "\<forall>pid. c_parent c = Some pid \<longrightarrow>
        pid < cid \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
                       (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p))"
      proof (intro allI impI)
        fix pid assume hp: "c_parent c = Some pid"
        from wf_s hc hp obtain p where
          hlt: "pid < cid" and hps: "m_caps s pid = Some p" and
          ho: "c_obj p = c_obj c" and hb: "c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p"
          unfolding wf_state_def by blast
        have "\<not> descends s pid root_id" using hc hp hnd by (blast intro: descends_step)
        with hps hcaps_s1 have "m_caps s1 pid = Some p" by simp
        then show "pid < cid \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
          (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p))"
          using hlt ho hb by blast
      qed
      show "c_id c = cid \<and> cid < m_next_id s1 \<and> m_objects s1 (c_obj c) \<noteq> None \<and>
        m_pds s1 (c_holder c) \<noteq> None \<and> (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
        (\<forall>pid. c_parent c = Some pid \<longrightarrow>
          pid < cid \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
                         (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))"
        using wf_s hc hp_ex unfolding s1_def wf_state_def by auto
    qed
    have h5: "\<forall>oid obj. m_objects s1 oid = Some obj \<longrightarrow>
      o_name obj = oid \<and>
      (\<exists>orig oc. m_originals s1 oid = Some orig \<and> m_caps s1 orig = Some oc \<and>
        c_holder oc = monitor_pd \<and> c_obj oc = oid \<and> c_parent oc = None \<and>
        c_rights oc = all_rights \<and> c_badge oc = None) \<and>
      (o_kind obj = Sanitiser \<longrightarrow> o_clearance obj = None) \<and>
      (\<forall>srv. o_server obj = Some srv \<longrightarrow> m_pds s1 srv \<noteq> None)"
    proof (intro allI impI)
      fix oid obj assume ho: "m_objects s1 oid = Some obj"
      then have hos: "m_objects s oid = Some obj" unfolding s1_def by simp
      from wf_s hos obtain orig oc where
        hor: "m_originals s oid = Some orig" and hoc: "m_caps s orig = Some oc" and
        hch: "c_holder oc = monitor_pd" and hco: "c_obj oc = oid" and
        hcp: "c_parent oc = None" and hcr: "c_rights oc = all_rights" and hcb: "c_badge oc = None"
        unfolding wf_state_def by blast
      have "\<not> descends s orig root_id"
      proof
        assume "descends s orig root_id"
        then have "orig = root_id" using hoc hcp by (cases rule: descends.cases) auto
        with hoc hch assms(6,7) show False by simp
      qed
      with hoc hcaps_s1 have "m_caps s1 orig = Some oc" by simp
      then show "o_name obj = oid \<and>
        (\<exists>orig oc. m_originals s1 oid = Some orig \<and> m_caps s1 orig = Some oc \<and>
          c_holder oc = monitor_pd \<and> c_obj oc = oid \<and> c_parent oc = None \<and>
          c_rights oc = all_rights \<and> c_badge oc = None) \<and>
        (o_kind obj = Sanitiser \<longrightarrow> o_clearance obj = None) \<and>
        (\<forall>srv. o_server obj = Some srv \<longrightarrow> m_pds s1 srv \<noteq> None)"
        using wf_s hos hor hch hco hcp hcr hcb unfolding s1_def wf_state_def by auto
    qed
    have h6: "\<forall>oid orig. m_originals s1 oid = Some orig \<longrightarrow> m_objects s1 oid \<noteq> None"
      using wf_s unfolding s1_def wf_state_def by simp
    show ?thesis using h1 h2 h3 h4 h5 h6 unfolding wf_state_def by blast
  qed
  have hcdt_s1: "inv_cdt_revocable s1"
  proof (unfold inv_cdt_revocable_def, intro allI impI)
    fix cid c assume "m_caps s1 cid = Some c \<and> c_holder c \<noteq> monitor_pd"
    with hcaps_s1 have hc: "m_caps s cid = Some c" and hnd: "\<not> descends s cid root_id"
      and hn: "c_holder c \<noteq> monitor_pd" by auto
    from assms(2) hc hn obtain orig where
      ho: "m_originals s (c_obj c) = Some orig" and hd: "descends s cid orig"
      unfolding inv_cdt_revocable_def by blast
    show "\<exists>orig. m_originals s1 (c_obj c) = Some orig \<and> descends s1 cid orig"
      using ho hd hnd hdesc_s1 unfolding s1_def by auto
  qed
  have hbadge_s1: "inv_badge_unique s1"
  proof (unfold inv_badge_unique_def, intro allI impI)
    fix id1 c1 id2 c2 b
    assume h: "m_caps s1 id1 = Some c1 \<and> m_caps s1 id2 = Some c2 \<and>
      c_obj c1 = c_obj c2 \<and> c_badge c1 = Some b \<and> c_badge c2 = Some b"
    from h hcaps_s1 have hc1: "m_caps s id1 = Some c1" and hnd1: "\<not> descends s id1 root_id"
      and hc2: "m_caps s id2 = Some c2" and hnd2: "\<not> descends s id2 root_id" by auto
    from assms(3) hc1 hc2 h have "id1 = id2 \<or> same_subtree s (c_obj c1) id1 id2"
      unfolding inv_badge_unique_def by blast
    moreover {
      assume "same_subtree s (c_obj c1) id1 id2"
      then obtain root r orig where
        ho: "m_originals s (c_obj c1) = Some orig" and hr: "m_caps s root = Some r" and
        hp: "c_parent r = Some orig" and d1: "descends s id1 root" and d2: "descends s id2 root"
        unfolding same_subtree_def by blast
      have "\<not> descends s root root_id" using d1 hnd1 by (blast intro: descends_trans)
      with hr hcaps_s1 have hr1: "m_caps s1 root = Some r" by simp
      have "same_subtree s1 (c_obj c1) id1 id2"
        using ho hr1 hp d1 d2 hnd1 hnd2 hdesc_s1 unfolding same_subtree_def s1_def by auto
    }
    ultimately show "id1 = id2 \<or> same_subtree s1 (c_obj c1) id1 id2" by blast
  qed
  have hrights_s1: "inv_rights_monotonic s1"
    using assms(4) hcaps_s1 unfolding inv_rights_monotonic_def by auto
  have hinvs_s': "wf_state s' \<and> inv_cdt_revocable s' \<and> inv_badge_unique s' \<and>
    inv_rights_monotonic s'"
    unfolding s'_def
    by (rule fold_cleanup_preserves_struct_invs[OF hwf_s1 hcdt_s1 hbadge_s1 hrights_s1])
  have hmap_s': "inv_buffer_mapped s'"
    unfolding s'_def
  proof (rule fold_cleanup_establishes_buffer_mapped[OF hwf_s1 assms(5)])
    show "m_caps s1 = m_caps s1" by simp
  next
    fix oid show "(m_objects s1 oid \<noteq> None) = (m_objects s oid \<noteq> None)" unfolding s1_def by simp
  next
    show "\<forall>oid obj obj'. m_objects s oid = Some obj \<and> m_objects s1 oid = Some obj' \<longrightarrow>
      o_kind obj' = o_kind obj \<and> o_server obj' = o_server obj \<and> o_mapped obj' \<subseteq> o_mapped obj"
      unfolding s1_def by auto
  next
    show "\<forall>oid obj obj' pd. m_objects s oid = Some obj \<and> m_objects s1 oid = Some obj' \<and>
      o_kind obj = Buffer \<and> pd \<in> o_mapped obj' \<and> pd \<noteq> monitor_pd \<and> o_server obj \<noteq> Some pd \<and>
      \<not> has_rw_cap s1 pd oid \<longrightarrow>
        (\<exists>v \<in> set victims. c_holder v = pd \<and> c_obj v = oid \<and> (Read \<in> c_rights v \<or> Write \<in> c_rights v))"
    proof (intro allI impI)
      fix oid obj obj' pd
      assume h: "m_objects s oid = Some obj \<and> m_objects s1 oid = Some obj' \<and>
        o_kind obj = Buffer \<and> pd \<in> o_mapped obj' \<and> pd \<noteq> monitor_pd \<and> o_server obj \<noteq> Some pd \<and>
        \<not> has_rw_cap s1 pd oid"
      from h have "pd \<in> o_mapped obj" unfolding s1_def by simp
      with assms(5) h obtain cid c where
        hc: "m_caps s cid = Some c" and hch: "c_holder c = pd" and
        hco: "c_obj c = oid" and hcr: "Read \<in> c_rights c \<or> Write \<in> c_rights c"
        unfolding inv_buffer_mapped_def by blast
      have "descends s cid root_id"
      proof (rule ccontr)
        assume "\<not> descends s cid root_id"
        with hc hcaps_s1 have "m_caps s1 cid = Some c" by simp
        then have "has_rw_cap s1 pd oid" using has_rw_cap_iff[OF hwf_s1] hch hco hcr by blast
        with h show False by simp
      qed
      moreover from wf_s hc have "c_id c = cid" unfolding wf_state_def by blast
      ultimately have "c \<in> set victims" using hv_mem hc by simp
      then show "\<exists>v \<in> set victims. c_holder v = pd \<and> c_obj v = oid \<and>
        (Read \<in> c_rights v \<or> Write \<in> c_rights v)"
        using hch hco hcr by blast
    qed
  qed
  have hv_ok: "\<forall>vid v. m_caps s vid = Some v \<and> descends s vid root_id \<longrightarrow>
    victim_cleanup_ok s v (c_rights v) s'"
  proof (intro allI impI)
    fix vid v assume "m_caps s vid = Some v \<and> descends s vid root_id"
    then have hv: "m_caps s vid = Some v" and hd: "descends s vid root_id" by blast
    from wf_s hv have hid: "c_id v = vid" unfolding wf_state_def by blast
    then have hmem: "v \<in> set victims" using hv hd hv_mem by simp
    show "victim_cleanup_ok s v (c_rights v) s'"
      by (rule fold_cleanup_establishes_all_victims_ok[OF hcaps_s'[symmetric] hnext_s'[symmetric] s'_def])
         (simp_all add: s1_def hmem)
  qed
  have hroot_none: "m_caps s' root_id = None"
    using hcaps_s' hcaps_s1 assms(6) by (auto intro: descends_refl)
  have hrun: "\<forall>pn p. m_pds s' pn = Some p \<longrightarrow> p_running p"
    using hinvs_s' unfolding wf_state_def by simp
  show ?thesis
    using rev_eq hinvs_s' hmap_s' hpds_s' horig_s' hnext_s' hcaps_s' hcaps_s1
      hobj_none_s' hobj_clr_s' hroot_none hv_ok hrun
    by (auto intro: inv_taint_monotonic_of_eq_pds)
qed

lemma revoke_tree_properties:
  assumes "all_invariants s"
      and "m_caps s root_id = Some root_cap"
      and "c_holder root_cap \<noteq> monitor_pd"
  shows "all_invariants (revoke_tree root_id s) \<and>
         inv_taint_monotonic s (revoke_tree root_id s) \<and>
         (\<forall>vid. m_caps (revoke_tree root_id s) vid \<noteq> None \<longrightarrow> \<not> descends s vid root_id) \<and>
         m_caps (revoke_tree root_id s) root_id = None \<and>
         (\<forall>vid v. m_caps s vid = Some v \<and> descends s vid root_id \<longrightarrow>
           victim_cleanup_ok s v (c_rights v) (revoke_tree root_id s)) \<and>
         (\<forall>pn p. m_pds (revoke_tree root_id s) pn = Some p \<longrightarrow> p_running p)"
proof -
  from assms have core:
    "wf_state (revoke_tree root_id s) \<and> inv_cdt_revocable (revoke_tree root_id s) \<and>
     inv_badge_unique (revoke_tree root_id s) \<and> inv_rights_monotonic (revoke_tree root_id s) \<and>
     inv_buffer_mapped (revoke_tree root_id s) \<and> inv_taint_monotonic s (revoke_tree root_id s) \<and>
     (\<forall>vid. m_caps (revoke_tree root_id s) vid \<noteq> None \<longrightarrow> \<not> descends s vid root_id) \<and>
     m_caps (revoke_tree root_id s) root_id = None \<and>
     (\<forall>vid v. m_caps s vid = Some v \<and> descends s vid root_id \<longrightarrow>
       victim_cleanup_ok s v (c_rights v) (revoke_tree root_id s)) \<and>
     (\<forall>pn p. m_pds (revoke_tree root_id s) pn = Some p \<longrightarrow> p_running p) \<and>
     m_next_id (revoke_tree root_id s) = m_next_id s \<and>
     m_pds (revoke_tree root_id s) = m_pds s \<and>
     m_originals (revoke_tree root_id s) = m_originals s \<and>
     (\<forall>cid c. m_caps (revoke_tree root_id s) cid = Some c \<longleftrightarrow>
       m_caps s cid = Some c \<and> \<not> descends s cid root_id) \<and>
     (\<forall>oid. m_objects (revoke_tree root_id s) oid = None \<longleftrightarrow> m_objects s oid = None) \<and>
     (\<forall>oid o0 o1. m_objects s oid = Some o0 \<and> m_objects (revoke_tree root_id s) oid = Some o1 \<longrightarrow>
       o_clearance o1 = o_clearance o0)"
    unfolding all_invariants_def by (intro revoke_tree_core) auto
  have hflow: "inv_flow_admissible (revoke_tree root_id s)"
  proof (unfold inv_flow_admissible_def, intro allI impI)
    fix cid c obj pd
    assume h: "m_caps (revoke_tree root_id s) cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
      m_objects (revoke_tree root_id s) (c_obj c) = Some obj \<and>
      m_pds (revoke_tree root_id s) (c_holder c) = Some pd \<and>
      (Write \<in> c_rights c \<or> Call \<in> c_rights c)"
    have hcs: "m_caps s cid = Some c" and hps: "m_pds s (c_holder c) = Some pd"
      using core h by simp_all
    have "m_objects s (c_obj c) \<noteq> None" using core h by auto
    then obtain os where hos: "m_objects s (c_obj c) = Some os" by auto
    have hclr: "o_clearance obj = o_clearance os" using core hos h by blast
    from assms(1) hcs h hos hps show "admits obj (p_taint pd)"
      unfolding all_invariants_def inv_flow_admissible_def admits_def using hclr by simp
  qed
  show ?thesis using core hflow unfolding all_invariants_def by blast
qed

lemma fold_taint_cut_ok:
  assumes "wf_state s"
      and "inv_cdt_revocable s"
      and "inv_badge_unique s"
      and "inv_rights_monotonic s"
      and "inv_buffer_mapped s"
      and "pd \<noteq> monitor_pd"
      and "m_pds s pd = Some p"
      and "p_taint p = new_taint"
      and "\<forall>cid c obj p0.
             m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and> c_holder c \<noteq> pd \<and>
             m_objects s (c_obj c) = Some obj \<and> m_pds s (c_holder c) = Some p0 \<and>
             (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<longrightarrow> admits obj (p_taint p0)"
      and "\<forall>cid c obj.
             m_caps s cid = Some c \<and> c_holder c = pd \<and>
             m_objects s (c_obj c) = Some obj \<and>
             (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and> \<not> admits obj new_taint \<longrightarrow>
               cid \<in> set cids"
  shows "all_invariants (fold (taint_cut_one pd new_taint) cids s) \<and>
         m_pds (fold (taint_cut_one pd new_taint) cids s) = m_pds s \<and>
         m_next_id (fold (taint_cut_one pd new_taint) cids s) = m_next_id s"
  using assms
proof (induct cids arbitrary: s)
  case Nil
  have hflow: "inv_flow_admissible s"
  proof (unfold inv_flow_admissible_def, intro allI impI)
    fix cid c obj p0
    assume h: "m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
      m_objects s (c_obj c) = Some obj \<and> m_pds s (c_holder c) = Some p0 \<and>
      (Write \<in> c_rights c \<or> Call \<in> c_rights c)"
    show "admits obj (p_taint p0)"
    proof (cases "c_holder c = pd")
      case False
      with Nil(9) h show ?thesis by blast
    next
      case True
      with Nil(7,8) h have "p_taint p0 = new_taint" by simp
      with Nil(10) h True show ?thesis by auto
    qed
  qed
  show ?case using Nil(1-5) hflow unfolding all_invariants_def by blast
next
  case (Cons cid cids)
  let ?s1 = "taint_cut_one pd new_taint cid s"
  show ?case
  proof (cases "m_caps s cid")
    case None
    have eq: "?s1 = s" using None unfolding taint_cut_one_def by simp
    have hrem: "\<forall>cid0 c obj. m_caps s cid0 = Some c \<and> c_holder c = pd \<and>
      m_objects s (c_obj c) = Some obj \<and> (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and>
      \<not> admits obj new_taint \<longrightarrow> cid0 \<in> set cids"
      using Cons.prems(10) None by auto
    from Cons.hyps[OF Cons.prems(1-9) hrem] eq show ?thesis by simp
  next
    case (Some c)
    show ?thesis
    proof (cases "c_holder c = pd \<and> (Write \<in> c_rights c \<or> Call \<in> c_rights c)")
      case False
      have eq: "?s1 = s" using Some False unfolding taint_cut_one_def by simp
      have hrem: "\<forall>cid0 c0 obj. m_caps s cid0 = Some c0 \<and> c_holder c0 = pd \<and>
        m_objects s (c_obj c0) = Some obj \<and> (Write \<in> c_rights c0 \<or> Call \<in> c_rights c0) \<and>
        \<not> admits obj new_taint \<longrightarrow> cid0 \<in> set cids"
        using Cons.prems(10) Some False by auto
      from Cons.hyps[OF Cons.prems(1-9) hrem] eq show ?thesis by simp
    next
      case True
      from Cons.prems(1) Some have "m_objects s (c_obj c) \<noteq> None" unfolding wf_state_def by blast
      then obtain obj where hobj: "m_objects s (c_obj c) = Some obj" by auto
      show ?thesis
      proof (cases "admits obj new_taint")
        case True
        have eq: "?s1 = s"
          using Some `c_holder c = pd \<and> _` hobj True unfolding taint_cut_one_def by simp
        have hrem: "\<forall>cid0 c0 obj0. m_caps s cid0 = Some c0 \<and> c_holder c0 = pd \<and>
          m_objects s (c_obj c0) = Some obj0 \<and> (Write \<in> c_rights c0 \<or> Call \<in> c_rights c0) \<and>
          \<not> admits obj0 new_taint \<longrightarrow> cid0 \<in> set cids"
          using Cons.prems(10) Some hobj True by auto
        from Cons.hyps[OF Cons.prems(1-9) hrem] eq show ?thesis by simp
      next
        case False
        have rev_eq: "?s1 = revoke_tree cid s"
          using Some True hobj False unfolding taint_cut_one_def by simp
        have hc_nonmon: "c_holder c \<noteq> monitor_pd"
          using True Cons.prems(6) by simp
        have core:
          "wf_state ?s1 \<and> inv_cdt_revocable ?s1 \<and> inv_badge_unique ?s1 \<and>
           inv_rights_monotonic ?s1 \<and> inv_buffer_mapped ?s1 \<and>
           m_pds ?s1 = m_pds s \<and> m_next_id ?s1 = m_next_id s \<and>
           (\<forall>k x. m_caps ?s1 k = Some x \<longleftrightarrow> m_caps s k = Some x \<and> \<not> descends s k cid) \<and>
           (\<forall>oid. m_objects ?s1 oid = None \<longleftrightarrow> m_objects s oid = None) \<and>
           (\<forall>oid o0 o1. m_objects s oid = Some o0 \<and> m_objects ?s1 oid = Some o1 \<longrightarrow>
             o_clearance o1 = o_clearance o0)"
          using revoke_tree_core[OF Cons.prems(1-5) Some hc_nonmon] rev_eq by blast
        have hpd_s1: "m_pds ?s1 pd = Some p" using core Cons.prems(7) by simp
        have hother_s1: "\<forall>cid0 c0 obj0 p0.
          m_caps ?s1 cid0 = Some c0 \<and> c_holder c0 \<noteq> monitor_pd \<and> c_holder c0 \<noteq> pd \<and>
          m_objects ?s1 (c_obj c0) = Some obj0 \<and> m_pds ?s1 (c_holder c0) = Some p0 \<and>
          (Write \<in> c_rights c0 \<or> Call \<in> c_rights c0) \<longrightarrow> admits obj0 (p_taint p0)"
        proof (intro allI impI)
          fix cid0 c0 obj0 p0
          assume h: "m_caps ?s1 cid0 = Some c0 \<and> c_holder c0 \<noteq> monitor_pd \<and> c_holder c0 \<noteq> pd \<and>
            m_objects ?s1 (c_obj c0) = Some obj0 \<and> m_pds ?s1 (c_holder c0) = Some p0 \<and>
            (Write \<in> c_rights c0 \<or> Call \<in> c_rights c0)"
          have hcs: "m_caps s cid0 = Some c0" and hps: "m_pds s (c_holder c0) = Some p0"
            using h core by simp_all
          have "m_objects s (c_obj c0) \<noteq> None" using h core by auto
          then obtain os where hos: "m_objects s (c_obj c0) = Some os" by auto
          have hclr: "o_clearance obj0 = o_clearance os" using core hos h by blast
          from Cons.prems(9) hcs h hos hps show "admits obj0 (p_taint p0)"
            unfolding admits_def using hclr by simp
        qed
        have hrem_s1: "\<forall>cid0 c0 obj0.
          m_caps ?s1 cid0 = Some c0 \<and> c_holder c0 = pd \<and>
          m_objects ?s1 (c_obj c0) = Some obj0 \<and>
          (Write \<in> c_rights c0 \<or> Call \<in> c_rights c0) \<and> \<not> admits obj0 new_taint \<longrightarrow>
            cid0 \<in> set cids"
        proof (intro allI impI)
          fix cid0 c0 obj0
          assume h: "m_caps ?s1 cid0 = Some c0 \<and> c_holder c0 = pd \<and>
            m_objects ?s1 (c_obj c0) = Some obj0 \<and>
            (Write \<in> c_rights c0 \<or> Call \<in> c_rights c0) \<and> \<not> admits obj0 new_taint"
          have hcs: "m_caps s cid0 = Some c0" and hnd: "\<not> descends s cid0 cid"
            using h core by simp_all
          have hne: "cid0 \<noteq> cid" using hnd Some by (auto intro: descends_refl)
          have "m_objects s (c_obj c0) \<noteq> None" using h core by auto
          then obtain os where hos: "m_objects s (c_obj c0) = Some os" by auto
          have hclr: "o_clearance obj0 = o_clearance os" using core hos h by blast
          have "\<not> admits os new_taint" using h hclr unfolding admits_def by simp
          with Cons.prems(10) hcs h hos hne show "cid0 \<in> set cids" by auto
        qed
        from Cons.hyps[OF _ _ _ _ _ Cons.prems(6) hpd_s1 Cons.prems(8) hother_s1 hrem_s1]
          core
        show ?thesis by simp
      qed
    qed
  qed
qed

lemma do_taint_properties:
  assumes "all_invariants s"
  shows "all_invariants (do_taint pd lbls s) \<and> inv_taint_monotonic s (do_taint pd lbls s)"
proof (cases "pd = monitor_pd")
  case True
  then show ?thesis using assms unfolding do_taint_def by simp
next
  case False
  let ?s1 = "ensure_pd pd s"
  have hs1: "all_invariants ?s1" by (rule ensure_pd_all_invariants[OF assms])
  have hm1: "inv_taint_monotonic s ?s1" by (rule ensure_pd_taint_mono)
  have "m_pds ?s1 pd \<noteq> None" unfolding ensure_pd_def by (cases "m_pds s pd") auto
  then obtain p where hp: "m_pds ?s1 pd = Some p" by auto
  show ?thesis
  proof (cases "lbls \<subseteq> p_taint p")
    case True
    with False hp hs1 hm1 show ?thesis unfolding do_taint_def Let_def by simp
  next
    case False
    let ?nt = "p_taint p \<union> lbls"
    let ?s2 = "?s1\<lparr> m_pds := (m_pds ?s1)(pd \<mapsto> p\<lparr> p_taint := ?nt \<rparr>) \<rparr>"
    have desc_eq: "\<And>a b. descends ?s2 a b = descends ?s1 a b"
      by (rule descends_cong_caps) simp
    have hwf2: "wf_state ?s2"
      using hs1 hp unfolding all_invariants_def wf_state_def by (auto split: if_splits)
    have hcdt2: "inv_cdt_revocable ?s2"
      using hs1 desc_eq unfolding all_invariants_def inv_cdt_revocable_def by auto
    have hbadge2: "inv_badge_unique ?s2"
      using hs1 desc_eq unfolding all_invariants_def inv_badge_unique_def same_subtree_def by auto
    have hrights2: "inv_rights_monotonic ?s2"
      using hs1 unfolding all_invariants_def inv_rights_monotonic_def by simp
    have hmap2: "inv_buffer_mapped ?s2"
      using hs1 unfolding all_invariants_def inv_buffer_mapped_def by simp
    have hother2: "\<forall>cid c obj p0.
      m_caps ?s2 cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and> c_holder c \<noteq> pd \<and>
      m_objects ?s2 (c_obj c) = Some obj \<and> m_pds ?s2 (c_holder c) = Some p0 \<and>
      (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<longrightarrow> admits obj (p_taint p0)"
      using hs1 unfolding all_invariants_def inv_flow_admissible_def by simp
    have hrem2: "\<forall>cid c obj.
      m_caps ?s2 cid = Some c \<and> c_holder c = pd \<and>
      m_objects ?s2 (c_obj c) = Some obj \<and>
      (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and> \<not> admits obj ?nt \<longrightarrow>
        cid \<in> set [0..<m_next_id ?s2]"
      using hwf2 unfolding wf_state_def by auto
    have hcut: "all_invariants (fold (taint_cut_one pd ?nt) [0..<m_next_id ?s2] ?s2) \<and>
      m_pds (fold (taint_cut_one pd ?nt) [0..<m_next_id ?s2] ?s2) = m_pds ?s2"
      using fold_taint_cut_ok[OF hwf2 hcdt2 hbadge2 hrights2 hmap2 `pd \<noteq> monitor_pd` _ _ hother2 hrem2]
      by simp
    have hm12: "inv_taint_monotonic ?s1 ?s2"
      using hp unfolding inv_taint_monotonic_def by auto
    have hm23: "inv_taint_monotonic ?s2 (fold (taint_cut_one pd ?nt) [0..<m_next_id ?s2] ?s2)"
      using hcut by (auto intro: inv_taint_monotonic_of_eq_pds)
    have "inv_taint_monotonic s (fold (taint_cut_one pd ?nt) [0..<m_next_id ?s2] ?s2)"
      using hm1 hm12 hm23 by (blast intro: inv_taint_monotonic_trans)
    with `pd \<noteq> monitor_pd` hp False hcut show ?thesis unfolding do_taint_def Let_def by simp
  qed
qed

section \<open>Helper preservation lemmas for capability creation and mapping\<close>

lemma map_buffer_if_rw_properties:
  assumes "all_invariants s"
      and "Read \<in> rs \<or> Write \<in> rs \<Longrightarrow> m_objects s oid \<noteq> None \<and>
           (\<forall>obj. m_objects s oid = Some obj \<and> o_kind obj = Buffer \<longrightarrow>
             (\<exists>cid c. m_caps s cid = Some c \<and> c_holder c = holder \<and> c_obj c = oid \<and>
                      (Read \<in> c_rights c \<or> Write \<in> c_rights c)))"
  shows "all_invariants (map_buffer_if_rw holder oid rs s) \<and>
         inv_taint_monotonic s (map_buffer_if_rw holder oid rs s)"
proof (cases "Read \<in> rs \<or> Write \<in> rs")
  case False
  then show ?thesis using assms(1) unfolding map_buffer_if_rw_def by simp
next
  case True
  from assms(2)[OF True] obtain obj where hobj: "m_objects s oid = Some obj" by auto
  show ?thesis
  proof (cases "o_kind obj = Buffer")
    case False
    with True hobj assms(1) show ?thesis unfolding map_buffer_if_rw_def by simp
  next
    case True
    let ?obj' = "obj\<lparr> o_mapped := insert holder (o_mapped obj) \<rparr>"
    let ?s' = "s\<lparr> m_objects := (m_objects s)(oid \<mapsto> ?obj') \<rparr>"
    have desc_eq: "\<And>a b. descends ?s' a b = descends s a b"
      by (rule descends_cong_caps) simp
    have hcap: "\<exists>cid c. m_caps s cid = Some c \<and> c_holder c = holder \<and> c_obj c = oid \<and>
      (Read \<in> c_rights c \<or> Write \<in> c_rights c)"
      using assms(2)[OF `Read \<in> rs \<or> Write \<in> rs`] hobj True by blast
    have "all_invariants ?s'"
      using assms(1) hobj True desc_eq hcap
      unfolding all_invariants_def wf_state_def inv_cdt_revocable_def inv_badge_unique_def
        same_subtree_def inv_rights_monotonic_def inv_flow_admissible_def inv_buffer_mapped_def
      by (auto split: if_splits)
    moreover have "inv_taint_monotonic s ?s'" by (simp add: inv_taint_monotonic_of_eq_pds)
    ultimately show ?thesis
      using `Read \<in> rs \<or> Write \<in> rs` hobj True unfolding map_buffer_if_rw_def by simp
  qed
qed

lemma new_cap_from_orig_properties:
  assumes "all_invariants s"
      and "holder \<noteq> monitor_pd"
      and "m_pds s holder = Some pd"
      and "m_objects s oid = Some obj"
      and "m_originals s oid = Some orig"
      and "Write \<in> rs \<or> Call \<in> rs \<Longrightarrow> admits obj (p_taint pd)"
      and "b = None \<or> (\<exists>bv. b = Some bv \<and> badge_free s oid bv)"
  shows "all_invariants (snd (new_cap holder oid rs b orig s)) \<and>
         inv_taint_monotonic s (snd (new_cap holder oid rs b orig s)) \<and>
         m_caps (snd (new_cap holder oid rs b orig s)) (fst (new_cap holder oid rs b orig s)) =
           Some \<lparr> c_id = fst (new_cap holder oid rs b orig s), c_holder = holder,
                  c_obj = oid, c_rights = rs, c_badge = b, c_parent = Some orig \<rparr>"
proof -
  have wf_s: "wf_state s" using assms(1) unfolding all_invariants_def by blast
  from wf_s assms(4,5) obtain oc where
    hoc: "m_caps s orig = Some oc" and hoh: "c_holder oc = monitor_pd" and
    hoo: "c_obj oc = oid" and hop: "c_parent oc = None" and hor: "c_rights oc = all_rights"
    unfolding wf_state_def by auto
  let ?cid = "m_next_id s"
  let ?cap = "\<lparr> c_id = ?cid, c_holder = holder, c_obj = oid, c_rights = rs, c_badge = b, c_parent = Some orig \<rparr>"
  let ?s' = "s\<lparr> m_caps := (m_caps s)(?cid \<mapsto> ?cap), m_next_id := Suc ?cid \<rparr>"
  have hfst: "fst (new_cap holder oid rs b orig s) = ?cid"
    and hsnd: "snd (new_cap holder oid rs b orig s) = ?s'"
    unfolding new_cap_def Let_def by simp_all
  have hfresh: "m_caps s ?cid = None"
    using wf_s unfolding wf_state_def by (metis less_irrefl option.exhaust)
  have horig_lt: "orig < ?cid"
    using wf_s hoc unfolding wf_state_def by blast
  have hmono: "\<forall>k c. m_caps s k = Some c \<longrightarrow> m_caps ?s' k = Some c"
    using hfresh by auto
  have hwf: "wf_state ?s'"
    using wf_s assms(2-4) hoc hoh hoo horig_lt hmono
    unfolding wf_state_def by (auto split: if_splits)
  have hdesc_new: "descends ?s' ?cid orig"
    by (rule descends_step[where c = ?cap and pid = orig])
       (auto intro: descends_refl[of ?s' orig oc] simp: hoc hmono[rule_format])
  have hcdt: "inv_cdt_revocable ?s'"
  proof (unfold inv_cdt_revocable_def, intro allI impI)
    fix k c assume h: "m_caps ?s' k = Some c \<and> c_holder c \<noteq> monitor_pd"
    show "\<exists>orig0. m_originals ?s' (c_obj c) = Some orig0 \<and> descends ?s' k orig0"
    proof (cases "k = ?cid")
      case True
      with h assms(5) hdesc_new show ?thesis by auto
    next
      case False
      with h assms(1) hmono show ?thesis
        unfolding all_invariants_def inv_cdt_revocable_def
        by (auto intro: descends_mono_caps)
    qed
  qed
  have hbadge: "inv_badge_unique ?s'"
  proof (unfold inv_badge_unique_def, intro allI impI)
    fix id1 c1 id2 c2 bv
    assume h: "m_caps ?s' id1 = Some c1 \<and> m_caps ?s' id2 = Some c2 \<and>
      c_obj c1 = c_obj c2 \<and> c_badge c1 = Some bv \<and> c_badge c2 = Some bv"
    show "id1 = id2 \<or> same_subtree ?s' (c_obj c1) id1 id2"
    proof (cases "id1 = ?cid")
      case True
      have hb_free: "badge_free s oid bv"
        using True h assms(7) by auto
      show ?thesis
      proof (cases "id2 = ?cid")
        case True with `id1 = ?cid` show ?thesis by simp
      next
        case False
        with h True have "m_caps s id2 = Some c2" "c_obj c2 = oid" "c_badge c2 = Some bv" by auto
        with hb_free badge_free_iff[OF wf_s] have False by blast
        then show ?thesis ..
      qed
    next
      case False
      show ?thesis
      proof (cases "id2 = ?cid")
        case True
        have hb_free: "badge_free s oid bv"
          using True h assms(7) by auto
        from h False True have "m_caps s id1 = Some c1" "c_obj c1 = oid" "c_badge c1 = Some bv" by auto
        with hb_free badge_free_iff[OF wf_s] have False by blast
        then show ?thesis ..
      next
        case False
        with `id1 \<noteq> ?cid` h have hc1: "m_caps s id1 = Some c1" and hc2: "m_caps s id2 = Some c2" by auto
        from assms(1) hc1 hc2 h have "id1 = id2 \<or> same_subtree s (c_obj c1) id1 id2"
          unfolding all_invariants_def inv_badge_unique_def by blast
        moreover {
          assume "same_subtree s (c_obj c1) id1 id2"
          then have "same_subtree ?s' (c_obj c1) id1 id2"
            using hmono unfolding same_subtree_def by (auto intro: descends_mono_caps)
        }
        ultimately show ?thesis by blast
      qed
    qed
  qed
  have hrights: "inv_rights_monotonic ?s'"
    using assms(1) hoc hor unfolding all_invariants_def inv_rights_monotonic_def
    by (auto split: if_splits)
  have hflow: "inv_flow_admissible ?s'"
    using assms(1,3,4,6) unfolding all_invariants_def inv_flow_admissible_def
    by (auto split: if_splits)
  have hmap: "inv_buffer_mapped ?s'"
    using assms(1) hmono unfolding all_invariants_def inv_buffer_mapped_def
    by blast
  show ?thesis
    using hfst hsnd hwf hcdt hbadge hrights hflow hmap
    unfolding all_invariants_def
    by (auto intro: inv_taint_monotonic_of_eq_pds)
qed

lemma new_cap_derived_properties:
  assumes "all_invariants s"
      and "holder \<noteq> monitor_pd"
      and "m_pds s holder = Some pd"
      and "m_caps s pid = Some p"
      and "c_holder p \<noteq> monitor_pd"
      and "m_objects s (c_obj p) = Some obj"
      and "rs \<subseteq> c_rights p"
      and "Write \<in> rs \<or> Call \<in> rs \<Longrightarrow> admits obj (p_taint pd)"
  shows "all_invariants (snd (new_cap holder (c_obj p) rs (c_badge p) pid s)) \<and>
         inv_taint_monotonic s (snd (new_cap holder (c_obj p) rs (c_badge p) pid s)) \<and>
         m_caps (snd (new_cap holder (c_obj p) rs (c_badge p) pid s))
                (fst (new_cap holder (c_obj p) rs (c_badge p) pid s)) =
           Some \<lparr> c_id = fst (new_cap holder (c_obj p) rs (c_badge p) pid s),
                  c_holder = holder, c_obj = c_obj p, c_rights = rs,
                  c_badge = c_badge p, c_parent = Some pid \<rparr>"
proof -
  have wf_s: "wf_state s" using assms(1) unfolding all_invariants_def by blast
  let ?cid = "m_next_id s"
  let ?cap = "\<lparr> c_id = ?cid, c_holder = holder, c_obj = c_obj p, c_rights = rs,
                c_badge = c_badge p, c_parent = Some pid \<rparr>"
  let ?s' = "s\<lparr> m_caps := (m_caps s)(?cid \<mapsto> ?cap), m_next_id := Suc ?cid \<rparr>"
  have hfst: "fst (new_cap holder (c_obj p) rs (c_badge p) pid s) = ?cid"
    and hsnd: "snd (new_cap holder (c_obj p) rs (c_badge p) pid s) = ?s'"
    unfolding new_cap_def Let_def by simp_all
  have hfresh: "m_caps s ?cid = None"
    using wf_s unfolding wf_state_def by (metis less_irrefl option.exhaust)
  have hpid_lt: "pid < ?cid"
    using wf_s assms(4) unfolding wf_state_def by blast
  have hmono: "\<forall>k c. m_caps s k = Some c \<longrightarrow> m_caps ?s' k = Some c"
    using hfresh by auto
  have hwf: "wf_state ?s'"
    using wf_s assms(2-6) hpid_lt hmono
    unfolding wf_state_def by (auto split: if_splits)
  from assms(1,4,5) obtain orig where
    horig: "m_originals s (c_obj p) = Some orig" and hdp: "descends s pid orig"
    unfolding all_invariants_def inv_cdt_revocable_def by blast
  from wf_s assms(6) horig obtain oc where
    hoc: "m_caps s orig = Some oc" and hcp_oc: "c_parent oc = None"
    unfolding wf_state_def by auto
  from descends_direct_child_exists[OF wf_s assms(4,5) hoc hcp_oc hdp]
  obtain root r where
    hr: "m_caps s root = Some r" and hrp: "c_parent r = Some orig" and hdr: "descends s pid root"
    by blast
  have hdr_new: "descends ?s' ?cid root"
    by (rule descends_step[where c = ?cap and pid = pid])
       (auto intro: descends_mono_caps[OF hmono hdr])
  have hcdt: "inv_cdt_revocable ?s'"
  proof (unfold inv_cdt_revocable_def, intro allI impI)
    fix k c assume h: "m_caps ?s' k = Some c \<and> c_holder c \<noteq> monitor_pd"
    show "\<exists>orig0. m_originals ?s' (c_obj c) = Some orig0 \<and> descends ?s' k orig0"
    proof (cases "k = ?cid")
      case True
      have "descends ?s' ?cid orig"
        by (rule descends_step[where c = ?cap and pid = pid])
           (auto intro: descends_mono_caps[OF hmono hdp])
      with True h horig show ?thesis by auto
    next
      case False
      with h assms(1) hmono show ?thesis
        unfolding all_invariants_def inv_cdt_revocable_def
        by (auto intro: descends_mono_caps)
    qed
  qed
  have hbadge: "inv_badge_unique ?s'"
  proof (unfold inv_badge_unique_def, intro allI impI)
    fix id1 c1 id2 c2 bv
    assume h: "m_caps ?s' id1 = Some c1 \<and> m_caps ?s' id2 = Some c2 \<and>
      c_obj c1 = c_obj c2 \<and> c_badge c1 = Some bv \<and> c_badge c2 = Some bv"
    have hsame_new: "\<And>id0 c0. m_caps s id0 = Some c0 \<Longrightarrow> c_obj c0 = c_obj p \<Longrightarrow>
      c_badge c0 = Some bv \<Longrightarrow> c_badge p = Some bv \<Longrightarrow>
      same_subtree ?s' (c_obj p) ?cid id0"
    proof -
      fix id0 c0
      assume hc0: "m_caps s id0 = Some c0" and ho0: "c_obj c0 = c_obj p"
         and hb0: "c_badge c0 = Some bv" and hbp: "c_badge p = Some bv"
      show "same_subtree ?s' (c_obj p) ?cid id0"
      proof (cases "id0 = pid")
        case True
        with horig hr hrp hmono hdr hdr_new show ?thesis
          unfolding same_subtree_def by (auto intro: descends_mono_caps)
      next
        case False
        from assms(1) assms(4) hc0 ho0 hb0 hbp False
        have "same_subtree s (c_obj p) pid id0"
          unfolding all_invariants_def inv_badge_unique_def by blast
        then obtain root2 r2 orig2 where
          ho2: "m_originals s (c_obj p) = Some orig2" and hr2: "m_caps s root2 = Some r2" and
          hrp2: "c_parent r2 = Some orig2" and d1: "descends s pid root2" and d2: "descends s id0 root2"
          unfolding same_subtree_def by blast
        from ho2 horig have [simp]: "orig2 = orig" by simp
        have "root = root2"
          using descends_direct_child_unique[OF wf_s hr hrp hr2 _ hoc hcp_oc hdr d1] hrp2 by simp
        with horig hr hrp hmono hdr_new d2 show ?thesis
          unfolding same_subtree_def by (auto intro: descends_mono_caps)
      qed
    qed
    show "id1 = id2 \<or> same_subtree ?s' (c_obj c1) id1 id2"
    proof (cases "id1 = ?cid")
      case True
      show ?thesis
      proof (cases "id2 = ?cid")
        case True with `id1 = ?cid` show ?thesis by simp
      next
        case False
        with h True have "m_caps s id2 = Some c2" "c_obj c2 = c_obj p"
          "c_badge c2 = Some bv" "c_badge p = Some bv" "c_obj c1 = c_obj p" by auto
        with hsame_new show ?thesis by simp
      qed
    next
      case False
      show ?thesis
      proof (cases "id2 = ?cid")
        case True
        with h False have "m_caps s id1 = Some c1" "c_obj c1 = c_obj p"
          "c_badge c1 = Some bv" "c_badge p = Some bv" by auto
        from hsame_new[OF this] show ?thesis
          unfolding same_subtree_def by blast
      next
        case False
        with `id1 \<noteq> ?cid` h have hc1: "m_caps s id1 = Some c1" and hc2: "m_caps s id2 = Some c2" by auto
        from assms(1) hc1 hc2 h have "id1 = id2 \<or> same_subtree s (c_obj c1) id1 id2"
          unfolding all_invariants_def inv_badge_unique_def by blast
        moreover {
          assume "same_subtree s (c_obj c1) id1 id2"
          then have "same_subtree ?s' (c_obj c1) id1 id2"
            using hmono unfolding same_subtree_def by (auto intro: descends_mono_caps)
        }
        ultimately show ?thesis by blast
      qed
    qed
  qed
  have hrights: "inv_rights_monotonic ?s'"
    using assms(1,4,7) unfolding all_invariants_def inv_rights_monotonic_def
    by (auto split: if_splits)
  have hflow: "inv_flow_admissible ?s'"
    using assms(1,3,6,8) unfolding all_invariants_def inv_flow_admissible_def
    by (auto split: if_splits)
  have hmap: "inv_buffer_mapped ?s'"
    using assms(1) hmono unfolding all_invariants_def inv_buffer_mapped_def
    by blast
  show ?thesis
    using hfst hsnd hwf hcdt hbadge hrights hflow hmap
    unfolding all_invariants_def
    by (auto intro: inv_taint_monotonic_of_eq_pds)
qed

section \<open>Narrowing preservation\<close>

lemma narrow_properties:
  assumes "all_invariants s"
      and "m_caps s cid = Some cap"
      and "c_holder cap \<noteq> monitor_pd"
      and "rs \<subseteq> c_rights cap"
  shows "let removed = c_rights cap - rs;
             victims = filter (\<lambda>c. c_id c \<noteq> cid \<and> descends_b (m_caps s) (c_id c) cid) (live_caps s);
             caps1 = (delete_map_keys (map c_id victims) (m_caps s))(cid \<mapsto> cap\<lparr> c_rights := rs \<rparr>);
             s1 = s\<lparr> m_caps := caps1 \<rparr>;
             s2 = fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims s1;
             s3 = (if removed = {} then s2 else cleanup_one cap removed s2)
         in all_invariants s3 \<and> inv_taint_monotonic s s3 \<and>
            cleanup_holds_after s (OpNarrow monitor_pd cid rs) s3"
proof -
  have wf_s: "wf_state s" using assms(1) unfolding all_invariants_def by blast
  define removed where "removed = c_rights cap - rs"
  define victims where "victims = filter (\<lambda>c. c_id c \<noteq> cid \<and> descends_b (m_caps s) (c_id c) cid) (live_caps s)"
  define caps1 where "caps1 = (delete_map_keys (map c_id victims) (m_caps s))(cid \<mapsto> cap\<lparr> c_rights := rs \<rparr>)"
  define s1 where "s1 = s\<lparr> m_caps := caps1 \<rparr>"
  define s2 where "s2 = fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims s1"
  define s3 where "s3 = (if removed = {} then s2 else cleanup_one cap removed s2)"
  have hv_mem: "\<And>v. v \<in> set victims \<longleftrightarrow>
    m_caps s (c_id v) = Some v \<and> c_id v \<noteq> cid \<and> descends s (c_id v) cid"
    unfolding victims_def using set_live_caps_iff[OF wf_s] descends_b_iff[OF wf_s] by simp
  have hids_mem: "\<And>k. k \<in> set (map c_id victims) \<longleftrightarrow>
    (\<exists>v. m_caps s k = Some v \<and> k \<noteq> cid \<and> descends s k cid)"
  proof
    fix k assume "k \<in> set (map c_id victims)"
    then obtain v where "v \<in> set victims" and "c_id v = k" by auto
    with hv_mem show "\<exists>v. m_caps s k = Some v \<and> k \<noteq> cid \<and> descends s k cid" by auto
  next
    fix k assume "\<exists>v. m_caps s k = Some v \<and> k \<noteq> cid \<and> descends s k cid"
    then obtain v where hv: "m_caps s k = Some v" and hne: "k \<noteq> cid" and hd: "descends s k cid" by blast
    from wf_s hv have hid: "c_id v = k" unfolding wf_state_def by blast
    then have "v \<in> set victims" using hv hne hd hv_mem by simp
    with hid show "k \<in> set (map c_id victims)" by (auto simp: image_iff)
  qed
  have hcaps_s1: "\<And>k c. m_caps s1 k = Some c \<longleftrightarrow>
    (k = cid \<and> c = cap\<lparr> c_rights := rs \<rparr>) \<or>
    (k \<noteq> cid \<and> m_caps s k = Some c \<and> \<not> descends s k cid)"
  proof -
    fix k c
    show "m_caps s1 k = Some c \<longleftrightarrow>
      (k = cid \<and> c = cap\<lparr> c_rights := rs \<rparr>) \<or>
      (k \<noteq> cid \<and> m_caps s k = Some c \<and> \<not> descends s k cid)"
    proof (cases "k = cid")
      case True
      then show ?thesis unfolding s1_def caps1_def by auto
    next
      case False
      have "(k \<in> set (map c_id victims)) \<longleftrightarrow> (\<exists>v. m_caps s k = Some v \<and> descends s k cid)"
        using hids_mem False by simp
      then show ?thesis
        unfolding s1_def caps1_def using False
        by (auto simp: delete_map_keys_apply)
    qed
  qed
  have hdesc_s1: "\<And>a b. descends s1 a b \<longleftrightarrow>
    (descends s a b \<and> (a = cid \<or> \<not> descends s a cid))"
  proof
    fix a b assume "descends s1 a b"
    then show "descends s a b \<and> (a = cid \<or> \<not> descends s a cid)"
    proof (induct rule: descends.induct)
      case (descends_refl k c)
      with hcaps_s1 assms(2) show ?case by (auto intro: descends.descends_refl)
    next
      case (descends_step k c p root)
      show ?case
      proof (cases "k = cid")
        case True
        with descends_step.hyps(1) hcaps_s1 have "c = cap\<lparr> c_rights := rs \<rparr>" by simp
        with True descends_step.hyps(2) have hp: "c_parent cap = Some p" by simp
        from descends_step.hyps(4) have "descends s p root" by blast
        with True assms(2) hp show ?thesis by (auto intro: descends.descends_step)
      next
        case False
        with descends_step.hyps(1) hcaps_s1 have hc: "m_caps s k = Some c" and hnd: "\<not> descends s k cid" by auto
        from descends_step.hyps(4) have "descends s p root" by blast
        with hc descends_step.hyps(2) hnd show ?thesis by (auto intro: descends.descends_step)
      qed
    qed
  next
    fix a b assume "descends s a b \<and> (a = cid \<or> \<not> descends s a cid)"
    then have hd: "descends s a b" and hok: "a = cid \<or> \<not> descends s a cid" by simp_all
    show "descends s1 a b"
      using hd hok
    proof (induct rule: descends.induct)
      case (descends_refl k c)
      show ?case
      proof (cases "k = cid")
        case True
        with hcaps_s1 have "m_caps s1 k = Some (cap\<lparr> c_rights := rs \<rparr>)" by simp
        then show ?thesis by (rule descends.descends_refl)
      next
        case False
        with descends_refl hcaps_s1 have "m_caps s1 k = Some c" by auto
        then show ?thesis by (rule descends.descends_refl)
      qed
    next
      case (descends_step k c p root)
      have hnd_p: "\<not> descends s p cid"
      proof
        assume hdp: "descends s p cid"
        show False
        proof (cases "k = cid")
          case True
          from descends_le[OF wf_s hdp] True have "cid \<le> p" by simp
          moreover from wf_s descends_step.hyps(1,2) True have "p < cid" unfolding wf_state_def by blast
          ultimately show False by simp
        next
          case False
          from descends_step.hyps(1,2) hdp have "descends s k cid" by (rule descends.descends_step)
          with False descends_step.prems show False by simp
        qed
      qed
      have hp_ok: "p = cid \<or> \<not> descends s p cid" using hnd_p by simp
      have ih: "descends s1 p root" by (rule descends_step.hyps(4)[OF hp_ok])
      show ?case
      proof (cases "k = cid")
        case True
        with descends_step.hyps(1) assms(2) have [simp]: "c = cap" by simp
        have hcap_k: "m_caps s1 k = Some (cap\<lparr> c_rights := rs \<rparr>)" using True hcaps_s1 by simp
        have hp_cap: "c_parent (cap\<lparr> c_rights := rs \<rparr>) = Some p" using descends_step.hyps(2) by simp
        show ?thesis by (rule descends.descends_step[OF hcap_k hp_cap ih])
      next
        case False
        with descends_step.hyps(1) descends_step.prems hcaps_s1 have hcap_k: "m_caps s1 k = Some c" by auto
        show ?thesis by (rule descends.descends_step[OF hcap_k descends_step.hyps(2) ih])
      qed
    qed
  qed
  have hwf_s1: "wf_state s1"
  proof -
    have h1: "m_pds s1 monitor_pd \<noteq> None" using wf_s unfolding s1_def wf_state_def by simp
    have h2: "\<forall>pn p. m_pds s1 pn = Some p \<longrightarrow> p_name p = pn \<and> p_running p"
      using wf_s unfolding s1_def wf_state_def by simp
    have h3: "1 \<le> m_next_id s1" using wf_s unfolding s1_def wf_state_def by simp
    have h4: "\<forall>k c. m_caps s1 k = Some c \<longrightarrow>
      c_id c = k \<and> k < m_next_id s1 \<and> m_objects s1 (c_obj c) \<noteq> None \<and>
      m_pds s1 (c_holder c) \<noteq> None \<and> (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
      (\<forall>pid. c_parent c = Some pid \<longrightarrow>
        pid < k \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
                       (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))"
    proof (intro allI impI)
      fix k c assume hc1: "m_caps s1 k = Some c"
      have hsub: "(k = cid \<and> c = cap\<lparr> c_rights := rs \<rparr>) \<or> (k \<noteq> cid \<and> m_caps s k = Some c \<and> \<not> descends s k cid)"
        using hc1 hcaps_s1 by simp
      show "c_id c = k \<and> k < m_next_id s1 \<and> m_objects s1 (c_obj c) \<noteq> None \<and>
        m_pds s1 (c_holder c) \<noteq> None \<and> (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
        (\<forall>pid. c_parent c = Some pid \<longrightarrow>
          pid < k \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
                         (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))"
      proof (cases "k = cid")
        case True
        with hsub have [simp]: "c = cap\<lparr> c_rights := rs \<rparr>" by simp
        have hp_ex: "\<forall>pid. c_parent c = Some pid \<longrightarrow>
          pid < k \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
                         (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p))"
        proof (intro allI impI)
          fix pid assume hp: "c_parent c = Some pid"
          with True have hp_cap: "c_parent cap = Some pid" by simp
          from wf_s assms(2) hp_cap obtain p where
            hlt: "pid < cid" and hps: "m_caps s pid = Some p" and
            ho: "c_obj p = c_obj cap" and hb: "c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge cap = c_badge p"
            unfolding wf_state_def by blast
          have hnd: "\<not> descends s pid cid"
            using descends_le[OF wf_s, of pid cid] hlt by auto
          have "m_caps s1 pid = Some p" using hps hnd hlt hcaps_s1 by auto
          with hlt True ho hb show "pid < k \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
            (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p))" by auto
        qed
        show ?thesis using wf_s assms(2) True hp_ex unfolding s1_def wf_state_def by auto
      next
        case False
        with hsub have hc: "m_caps s k = Some c" and hnd: "\<not> descends s k cid" by auto
        have hp_ex: "\<forall>pid. c_parent c = Some pid \<longrightarrow>
          pid < k \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
                         (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p))"
        proof (intro allI impI)
          fix pid assume hp: "c_parent c = Some pid"
          from wf_s hc hp obtain p where
            hlt: "pid < k" and hps: "m_caps s pid = Some p" and
            ho: "c_obj p = c_obj c" and hb: "c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p"
            unfolding wf_state_def by blast
          have hnd_p: "\<not> descends s pid cid" using hc hp hnd by (blast intro: descends.descends_step)
          show "pid < k \<and> (\<exists>p. m_caps s1 pid = Some p \<and> c_obj p = c_obj c \<and>
            (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p))"
          proof (cases "pid = cid")
            case True
            with hps assms(2) have "m_caps s1 pid = Some (cap\<lparr> c_rights := rs \<rparr>)" and "p = cap"
              using hcaps_s1 by auto
            with hlt ho hb show ?thesis by (intro conjI exI[of _ "cap\<lparr> c_rights := rs \<rparr>"]) auto
          next
            case False
            with hps hnd_p hcaps_s1 have "m_caps s1 pid = Some p" by simp
            with hlt ho hb show ?thesis by blast
          qed
        qed
        show ?thesis using wf_s hc hp_ex unfolding s1_def wf_state_def by auto
      qed
    qed
    have h5: "\<forall>oid obj. m_objects s1 oid = Some obj \<longrightarrow>
      o_name obj = oid \<and>
      (\<exists>orig oc. m_originals s1 oid = Some orig \<and> m_caps s1 orig = Some oc \<and>
        c_holder oc = monitor_pd \<and> c_obj oc = oid \<and> c_parent oc = None \<and>
        c_rights oc = all_rights \<and> c_badge oc = None) \<and>
      (o_kind obj = Sanitiser \<longrightarrow> o_clearance obj = None) \<and>
      (\<forall>srv. o_server obj = Some srv \<longrightarrow> m_pds s1 srv \<noteq> None)"
    proof (intro allI impI)
      fix oid obj assume ho: "m_objects s1 oid = Some obj"
      then have hos: "m_objects s oid = Some obj" unfolding s1_def by simp
      from wf_s hos obtain orig oc where
        hor: "m_originals s oid = Some orig" and hoc: "m_caps s orig = Some oc" and
        hch: "c_holder oc = monitor_pd" and hco: "c_obj oc = oid" and
        hcp: "c_parent oc = None" and hcr: "c_rights oc = all_rights" and hcb: "c_badge oc = None"
        unfolding wf_state_def by blast
      have hne: "orig \<noteq> cid" using hoc hch assms(2,3) by auto
      have hnd: "\<not> descends s orig cid"
      proof
        assume "descends s orig cid"
        then have "orig = cid" using hoc hcp by (cases rule: descends.cases) auto
        with hne show False by contradiction
      qed
      with hne hoc hcaps_s1 have "m_caps s1 orig = Some oc" by simp
      then show "o_name obj = oid \<and>
        (\<exists>orig oc. m_originals s1 oid = Some orig \<and> m_caps s1 orig = Some oc \<and>
          c_holder oc = monitor_pd \<and> c_obj oc = oid \<and> c_parent oc = None \<and>
          c_rights oc = all_rights \<and> c_badge oc = None) \<and>
        (o_kind obj = Sanitiser \<longrightarrow> o_clearance obj = None) \<and>
        (\<forall>srv. o_server obj = Some srv \<longrightarrow> m_pds s1 srv \<noteq> None)"
        using wf_s hos hor hch hco hcp hcr hcb unfolding s1_def wf_state_def by auto
    qed
    have h6: "\<forall>oid orig. m_originals s1 oid = Some orig \<longrightarrow> m_objects s1 oid \<noteq> None"
      using wf_s unfolding s1_def wf_state_def by simp
    show ?thesis using h1 h2 h3 h4 h5 h6 unfolding wf_state_def by blast
  qed
  have hcdt_s1: "inv_cdt_revocable s1"
  proof (unfold inv_cdt_revocable_def, intro allI impI)
    fix k c assume h: "m_caps s1 k = Some c \<and> c_holder c \<noteq> monitor_pd"
    show "\<exists>orig. m_originals s1 (c_obj c) = Some orig \<and> descends s1 k orig"
    proof (cases "k = cid")
      case True
      with h hcaps_s1 have [simp]: "c = cap\<lparr> c_rights := rs \<rparr>" by simp
      from assms(1-3) obtain orig where
        ho: "m_originals s (c_obj cap) = Some orig" and hd: "descends s cid orig"
        unfolding all_invariants_def inv_cdt_revocable_def by blast
      with True hdesc_s1 show ?thesis unfolding s1_def by auto
    next
      case False
      with h hcaps_s1 have hc: "m_caps s k = Some c" and hnd: "\<not> descends s k cid" by auto
      from assms(1) hc h obtain orig where
        ho: "m_originals s (c_obj c) = Some orig" and hd: "descends s k orig"
        unfolding all_invariants_def inv_cdt_revocable_def by blast
      with hnd hdesc_s1 show ?thesis unfolding s1_def by auto
    qed
  qed
  have hbadge_s1: "inv_badge_unique s1"
  proof (unfold inv_badge_unique_def, intro allI impI)
    fix id1 c1 id2 c2 b
    assume h: "m_caps s1 id1 = Some c1 \<and> m_caps s1 id2 = Some c2 \<and>
      c_obj c1 = c_obj c2 \<and> c_badge c1 = Some b \<and> c_badge c2 = Some b"
    have horig1: "\<exists>c1'. m_caps s id1 = Some c1' \<and> c_obj c1' = c_obj c1 \<and> c_badge c1' = c_badge c1 \<and>
      (id1 = cid \<or> \<not> descends s id1 cid)"
      using h hcaps_s1 assms(2) by (cases "id1 = cid") auto
    have horig2: "\<exists>c2'. m_caps s id2 = Some c2' \<and> c_obj c2' = c_obj c2 \<and> c_badge c2' = c_badge c2 \<and>
      (id2 = cid \<or> \<not> descends s id2 cid)"
      using h hcaps_s1 assms(2) by (cases "id2 = cid") auto
    from horig1 horig2 obtain c1' c2' where
      hc1: "m_caps s id1 = Some c1'" and ho1: "c_obj c1' = c_obj c1" and hb1: "c_badge c1' = c_badge c1"
      and hok1: "id1 = cid \<or> \<not> descends s id1 cid"
      and hc2: "m_caps s id2 = Some c2'" and ho2: "c_obj c2' = c_obj c2" and hb2: "c_badge c2' = c_badge c2"
      and hok2: "id2 = cid \<or> \<not> descends s id2 cid" by blast
    from assms(1) hc1 hc2 ho1 ho2 hb1 hb2 h
    have "id1 = id2 \<or> same_subtree s (c_obj c1) id1 id2"
      unfolding all_invariants_def inv_badge_unique_def by metis
    moreover {
      assume "same_subtree s (c_obj c1) id1 id2"
      then obtain root r orig where
        ho: "m_originals s (c_obj c1) = Some orig" and hr: "m_caps s root = Some r" and
        hp: "c_parent r = Some orig" and d1: "descends s id1 root" and d2: "descends s id2 root"
        unfolding same_subtree_def by blast
      have hr_ok: "root = cid \<or> \<not> descends s root cid"
        using hok1 d1 descends_le[OF wf_s, of cid root] descends_le[OF wf_s, of root cid]
        by (auto intro: descends_trans)
      have "\<exists>r'. m_caps s1 root = Some r' \<and> c_parent r' = Some orig"
      proof (cases "root = cid")
        case True
        with hr assms(2) hcaps_s1 hp show ?thesis
          by (intro exI[of _ "cap\<lparr> c_rights := rs \<rparr>"]) auto
      next
        case False
        with hr hr_ok hcaps_s1 hp show ?thesis by auto
      qed
      then obtain r' where hr1: "m_caps s1 root = Some r'" and hp1: "c_parent r' = Some orig" by blast
      have "same_subtree s1 (c_obj c1) id1 id2"
        using ho hr1 hp1 d1 d2 hok1 hok2 hdesc_s1 unfolding same_subtree_def s1_def by auto
    }
    ultimately show "id1 = id2 \<or> same_subtree s1 (c_obj c1) id1 id2" by blast
  qed
  have hrights_s1: "inv_rights_monotonic s1"
  proof (unfold inv_rights_monotonic_def, intro allI impI)
    fix k c pid p assume h: "m_caps s1 k = Some c \<and> c_parent c = Some pid \<and> m_caps s1 pid = Some p"
    have hpid_ne: "pid \<noteq> cid"
    proof
      assume "pid = cid"
      show False
      proof (cases "k = cid")
        case True
        with h hcaps_s1 `pid = cid` have hp_cap: "c_parent cap = Some cid" by auto
        from wf_s assms(2) hp_cap have "cid < cid" unfolding wf_state_def by blast
        then show False by simp
      next
        case False
        with h hcaps_s1 `pid = cid` assms(2) have "descends s k cid"
          by (auto intro: descends_step descends_refl)
        with False h hcaps_s1 show False by simp
      qed
    qed
    have hp_s: "m_caps s pid = Some p" using h hpid_ne hcaps_s1 by simp
    show "c_rights c \<subseteq> c_rights p"
    proof (cases "k = cid")
      case True
      with h hcaps_s1 have [simp]: "c = cap\<lparr> c_rights := rs \<rparr>" and hp_cap: "c_parent cap = Some pid" by auto
      from assms(1,2) hp_cap hp_s have "c_rights cap \<subseteq> c_rights p"
        unfolding all_invariants_def inv_rights_monotonic_def by blast
      with assms(4) show ?thesis by auto
    next
      case False
      with h hcaps_s1 hp_s assms(1) show ?thesis
        unfolding all_invariants_def inv_rights_monotonic_def by blast
    qed
  qed
  have hflow_s1: "inv_flow_admissible s1"
  proof (unfold inv_flow_admissible_def, intro allI impI)
    fix k c obj pd
    assume h: "m_caps s1 k = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
      m_objects s1 (c_obj c) = Some obj \<and> m_pds s1 (c_holder c) = Some pd \<and>
      (Write \<in> c_rights c \<or> Call \<in> c_rights c)"
    show "admits obj (p_taint pd)"
    proof (cases "k = cid")
      case True
      with h hcaps_s1 have hceq: "c = cap\<lparr> c_rights := rs \<rparr>" by auto
      with h have hrw: "Write \<in> rs \<or> Call \<in> rs" by simp
      from hrw assms(4) have hrw_cap: "Write \<in> c_rights cap \<or> Call \<in> c_rights cap" by blast
      from assms(1,2,3) h hceq hrw_cap show ?thesis
        unfolding all_invariants_def inv_flow_admissible_def s1_def by auto
    next
      case False
      with h hcaps_s1 have hcs: "m_caps s k = Some c" by simp
      from assms(1) h hcs show ?thesis
        unfolding all_invariants_def inv_flow_admissible_def s1_def by auto
    qed
  qed
  have hcaps_s2: "m_caps s2 = m_caps s1"
    and hpds_s2: "m_pds s2 = m_pds s"
    and hnext_s2: "m_next_id s2 = m_next_id s"
    unfolding s2_def s1_def by (simp_all add: fold_cleanup_preserves_meta)
  have hobj_none_s2: "\<And>oid. m_objects s2 oid = None \<longleftrightarrow> m_objects s oid = None"
    unfolding s2_def s1_def by (simp add: fold_cleanup_preserves_obj_meta(1))
  have hobj_meta_s2: "\<And>oid o0 o1. m_objects s oid = Some o0 \<Longrightarrow> m_objects s2 oid = Some o1 \<Longrightarrow>
    o_kind o1 = o_kind o0 \<and> o_server o1 = o_server o0 \<and> o_base_label o1 = o_base_label o0"
  proof -
    fix oid o0 o1
    assume ho0: "m_objects s oid = Some o0" and ho1: "m_objects s2 oid = Some o1"
    have hs1_o0: "m_objects s1 oid = Some o0" using ho0 unfolding s1_def by simp
    have hs2_o1: "m_objects (fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims s1) oid = Some o1"
      using ho1 unfolding s2_def by simp
    from fold_cleanup_preserves_obj_meta(2)[OF hs1_o0 hs2_o1]
    show "o_kind o1 = o_kind o0 \<and> o_server o1 = o_server o0 \<and> o_base_label o1 = o_base_label o0"
      by simp
  qed
  have hstruct_s2: "wf_state s2 \<and> inv_cdt_revocable s2 \<and> inv_badge_unique s2 \<and>
    inv_rights_monotonic s2"
    unfolding s2_def
    by (rule fold_cleanup_preserves_struct_invs[OF hwf_s1 hcdt_s1 hbadge_s1 hrights_s1])
  have hflow_s2: "inv_flow_admissible s2"
    unfolding s2_def by (rule fold_cleanup_preserves_flow[OF hflow_s1])
  have hcaps_s3: "m_caps s3 = m_caps s1"
    and hpds_s3: "m_pds s3 = m_pds s"
    and hnext_s3: "m_next_id s3 = m_next_id s"
    using hcaps_s2 hpds_s2 hnext_s2 unfolding s3_def
    by (simp_all add: cleanup_one_preserves_meta)
  have hstruct_s3: "wf_state s3 \<and> inv_cdt_revocable s3 \<and> inv_badge_unique s3 \<and>
    inv_rights_monotonic s3"
    using hstruct_s2 unfolding s3_def
    by (cases "removed = {}") (simp_all add: cleanup_one_preserves_struct_invs)
  have hflow_s3: "inv_flow_admissible s3"
  proof (cases "removed = {}")
    case True
    then show ?thesis using hflow_s2 unfolding s3_def by simp
  next
    case False
    then have eq: "s3 = cleanup_one cap removed s2" unfolding s3_def by simp
    show ?thesis
      unfolding eq inv_flow_admissible_def
    proof (intro allI impI)
      fix k c obj pd
      assume h: "m_caps (cleanup_one cap removed s2) k = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
        m_objects (cleanup_one cap removed s2) (c_obj c) = Some obj \<and>
        m_pds (cleanup_one cap removed s2) (c_holder c) = Some pd \<and>
        (Write \<in> c_rights c \<or> Call \<in> c_rights c)"
      have hcs: "m_caps s2 k = Some c" and hps: "m_pds s2 (c_holder c) = Some pd"
        using h cleanup_one_preserves_meta by simp_all
      have "m_objects s2 (c_obj c) \<noteq> None"
        using h cleanup_one_preserves_obj_meta(1)[of cap removed s2 "c_obj c"] by simp
      then obtain os where hos: "m_objects s2 (c_obj c) = Some os" by auto
      have hclr: "o_clearance obj = o_clearance os"
        using cleanup_one_preserves_obj_meta(2)[OF hos] h by blast
      have "admits os (p_taint pd)"
        using hflow_s2 hcs h hos hps unfolding inv_flow_admissible_def by blast
      then show "admits obj (p_taint pd)"
        unfolding admits_def using hclr by simp
    qed
  qed
  have hmap_s3: "inv_buffer_mapped s3"
  proof (cases "removed = {}")
    case True
    have eq: "s3 = s2" using True unfolding s3_def by simp
    have hmap_s: "inv_buffer_mapped s" using assms(1) unfolding all_invariants_def by blast
    have hmap2: "inv_buffer_mapped s2"
      unfolding s2_def
    proof (rule fold_cleanup_establishes_buffer_mapped[OF hwf_s1 hmap_s])
      show "m_caps s1 = m_caps s1" by simp
    next
      fix oid show "(m_objects s1 oid \<noteq> None) = (m_objects s oid \<noteq> None)" unfolding s1_def by simp
    next
      show "\<forall>oid obj obj'. m_objects s oid = Some obj \<and> m_objects s1 oid = Some obj' \<longrightarrow>
        o_kind obj' = o_kind obj \<and> o_server obj' = o_server obj \<and> o_mapped obj' \<subseteq> o_mapped obj"
        unfolding s1_def by auto
    next
      show "\<forall>oid obj obj' pd. m_objects s oid = Some obj \<and> m_objects s1 oid = Some obj' \<and>
        o_kind obj = Buffer \<and> pd \<in> o_mapped obj' \<and> pd \<noteq> monitor_pd \<and> o_server obj \<noteq> Some pd \<and>
        \<not> has_rw_cap s1 pd oid \<longrightarrow>
          (\<exists>v \<in> set victims. c_holder v = pd \<and> c_obj v = oid \<and> (Read \<in> c_rights v \<or> Write \<in> c_rights v))"
      proof (intro allI impI)
        fix oid obj obj' pd
        assume h: "m_objects s oid = Some obj \<and> m_objects s1 oid = Some obj' \<and>
          o_kind obj = Buffer \<and> pd \<in> o_mapped obj' \<and> pd \<noteq> monitor_pd \<and> o_server obj \<noteq> Some pd \<and>
          \<not> has_rw_cap s1 pd oid"
        from h have "pd \<in> o_mapped obj" unfolding s1_def by simp
        with hmap_s h obtain k c where
          hc: "m_caps s k = Some c" and hch: "c_holder c = pd" and
          hco: "c_obj c = oid" and hcr: "Read \<in> c_rights c \<or> Write \<in> c_rights c"
          unfolding inv_buffer_mapped_def by blast
        have "k \<noteq> cid \<and> descends s k cid"
        proof (cases "k = cid")
          case True
          with hc assms(2) have [simp]: "c = cap" by simp
          have "rs = c_rights cap" using `removed = {}` assms(4) unfolding removed_def by auto
          then have "m_caps s1 cid = Some (cap\<lparr> c_rights := rs \<rparr>)" using hcaps_s1 by simp
          then have "has_rw_cap s1 pd oid"
            using has_rw_cap_iff[OF hwf_s1] hch hco hcr `rs = c_rights cap` by auto
          with h show ?thesis by simp
        next
          case False
          have "descends s k cid"
          proof (rule ccontr)
            assume "\<not> descends s k cid"
            with False hc hcaps_s1 have "m_caps s1 k = Some c" by simp
            then have "has_rw_cap s1 pd oid" using has_rw_cap_iff[OF hwf_s1] hch hco hcr by blast
            with h show False by simp
          qed
          with False show ?thesis by simp
        qed
        moreover from wf_s hc have "c_id c = k" unfolding wf_state_def by blast
        ultimately have "c \<in> set victims" using hv_mem hc by simp
        then show "\<exists>v \<in> set victims. c_holder v = pd \<and> c_obj v = oid \<and>
          (Read \<in> c_rights v \<or> Write \<in> c_rights v)"
          using hch hco hcr by blast
      qed
    qed
    with eq show ?thesis by simp
  next
    case False
    have eq: "s3 = fold (\<lambda>v st. cleanup_one v (if v = cap then removed else c_rights v) st)
                        (victims @ [cap]) s1"
    proof -
      have hnot: "cap \<notin> set victims"
        using hv_mem wf_s assms(2) unfolding wf_state_def by auto
      have hfold_eq: "fold (\<lambda>v st. cleanup_one v (if v = cap then removed else c_rights v) st) victims s1 = s2"
      proof -
        have "\<And>st. fold (\<lambda>v st. cleanup_one v (if v = cap then removed else c_rights v) st) victims st =
                   fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims st"
          using hnot by (induct victims) auto
        then show ?thesis unfolding s2_def by simp
      qed
      show ?thesis using False hfold_eq unfolding s3_def by simp
    qed
    have hmap_s: "inv_buffer_mapped s" using assms(1) unfolding all_invariants_def by blast
    show ?thesis
      unfolding eq
    proof (rule fold_cleanup_establishes_buffer_mapped[OF hwf_s1 hmap_s])
      show "m_caps s1 = m_caps s1" by simp
    next
      fix oid show "(m_objects s1 oid \<noteq> None) = (m_objects s oid \<noteq> None)" unfolding s1_def by simp
    next
      show "\<forall>oid obj obj'. m_objects s oid = Some obj \<and> m_objects s1 oid = Some obj' \<longrightarrow>
        o_kind obj' = o_kind obj \<and> o_server obj' = o_server obj \<and> o_mapped obj' \<subseteq> o_mapped obj"
        unfolding s1_def by auto
    next
      show "\<forall>oid obj obj' pd. m_objects s oid = Some obj \<and> m_objects s1 oid = Some obj' \<and>
        o_kind obj = Buffer \<and> pd \<in> o_mapped obj' \<and> pd \<noteq> monitor_pd \<and> o_server obj \<noteq> Some pd \<and>
        \<not> has_rw_cap s1 pd oid \<longrightarrow>
          (\<exists>v \<in> set (victims @ [cap]). c_holder v = pd \<and> c_obj v = oid \<and>
            (Read \<in> (if v = cap then removed else c_rights v) \<or>
             Write \<in> (if v = cap then removed else c_rights v)))"
      proof (intro allI impI)
        fix oid obj obj' pd
        assume h: "m_objects s oid = Some obj \<and> m_objects s1 oid = Some obj' \<and>
          o_kind obj = Buffer \<and> pd \<in> o_mapped obj' \<and> pd \<noteq> monitor_pd \<and> o_server obj \<noteq> Some pd \<and>
          \<not> has_rw_cap s1 pd oid"
        from h have "pd \<in> o_mapped obj" unfolding s1_def by simp
        with hmap_s h obtain k c where
          hc: "m_caps s k = Some c" and hch: "c_holder c = pd" and
          hco: "c_obj c = oid" and hcr: "Read \<in> c_rights c \<or> Write \<in> c_rights c"
          unfolding inv_buffer_mapped_def by blast
        show "\<exists>v \<in> set (victims @ [cap]). c_holder v = pd \<and> c_obj v = oid \<and>
          (Read \<in> (if v = cap then removed else c_rights v) \<or>
           Write \<in> (if v = cap then removed else c_rights v))"
        proof (cases "k = cid")
          case True
          with hc assms(2) have [simp]: "c = cap" by simp
          have hrem_rw: "Read \<in> removed \<or> Write \<in> removed"
          proof (rule ccontr)
            assume "\<not> (Read \<in> removed \<or> Write \<in> removed)"
            then have "Read \<in> rs \<or> Write \<in> rs" using hcr unfolding removed_def by auto
            moreover have "m_caps s1 cid = Some (cap\<lparr> c_rights := rs \<rparr>)" using hcaps_s1 by simp
            ultimately have "has_rw_cap s1 pd oid"
              using has_rw_cap_iff[OF hwf_s1] hch hco by auto
            with h show False by simp
          qed
          show ?thesis using hch hco hrem_rw by (intro bexI[of _ cap]) auto
        next
          case False
          have "descends s k cid"
          proof (rule ccontr)
            assume "\<not> descends s k cid"
            with False hc hcaps_s1 have "m_caps s1 k = Some c" by simp
            then have "has_rw_cap s1 pd oid" using has_rw_cap_iff[OF hwf_s1] hch hco hcr by blast
            with h show False by simp
          qed
          moreover from wf_s hc have "c_id c = k" unfolding wf_state_def by blast
          ultimately have hmem: "c \<in> set victims" using hv_mem hc False by simp
          have hnot_cap: "c \<noteq> cap"
            using False `c_id c = k` wf_s assms(2) unfolding wf_state_def by auto
          show ?thesis using hmem hnot_cap hch hco hcr by (intro bexI[of _ c]) auto
        qed
      qed
    qed
  qed
  have hclean: "cleanup_holds_after s (OpNarrow monitor_pd cid rs) s3"
  proof -
    have hv_ok: "\<forall>vid v. m_caps s vid = Some v \<and> vid \<noteq> cid \<and> descends s vid cid \<longrightarrow>
      victim_cleanup_ok s v (c_rights v) s3"
    proof (intro allI impI)
      fix vid v assume h: "m_caps s vid = Some v \<and> vid \<noteq> cid \<and> descends s vid cid"
      from wf_s h have hid: "c_id v = vid" unfolding wf_state_def by blast
      then have hmem: "v \<in> set victims" using hv_mem h by simp
      show "victim_cleanup_ok s v (c_rights v) s3"
      proof (cases "removed = {}")
        case True
        with s3_def have eq: "s3 = s2" by simp
        show ?thesis
          unfolding eq
          by (rule fold_cleanup_establishes_all_victims_ok[OF hcaps_s2[symmetric] hnext_s2[symmetric] s2_def])
             (simp_all add: s1_def hmem)
      next
        case False
        have hnot: "cap \<notin> set victims" using hv_mem wf_s assms(2) unfolding wf_state_def by auto
        have hne_cap: "v \<noteq> cap" using h hid wf_s assms(2) unfolding wf_state_def by auto
        have eq: "s3 = fold (\<lambda>w st. cleanup_one w (if w = cap then removed else c_rights w) st)
                            (victims @ [cap]) s1"
        proof -
          have "\<And>st. fold (\<lambda>w st. cleanup_one w (if w = cap then removed else c_rights w) st) victims st =
                     fold (\<lambda>w st. cleanup_one w (c_rights w) st) victims st"
            using hnot by (induct victims) auto
          then show ?thesis using False unfolding s3_def s2_def by simp
        qed
        have hcaps_eq: "m_caps s1 = m_caps s3" and hnext_eq: "m_next_id s1 = m_next_id s3"
          using hcaps_s3 hnext_s3 unfolding s1_def by simp_all
        have hok := fold_cleanup_establishes_all_victims_ok[OF hcaps_eq hnext_eq eq,
          where s_orig = s and v = v]
        show ?thesis using hok hmem hne_cap unfolding s1_def by simp
      qed
    qed
    have hcap_ok: "victim_cleanup_ok s cap removed s3"
    proof (cases "removed = {}")
      case True
      show ?thesis using True unfolding victim_cleanup_ok_def by (cases "m_objects s (c_obj cap)") auto
    next
      case False
      show ?thesis
        using False hobj_none_s2 hobj_meta_s2 cleanup_one_preserves_meta
        unfolding s3_def
        by (intro cleanup_one_establishes_victim_ok) auto
    qed
    have hrun: "\<forall>pn p. m_pds s3 pn = Some p \<longrightarrow> p_running p"
      using hstruct_s3 unfolding wf_state_def by simp
    show ?thesis
      using assms(2) hcaps_s3 hcaps_s1 hv_ok hcap_ok hrun
      unfolding cleanup_holds_after_def removed_def by auto
  qed
  show ?thesis
    using hstruct_s3 hflow_s3 hmap_s3 hpds_s3 hclean
    unfolding all_invariants_def Let_def removed_def victims_def caps1_def s1_def s2_def s3_def
    by (auto intro: inv_taint_monotonic_of_eq_pds)
qed

section \<open>Single-step and multi-step preservation\<close>

lemma step_preserves_all_invariants:
  assumes "all_invariants s" and "step s a s'"
  shows "all_invariants s'"
proof -
  from assms(2) obtain v where hv: "exec_action a s = Some (v, s')" unfolding step_def by blast
  have wf_s: "wf_state s" using assms(1) unfolding all_invariants_def by blast
  show ?thesis
  proof (cases a)
    case (OpGrant req holder oid rs)
    with hv obtain obj orig pd where
      hn: "holder \<noteq> monitor_pd" and ho: "m_objects s oid = Some obj" and
      hor: "m_originals s oid = Some orig" and
      hpd: "m_pds (ensure_pd holder s) holder = Some pd" and
      hadm: "Write \<in> rs \<longrightarrow> admits obj (p_taint pd)" and
      hkind: "o_kind obj \<noteq> Tool \<and> o_kind obj \<noteq> Sanitiser" and
      hs': "s' = (let (cid, s2) = new_cap holder oid rs None orig (ensure_pd holder s);
                       s3 = map_buffer_if_rw holder oid rs s2
                   in if Read \<in> rs then do_taint holder (o_label obj) s3 else s3)"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    let ?s1 = "ensure_pd holder s"
    let ?p = "new_cap holder oid rs None orig ?s1"
    have hs1: "all_invariants ?s1" by (rule ensure_pd_all_invariants[OF assms(1)])
    have ho1: "m_objects ?s1 oid = Some obj" and hor1: "m_originals ?s1 oid = Some orig"
      using ho hor unfolding ensure_pd_def by (cases "m_pds s holder") auto
    have hs2: "all_invariants (snd ?p)"
      using new_cap_from_orig_properties[OF hs1 hn hpd ho1 hor1] hadm hkind
      by (auto simp: admits_def)
    have hnew_cap: "m_caps (snd ?p) (fst ?p) =
      Some \<lparr> c_id = fst ?p, c_holder = holder, c_obj = oid, c_rights = rs, c_badge = None, c_parent = Some orig \<rparr>"
      using new_cap_from_orig_properties[OF hs1 hn hpd ho1 hor1] hadm hkind by auto
    have hs3: "all_invariants (map_buffer_if_rw holder oid rs (snd ?p))"
      using map_buffer_if_rw_properties[OF hs2] ho1 hnew_cap
      unfolding new_cap_def Let_def by auto
    have s'_eq: "s' = (if Read \<in> rs then do_taint holder (o_label obj) (map_buffer_if_rw holder oid rs (snd ?p))
                       else map_buffer_if_rw holder oid rs (snd ?p))"
      using hs' by (simp add: case_prod_beta)
    show ?thesis
      using s'_eq hs3 do_taint_properties[OF hs3] by (cases "Read \<in> rs") auto
  next
    case (OpMint req holder oid rs b)
    with hv obtain obj orig pd where
      hn: "holder \<noteq> monitor_pd" and ho: "m_objects s oid = Some obj" and
      hor: "m_originals s oid = Some orig" and hbf: "badge_free s oid b" and
      hpd: "m_pds (ensure_pd holder s) holder = Some pd" and
      hadm: "Write \<in> rs \<or> Call \<in> rs \<longrightarrow> admits obj (p_taint pd)" and
      hs': "s' = snd (new_cap holder oid rs (Some b) orig (ensure_pd holder s))"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    let ?s1 = "ensure_pd holder s"
    have hs1: "all_invariants ?s1" by (rule ensure_pd_all_invariants[OF assms(1)])
    have ho1: "m_objects ?s1 oid = Some obj" and hor1: "m_originals ?s1 oid = Some orig"
      and hbf1: "badge_free ?s1 oid b"
      using ho hor hbf unfolding ensure_pd_def badge_free_def live_caps_def
      by (cases "m_pds s holder") auto
    show ?thesis
      using hs' new_cap_from_orig_properties[OF hs1 hn hpd ho1 hor1 hadm] hbf1 by auto
  next
    case (OpNarrow req cid rs)
    with hv obtain cap where
      hc: "m_caps s cid = Some cap" and hn: "c_holder cap \<noteq> monitor_pd" and hrs: "rs \<subseteq> c_rights cap" and
      hs': "s' = (let removed = c_rights cap - rs;
                      victims = filter (\<lambda>c. c_id c \<noteq> cid \<and> descends_b (m_caps s) (c_id c) cid) (live_caps s);
                      caps1 = (delete_map_keys (map c_id victims) (m_caps s))(cid \<mapsto> cap\<lparr> c_rights := rs \<rparr>);
                      s1 = s\<lparr> m_caps := caps1 \<rparr>;
                      s2 = fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims s1
                  in if removed = {} then s2 else cleanup_one cap removed s2)"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using narrow_properties[OF assms(1) hc hn hrs] hs' by (simp add: Let_def)
  next
    case (OpRevoke req cid)
    with hv obtain cap where
      hc: "m_caps s cid = Some cap" and hn: "c_holder cap \<noteq> monitor_pd" and
      hs': "s' = revoke_tree cid s"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using revoke_tree_properties[OF assms(1) hc hn] hs' by simp
  next
    case (OpTaint req holder lbls)
    with hv have hs': "s' = do_taint holder lbls s"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using do_taint_properties[OF assms(1)] hs' by simp
  next
    case (OpDeclassify req holder oid b)
    with hv obtain obj orig where
      hn: "holder \<noteq> monitor_pd" and ho: "m_objects s oid = Some obj" and
      hor: "m_originals s oid = Some orig" and hbf: "badge_free s oid b" and
      hk: "o_kind obj = Sanitiser" and
      hs': "s' = snd (new_cap holder oid {Call} (Some b) orig (ensure_pd holder s))"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    let ?s1 = "ensure_pd holder s"
    have hs1: "all_invariants ?s1" by (rule ensure_pd_all_invariants[OF assms(1)])
    have "m_pds ?s1 holder \<noteq> None" unfolding ensure_pd_def by (cases "m_pds s holder") auto
    then obtain pd where hpd: "m_pds ?s1 holder = Some pd" by auto
    have ho1: "m_objects ?s1 oid = Some obj" and hor1: "m_originals ?s1 oid = Some orig"
      and hbf1: "badge_free ?s1 oid b"
      using ho hor hbf unfolding ensure_pd_def badge_free_def live_caps_def
      by (cases "m_pds s holder") auto
    have hclr: "o_clearance obj = None" using wf_s ho hk unfolding wf_state_def by blast
    have hadm: "Write \<in> {Call} \<or> Call \<in> {Call} \<Longrightarrow> admits obj (p_taint pd)"
      using hclr unfolding admits_def by simp
    show ?thesis
      using hs' new_cap_from_orig_properties[OF hs1 hn hpd ho1 hor1 hadm] hbf1 by auto
  next
    case (ActRead holder cid)
    with hv obtain cap obj where
      hs': "s' = do_taint holder (o_label obj) s"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using do_taint_properties[OF assms(1)] hs' by simp
  next
    case (ActWrite holder cid dat)
    with hv obtain cap obj pd where
      ho: "m_objects s (c_obj cap) = Some obj" and
      hs': "s' = s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj\<lparr> o_contents := dat, o_label := o_label obj \<union> p_taint pd \<rparr>) \<rparr>"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using hs' invs_update_obj_fields[OF assms(1) ho] by simp
  next
    case (ActCall holder cid dat hold)
    from hv ActCall show ?thesis
      unfolding exec_action_def
    proof (auto split: if_splits option.splits)
      fix cap obj sink_id sink_obj
      assume hso: "m_objects s sink_id = Some sink_obj"
      show "all_invariants (s\<lparr> m_objects := (m_objects s)(sink_id \<mapsto> sink_obj\<lparr> o_received := o_received sink_obj @ [dat] \<rparr>) \<rparr>)"
        by (rule invs_update_obj_fields[OF assms(1) hso]) simp_all
    next
      fix cap obj pd b
      assume ho: "m_objects s (c_obj cap) = Some obj"
      show "all_invariants (s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj\<lparr> o_inflight := o_inflight obj @ [(b, holder, dat)] \<rparr>) \<rparr>)"
        by (rule invs_update_obj_fields[OF assms(1) ho]) simp_all
    next
      fix cap obj pd b
      assume ho: "m_objects s (c_obj cap) = Some obj"
      have h1: "all_invariants (s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj\<lparr> o_received := o_received obj @ [dat] \<rparr>) \<rparr>)"
        by (rule invs_update_obj_fields[OF assms(1) ho]) simp_all
      show "all_invariants (do_taint holder (o_label obj) (s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj\<lparr> o_received := o_received obj @ [dat] \<rparr>) \<rparr>))"
        using do_taint_properties[OF h1] by simp
    qed
  next
    case (ActSend holder cid dat)
    with hv obtain cap obj pd b where
      ho: "m_objects s (c_obj cap) = Some obj" and
      hs': "s' = s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj\<lparr> o_queue := o_queue obj @ [(b, holder, dat)] \<rparr>) \<rparr>"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using hs' invs_update_obj_fields[OF assms(1) ho] by simp
  next
    case (ActCopy holder cid opt_rs)
    with hv obtain cap where
      hn: "holder \<noteq> monitor_pd" and hc: "m_caps s cid = Some cap" and hch: "c_holder cap = holder" and
      hrs: "(case opt_rs of None \<Rightarrow> c_rights cap | Some r \<Rightarrow> r) \<subseteq> c_rights cap" and
      hs': "s' = snd (new_cap holder (c_obj cap) (case opt_rs of None \<Rightarrow> c_rights cap | Some r \<Rightarrow> r) (c_badge cap) cid s)"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    from wf_s hc obtain obj pd where
      ho: "m_objects s (c_obj cap) = Some obj" and hpd: "m_pds s holder = Some pd"
      using hch unfolding wf_state_def by blast
    have hadm: "Write \<in> (case opt_rs of None \<Rightarrow> c_rights cap | Some r \<Rightarrow> r) \<or>
                Call \<in> (case opt_rs of None \<Rightarrow> c_rights cap | Some r \<Rightarrow> r) \<Longrightarrow>
                admits obj (p_taint pd)"
      using assms(1) hc hch hn ho hpd hrs unfolding all_invariants_def inv_flow_admissible_def by auto
    show ?thesis
      using hs' new_cap_derived_properties[OF assms(1) hn hpd hc _ ho hrs hadm] hch hn by auto
  next
    case (ActTransfer holder cid via_id to_pd)
    with hv obtain cap target_obj rpd where
      hhn: "holder \<noteq> monitor_pd" and htn: "to_pd \<noteq> monitor_pd" and
      hc: "m_caps s cid = Some cap" and hch: "c_holder cap = holder" and
      ho: "m_objects s (c_obj cap) = Some target_obj" and
      hrpd: "m_pds (ensure_pd to_pd s) to_pd = Some rpd" and
      hadm: "Write \<in> c_rights cap \<or> Call \<in> c_rights cap \<Longrightarrow> admits target_obj (p_taint rpd)" and
      hs': "s' = (let (new_cid, s2) = new_cap to_pd (c_obj cap) (c_rights cap) (c_badge cap) cid (ensure_pd to_pd s);
                      s3 = map_buffer_if_rw to_pd (c_obj cap) (c_rights cap) s2
                  in if Read \<in> c_rights cap then do_taint to_pd (o_label target_obj) s3 else s3)"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    let ?s1 = "ensure_pd to_pd s"
    let ?p = "new_cap to_pd (c_obj cap) (c_rights cap) (c_badge cap) cid ?s1"
    have hs1: "all_invariants ?s1" by (rule ensure_pd_all_invariants[OF assms(1)])
    have hc1: "m_caps ?s1 cid = Some cap" and ho1: "m_objects ?s1 (c_obj cap) = Some target_obj"
      using hc ho unfolding ensure_pd_def by (cases "m_pds s to_pd") auto
    have hder := new_cap_derived_properties[OF hs1 htn hrpd hc1 _ ho1 subset_refl hadm]
    have hs2: "all_invariants (snd ?p)" and hnew_cap: "m_caps (snd ?p) (fst ?p) =
      Some \<lparr> c_id = fst ?p, c_holder = to_pd, c_obj = c_obj cap, c_rights = c_rights cap,
             c_badge = c_badge cap, c_parent = Some cid \<rparr>"
      using hder hch hhn by auto
    have hs3: "all_invariants (map_buffer_if_rw to_pd (c_obj cap) (c_rights cap) (snd ?p))"
      using map_buffer_if_rw_properties[OF hs2] ho1 hnew_cap
      unfolding new_cap_def Let_def by auto
    have s'_eq: "s' = (if Read \<in> c_rights cap
                       then do_taint to_pd (o_label target_obj) (map_buffer_if_rw to_pd (c_obj cap) (c_rights cap) (snd ?p))
                       else map_buffer_if_rw to_pd (c_obj cap) (c_rights cap) (snd ?p))"
      using hs' by (simp add: case_prod_beta)
    show ?thesis
      using s'_eq hs3 do_taint_properties[OF hs3] by (cases "Read \<in> c_rights cap") auto
  next
    case (SrvProcess oid)
    with hv obtain obj where
      ho: "m_objects s oid = Some obj" and
      hs': "s' = s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj\<lparr> o_received := o_received obj @ map (\<lambda>(_, _, d). d) (o_queue obj), o_queue := [] \<rparr>) \<rparr>"
      unfolding exec_action_def by (auto split: option.splits)
    show ?thesis using hs' invs_update_obj_fields[OF assms(1) ho] by simp
  next
    case (SrvReply oid)
    with hv obtain obj where
      ho: "m_objects s oid = Some obj" and
      hs': "s' = fold (\<lambda>(_, caller, _) st. if m_pds st caller \<noteq> None then do_taint caller (o_label obj) st else st)
                      (o_inflight obj)
                      (s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj\<lparr> o_received := o_received obj @ map (\<lambda>(_, _, d). d) (o_inflight obj), o_inflight := [] \<rparr>) \<rparr>)"
      unfolding exec_action_def by (auto split: option.splits)
    have h1: "all_invariants (s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj\<lparr> o_received := o_received obj @ map (\<lambda>(_, _, d). d) (o_inflight obj), o_inflight := [] \<rparr>) \<rparr>)"
      by (rule invs_update_obj_fields[OF assms(1) ho]) simp_all
    have hfold: "\<And>xs st. all_invariants st \<Longrightarrow>
      all_invariants (fold (\<lambda>(_, caller, _) st. if m_pds st caller \<noteq> None then do_taint caller (o_label obj) st else st) xs st)"
    proof -
      fix xs st assume "all_invariants st"
      then show "all_invariants (fold (\<lambda>(_, caller, _) st. if m_pds st caller \<noteq> None then do_taint caller (o_label obj) st else st) xs st)"
        by (induct xs arbitrary: st) (auto split: prod.splits simp: do_taint_properties)
    qed
    show ?thesis using hs' hfold[OF h1] by simp
  qed
qed

lemma steps_preserves_all_invariants:
  assumes "all_invariants s" and "steps s s'"
  shows "all_invariants s'"
  using assms(2,1)
  by (induct rule: rtranclp.induct) (auto intro: step_preserves_all_invariants)

section \<open>Planned theorems THM-01 to THM-07\<close>

(* THM-01 (I1): A domain can use only capabilities in its own CSpace. *)
theorem cspace_confinement:
  assumes "step s a s'"
      and "(h, cid) \<in> action_uses_caps a"
  shows "\<exists>c. m_caps s cid = Some c \<and> c_holder c = h"
  using assms
  unfolding step_def action_uses_caps_def exec_action_def
  by (cases a) (auto split: if_splits option.splits)

(* THM-02 (I2): Every non-monitor capability descends from a monitor original. *)
theorem cdt_revocability:
  assumes "all_invariants s" and "steps s s'"
  shows "inv_cdt_revocable s'"
  using steps_preserves_all_invariants[OF assms]
  unfolding all_invariants_def by blast

(* THM-03 (I3): No two live capabilities to the same object share a badge
   outside a single derivation subtree. *)
theorem badge_uniqueness:
  assumes "all_invariants s" and "steps s s'"
  shows "inv_badge_unique s'"
  using steps_preserves_all_invariants[OF assms]
  unfolding all_invariants_def by blast

(* THM-04 (I4): Narrowing and copying never add rights beyond the parent. *)
theorem rights_monotonic:
  assumes "all_invariants s" and "steps s s'"
  shows "inv_rights_monotonic s'"
  using steps_preserves_all_invariants[OF assms]
  unfolding all_invariants_def by blast

(* THM-05 (I5): A domain holds Write or Call only if its taint is admitted
   by the target object's clearance. *)
theorem flow_admissibility:
  assumes "all_invariants s" and "steps s s'"
  shows "inv_flow_admissible s'"
  using steps_preserves_all_invariants[OF assms]
  unfolding all_invariants_def by blast

(* THM-06 (I6): Domain taint never decreases across any transition. *)
theorem taint_monotonic:
  assumes "all_invariants s" and "step s a s'"
  shows "inv_taint_monotonic s s'"
proof -
  from assms(2) obtain v where hv: "exec_action a s = Some (v, s')" unfolding step_def by blast
  have hm_new: "\<And>h oid rs b orig st. inv_taint_monotonic st (snd (new_cap h oid rs b orig st))"
    unfolding new_cap_def Let_def inv_taint_monotonic_def by auto
  have hm_map: "\<And>h oid rs st. inv_taint_monotonic st (map_buffer_if_rw h oid rs st)"
    unfolding map_buffer_if_rw_def inv_taint_monotonic_def by (auto split: option.splits if_splits)
  show ?thesis
  proof (cases a)
    case (OpGrant req holder oid rs)
    with hv obtain obj orig pd where
      hs': "s' = (let (cid, s2) = new_cap holder oid rs None orig (ensure_pd holder s);
                       s3 = map_buffer_if_rw holder oid rs s2
                   in if Read \<in> rs then do_taint holder (o_label obj) s3 else s3)"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    let ?s1 = "ensure_pd holder s"
    let ?s2 = "snd (new_cap holder oid rs None orig ?s1)"
    let ?s3 = "map_buffer_if_rw holder oid rs ?s2"
    have hs1: "all_invariants ?s1" by (rule ensure_pd_all_invariants[OF assms(1)])
    have h1: "inv_taint_monotonic s ?s1" by (rule ensure_pd_taint_mono)
    have h2: "inv_taint_monotonic ?s1 ?s2" by (rule hm_new)
    have h3: "inv_taint_monotonic ?s2 ?s3" by (rule hm_map)
    from hv OpGrant obtain obj' orig' pd' where
      hn: "holder \<noteq> monitor_pd" and ho: "m_objects s oid = Some obj'" and
      hor: "m_originals s oid = Some orig'" and
      hpd: "m_pds ?s1 holder = Some pd'" and
      hadm: "Write \<in> rs \<longrightarrow> admits obj' (p_taint pd')" and
      hkind: "o_kind obj' \<noteq> Tool \<and> o_kind obj' \<noteq> Sanitiser"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    have ho1: "m_objects ?s1 oid = Some obj'" and hor1: "m_originals ?s1 oid = Some orig'"
      using ho hor unfolding ensure_pd_def by (cases "m_pds s holder") auto
    have hs2: "all_invariants ?s2"
      using new_cap_from_orig_properties[OF hs1 hn hpd ho1 hor1] hadm hkind by auto
    have hnc: "m_caps ?s2 (fst (new_cap holder oid rs None orig ?s1)) =
      Some \<lparr> c_id = fst (new_cap holder oid rs None orig ?s1), c_holder = holder,
             c_obj = oid, c_rights = rs, c_badge = None, c_parent = Some orig \<rparr>"
      using new_cap_from_orig_properties[OF hs1 hn hpd ho1 hor1] hadm hkind by auto
    have hs3: "all_invariants ?s3"
      using map_buffer_if_rw_properties[OF hs2] ho1 hnc unfolding new_cap_def Let_def by auto
    have h4: "inv_taint_monotonic ?s3 s'"
      using hs' do_taint_properties[OF hs3] by (cases "Read \<in> rs") (auto simp: case_prod_beta)
    show ?thesis using h1 h2 h3 h4 by (blast intro: inv_taint_monotonic_trans)
  next
    case (OpMint req holder oid rs b)
    with hv obtain orig where
      hs': "s' = snd (new_cap holder oid rs (Some b) orig (ensure_pd holder s))"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    show ?thesis using hs' ensure_pd_taint_mono hm_new by (blast intro: inv_taint_monotonic_trans)
  next
    case (OpNarrow req cid rs)
    with hv obtain cap where
      hc: "m_caps s cid = Some cap" and hn: "c_holder cap \<noteq> monitor_pd" and hrs: "rs \<subseteq> c_rights cap" and
      hs': "s' = (let removed = c_rights cap - rs;
                      victims = filter (\<lambda>c. c_id c \<noteq> cid \<and> descends_b (m_caps s) (c_id c) cid) (live_caps s);
                      caps1 = (delete_map_keys (map c_id victims) (m_caps s))(cid \<mapsto> cap\<lparr> c_rights := rs \<rparr>);
                      s1 = s\<lparr> m_caps := caps1 \<rparr>;
                      s2 = fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims s1
                  in if removed = {} then s2 else cleanup_one cap removed s2)"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using narrow_properties[OF assms(1) hc hn hrs] hs' by (simp add: Let_def)
  next
    case (OpRevoke req cid)
    with hv obtain cap where
      hc: "m_caps s cid = Some cap" and hn: "c_holder cap \<noteq> monitor_pd" and
      hs': "s' = revoke_tree cid s"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using revoke_tree_properties[OF assms(1) hc hn] hs' by simp
  next
    case (OpTaint req holder lbls)
    with hv have hs': "s' = do_taint holder lbls s"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using do_taint_properties[OF assms(1)] hs' by simp
  next
    case (OpDeclassify req holder oid b)
    with hv obtain orig where
      hs': "s' = snd (new_cap holder oid {Call} (Some b) orig (ensure_pd holder s))"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    show ?thesis using hs' ensure_pd_taint_mono hm_new by (blast intro: inv_taint_monotonic_trans)
  next
    case (ActRead holder cid)
    with hv obtain obj where
      hs': "s' = do_taint holder (o_label obj) s"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using do_taint_properties[OF assms(1)] hs' by simp
  next
    case (ActWrite holder cid dat)
    with hv obtain cap obj pd where
      hs': "s' = s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj\<lparr> o_contents := dat, o_label := o_label obj \<union> p_taint pd \<rparr>) \<rparr>"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using hs' by (simp add: inv_taint_monotonic_of_eq_pds)
  next
    case (ActCall holder cid dat hold)
    from hv ActCall show ?thesis
      unfolding exec_action_def
    proof (auto split: if_splits option.splits)
      fix cap obj sink_id sink_obj
      show "inv_taint_monotonic s (s\<lparr> m_objects := (m_objects s)(sink_id \<mapsto> sink_obj\<lparr> o_received := o_received sink_obj @ [dat] \<rparr>) \<rparr>)"
        by (simp add: inv_taint_monotonic_of_eq_pds)
    next
      fix cap obj pd b
      show "inv_taint_monotonic s (s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj\<lparr> o_inflight := o_inflight obj @ [(b, holder, dat)] \<rparr>) \<rparr>)"
        by (simp add: inv_taint_monotonic_of_eq_pds)
    next
      fix cap obj pd b
      assume ho: "m_objects s (c_obj cap) = Some obj"
      let ?s1 = "s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj\<lparr> o_received := o_received obj @ [dat] \<rparr>) \<rparr>"
      have hs1: "all_invariants ?s1" by (rule invs_update_obj_fields[OF assms(1) ho]) simp_all
      have hm1: "inv_taint_monotonic s ?s1" by (simp add: inv_taint_monotonic_of_eq_pds)
      show "inv_taint_monotonic s (do_taint holder (o_label obj) ?s1)"
        using hm1 do_taint_properties[OF hs1] by (blast intro: inv_taint_monotonic_trans)
    qed
  next
    case (ActSend holder cid dat)
    with hv obtain cap obj pd b where
      hs': "s' = s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj\<lparr> o_queue := o_queue obj @ [(b, holder, dat)] \<rparr>) \<rparr>"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using hs' by (simp add: inv_taint_monotonic_of_eq_pds)
  next
    case (ActCopy holder cid opt_rs)
    with hv obtain cap where
      hs': "s' = snd (new_cap holder (c_obj cap) (case opt_rs of None \<Rightarrow> c_rights cap | Some r \<Rightarrow> r) (c_badge cap) cid s)"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    show ?thesis using hs' hm_new by simp
  next
    case (ActTransfer holder cid via_id to_pd)
    with hv obtain cap target_obj rpd where
      hhn: "holder \<noteq> monitor_pd" and htn: "to_pd \<noteq> monitor_pd" and
      hc: "m_caps s cid = Some cap" and hch: "c_holder cap = holder" and
      ho: "m_objects s (c_obj cap) = Some target_obj" and
      hrpd: "m_pds (ensure_pd to_pd s) to_pd = Some rpd" and
      hadm: "Write \<in> c_rights cap \<or> Call \<in> c_rights cap \<Longrightarrow> admits target_obj (p_taint rpd)" and
      hs': "s' = (let (new_cid, s2) = new_cap to_pd (c_obj cap) (c_rights cap) (c_badge cap) cid (ensure_pd to_pd s);
                      s3 = map_buffer_if_rw to_pd (c_obj cap) (c_rights cap) s2
                  in if Read \<in> c_rights cap then do_taint to_pd (o_label target_obj) s3 else s3)"
      unfolding exec_action_def by (auto split: if_splits option.splits prod.splits)
    let ?s1 = "ensure_pd to_pd s"
    let ?s2 = "snd (new_cap to_pd (c_obj cap) (c_rights cap) (c_badge cap) cid ?s1)"
    let ?s3 = "map_buffer_if_rw to_pd (c_obj cap) (c_rights cap) ?s2"
    have hs1: "all_invariants ?s1" by (rule ensure_pd_all_invariants[OF assms(1)])
    have hc1: "m_caps ?s1 cid = Some cap" and ho1: "m_objects ?s1 (c_obj cap) = Some target_obj"
      using hc ho unfolding ensure_pd_def by (cases "m_pds s to_pd") auto
    have hder := new_cap_derived_properties[OF hs1 htn hrpd hc1 _ ho1 subset_refl hadm]
    have hs2: "all_invariants ?s2" and hnc: "m_caps ?s2 (fst (new_cap to_pd (c_obj cap) (c_rights cap) (c_badge cap) cid ?s1)) =
      Some \<lparr> c_id = fst (new_cap to_pd (c_obj cap) (c_rights cap) (c_badge cap) cid ?s1),
             c_holder = to_pd, c_obj = c_obj cap, c_rights = c_rights cap,
             c_badge = c_badge cap, c_parent = Some cid \<rparr>"
      using hder hch hhn by auto
    have hs3: "all_invariants ?s3"
      using map_buffer_if_rw_properties[OF hs2] ho1 hnc unfolding new_cap_def Let_def by auto
    have h1: "inv_taint_monotonic s ?s1" by (rule ensure_pd_taint_mono)
    have h2: "inv_taint_monotonic ?s1 ?s2" by (rule hm_new)
    have h3: "inv_taint_monotonic ?s2 ?s3" by (rule hm_map)
    have h4: "inv_taint_monotonic ?s3 s'"
      using hs' do_taint_properties[OF hs3] by (cases "Read \<in> c_rights cap") (auto simp: case_prod_beta)
    show ?thesis using h1 h2 h3 h4 by (blast intro: inv_taint_monotonic_trans)
  next
    case (SrvProcess oid)
    with hv obtain obj where
      hs': "s' = s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj\<lparr> o_received := o_received obj @ map (\<lambda>(_, _, d). d) (o_queue obj), o_queue := [] \<rparr>) \<rparr>"
      unfolding exec_action_def by (auto split: option.splits)
    show ?thesis using hs' by (simp add: inv_taint_monotonic_of_eq_pds)
  next
    case (SrvReply oid)
    with hv obtain obj where
      ho: "m_objects s oid = Some obj" and
      hs': "s' = fold (\<lambda>(_, caller, _) st. if m_pds st caller \<noteq> None then do_taint caller (o_label obj) st else st)
                      (o_inflight obj)
                      (s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj\<lparr> o_received := o_received obj @ map (\<lambda>(_, _, d). d) (o_inflight obj), o_inflight := [] \<rparr>) \<rparr>)"
      unfolding exec_action_def by (auto split: option.splits)
    let ?s1 = "s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj\<lparr> o_received := o_received obj @ map (\<lambda>(_, _, d). d) (o_inflight obj), o_inflight := [] \<rparr>) \<rparr>"
    have h1: "all_invariants ?s1" by (rule invs_update_obj_fields[OF assms(1) ho]) simp_all
    have hm1: "inv_taint_monotonic s ?s1" by (simp add: inv_taint_monotonic_of_eq_pds)
    have hfold: "\<And>xs st. all_invariants st \<Longrightarrow>
      inv_taint_monotonic st (fold (\<lambda>(_, caller, _) st. if m_pds st caller \<noteq> None then do_taint caller (o_label obj) st else st) xs st)"
    proof -
      fix xs st assume "all_invariants st"
      then show "inv_taint_monotonic st (fold (\<lambda>(_, caller, _) st. if m_pds st caller \<noteq> None then do_taint caller (o_label obj) st else st) xs st)"
      proof (induct xs arbitrary: st)
        case Nil
        then show ?case by simp
      next
        case (Cons x xs)
        show ?case
        proof (cases x)
          case (fields b caller d)
          show ?thesis
          proof (cases "m_pds st caller \<noteq> None")
            case True
            have ha: "all_invariants (do_taint caller (o_label obj) st)"
              and hm: "inv_taint_monotonic st (do_taint caller (o_label obj) st)"
              using do_taint_properties[OF Cons.prems] by blast+
            have ih := Cons.hyps[OF ha]
            show ?thesis using fields True hm ih by (auto intro: inv_taint_monotonic_trans)
          next
            case False
            with fields Cons.hyps[OF Cons.prems] show ?thesis by simp
          qed
        qed
      qed
    qed
    show ?thesis using hs' hm1 hfold[OF h1] by (blast intro: inv_taint_monotonic_trans)
  qed
qed

(* Multi-step corollary for THM-06. *)
corollary taint_monotonic_steps:
  assumes "all_invariants s" and "steps s s'"
  shows "inv_taint_monotonic s s'"
  using assms(2,1)
proof (induct rule: rtranclp.induct)
  case (rtrancl_refl a)
  then show ?case by simp
next
  case (rtrancl_into_rtrancl a b c)
  have hb: "all_invariants b"
    by (rule steps_preserves_all_invariants[OF rtrancl_into_rtrancl.prems rtrancl_into_rtrancl.hyps(1)])
  from rtrancl_into_rtrancl.hyps(2) obtain act where "step b act c" by blast
  have hbc: "inv_taint_monotonic b c" by (rule taint_monotonic[OF hb `step b act c`])
  show ?case
    by (rule inv_taint_monotonic_trans[OF rtrancl_into_rtrancl.hyps(3)[OF rtrancl_into_rtrancl.prems] hbc])
qed

(* THM-07 (I7): After revocation or narrowing completes, all clean-up properties hold. *)
theorem revocation_cleanup:
  assumes "all_invariants s" and "step s a s'"
  shows "cleanup_holds_after s a s'"
proof -
  from assms(2) obtain v where hv: "exec_action a s = Some (v, s')" unfolding step_def by blast
  show ?thesis
  proof (cases a)
    case (OpRevoke req cid)
    with hv obtain cap where
      hc: "m_caps s cid = Some cap" and hn: "c_holder cap \<noteq> monitor_pd" and
      hs': "s' = revoke_tree cid s"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    from revoke_tree_properties[OF assms(1) hc hn] hs'
    show ?thesis unfolding cleanup_holds_after_def all_invariants_def by simp
  next
    case (OpNarrow req cid rs)
    with hv obtain cap where
      hc: "m_caps s cid = Some cap" and hn: "c_holder cap \<noteq> monitor_pd" and hrs: "rs \<subseteq> c_rights cap" and
      hs': "s' = (let removed = c_rights cap - rs;
                      victims = filter (\<lambda>c. c_id c \<noteq> cid \<and> descends_b (m_caps s) (c_id c) cid) (live_caps s);
                      caps1 = (delete_map_keys (map c_id victims) (m_caps s))(cid \<mapsto> cap\<lparr> c_rights := rs \<rparr>);
                      s1 = s\<lparr> m_caps := caps1 \<rparr>;
                      s2 = fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims s1
                  in if removed = {} then s2 else cleanup_one cap removed s2)"
      unfolding exec_action_def by (auto split: if_splits option.splits)
    show ?thesis using narrow_properties[OF assms(1) hc hn hrs] hs' by (simp add: Let_def)
  qed (simp_all add: cleanup_holds_after_def)
qed

section \<open>Non-vacuity witnesses (V4)\<close>

definition w_vault :: obj_state where
  "w_vault = \<lparr>
    o_name = ''vault'', o_kind = Store, o_label = {''credentials''}, o_base_label = {''credentials''},
    o_clearance = None, o_external = False, o_contents = ''secret'', o_response = '''',
    o_server = None, o_sink = None, o_filter = (\<lambda>_. True),
    o_mapped = {}, o_queue = [], o_inflight = [], o_received = []
  \<rparr>"

definition w_email :: obj_state where
  "w_email = \<lparr>
    o_name = ''email'', o_kind = Tool, o_label = {}, o_base_label = {},
    o_clearance = Some {}, o_external = True, o_contents = '''', o_response = '''',
    o_server = Some ''mail'', o_sink = None, o_filter = (\<lambda>_. True),
    o_mapped = {}, o_queue = [], o_inflight = [], o_received = []
  \<rparr>"

definition w_shm :: obj_state where
  "w_shm = \<lparr>
    o_name = ''shm'', o_kind = Buffer, o_label = {}, o_base_label = {},
    o_clearance = None, o_external = False, o_contents = '''', o_response = '''',
    o_server = Some ''fs'', o_sink = None, o_filter = (\<lambda>_. True),
    o_mapped = {}, o_queue = [], o_inflight = [], o_received = []
  \<rparr>"

(* Reachable state with vault and email registered, agent holding minted Call cap on email. *)
lemma flow_admissibility_nonvacuous:
  "\<exists>s0 s1.
     all_invariants s0 \<and>
     steps s0 s1 \<and>
     inv_flow_admissible s1 \<and>
     check_tainted s1 ''agent'' {''credentials''} \<and>
     check_no_caps s1 ''agent'' ''email''"
proof -
  let ?s_a = "the (add_object w_vault init_state)"
  let ?s0  = "the (add_object w_email ?s_a)"
  have ha: "add_object w_vault init_state = Some ?s_a"
    by (simp add: add_object_def init_state_def w_vault_def)
  have hb: "add_object w_email ?s_a = Some ?s0"
    by (simp add: add_object_def init_state_def w_vault_def w_email_def)
  have hs0: "all_invariants ?s0"
    using init_state_all_invariants add_object_preserves_all_invariants[OF _ ha]
      add_object_preserves_all_invariants[OF _ hb] by blast
  (* Grant agent Read on vault (cap 3) — immediately taints? Wait: let's mint email first, then grant vault! *)
  let ?s1 = "snd (the (exec_action (OpMint monitor_pd ''agent'' ''email'' {Call} 1) ?s0))"
  let ?s2 = "snd (the (exec_action (OpGrant monitor_pd ''agent'' ''vault'' {Read}) ?s1))"
  have step1: "step ?s0 (OpMint monitor_pd ''agent'' ''email'' {Call} 1) ?s1"
    unfolding step_def
    by (simp add: exec_action_def add_object_def init_state_def w_vault_def w_email_def
                  ensure_pd_def badge_free_def live_caps_def List.map_filter_def admits_def
                  new_cap_def monitor_pd_def)
  have step2: "step ?s1 (OpGrant monitor_pd ''agent'' ''vault'' {Read}) ?s2"
    unfolding step_def
    by (simp add: exec_action_def add_object_def init_state_def w_vault_def w_email_def
                  ensure_pd_def badge_free_def live_caps_def List.map_filter_def admits_def
                  new_cap_def map_buffer_if_rw_def do_taint_def taint_cut_one_def
                  revoke_tree_def delete_caps_def delete_map_keys_def cleanup_one_def
                  monitor_pd_def)
  have hsteps: "steps ?s0 ?s2"
    using step1 step2 by (meson rtrancl_into_rtrancl rtranclp.rtrancl_refl rtranclp.rtrancl_into_rtrancl)
  have hflow: "inv_flow_admissible ?s2"
    by (rule flow_admissibility[OF hs0 hsteps])
  have htainted: "check_tainted ?s2 ''agent'' {''credentials''}"
    by (simp add: check_tainted_def exec_action_def add_object_def init_state_def w_vault_def
                  w_email_def ensure_pd_def badge_free_def live_caps_def List.map_filter_def
                  admits_def new_cap_def map_buffer_if_rw_def do_taint_def taint_cut_one_def
                  revoke_tree_def delete_caps_def delete_map_keys_def cleanup_one_def
                  monitor_pd_def numeral_eq_Suc)
  have hnocap: "check_no_caps ?s2 ''agent'' ''email''"
    by (simp add: check_no_caps_def exec_action_def add_object_def init_state_def w_vault_def
                  w_email_def ensure_pd_def badge_free_def live_caps_def List.map_filter_def
                  admits_def new_cap_def map_buffer_if_rw_def do_taint_def taint_cut_one_def
                  revoke_tree_def delete_caps_def delete_map_keys_def cleanup_one_def
                  monitor_pd_def numeral_eq_Suc)
  show ?thesis
    using hs0 hsteps hflow htainted hnocap by blast
qed

lemma taint_monotonic_nonvacuous:
  "\<exists>s0 s1 a.
     all_invariants s0 \<and>
     step s0 a s1 \<and>
     inv_taint_monotonic s0 s1 \<and>
     \<not> check_tainted s0 ''agent'' {''credentials''} \<and>
     check_tainted s1 ''agent'' {''credentials''}"
proof -
  let ?s_a = "the (add_object w_vault init_state)"
  let ?s0  = "ensure_pd ''agent'' ?s_a"
  have ha: "add_object w_vault init_state = Some ?s_a"
    by (simp add: add_object_def init_state_def w_vault_def)
  have hs0: "all_invariants ?s0"
    by (intro ensure_pd_all_invariants add_object_preserves_all_invariants[OF init_state_all_invariants ha])
  let ?a = "OpTaint monitor_pd ''agent'' {''credentials''}"
  let ?s1 = "snd (the (exec_action ?a ?s0))"
  have hstep: "step ?s0 ?a ?s1"
    unfolding step_def
    by (simp add: exec_action_def add_object_def init_state_def w_vault_def
                  ensure_pd_def do_taint_def taint_cut_one_def monitor_pd_def)
  have hmono: "inv_taint_monotonic ?s0 ?s1"
    by (rule taint_monotonic[OF hs0 hstep])
  have hbefore: "\<not> check_tainted ?s0 ''agent'' {''credentials''}"
    by (simp add: check_tainted_def add_object_def init_state_def w_vault_def
                  ensure_pd_def monitor_pd_def)
  have hafter: "check_tainted ?s1 ''agent'' {''credentials''}"
    by (simp add: check_tainted_def exec_action_def add_object_def init_state_def w_vault_def
                  ensure_pd_def do_taint_def taint_cut_one_def monitor_pd_def)
  show ?thesis
    using hs0 hstep hmono hbefore hafter by blast
qed

lemma revocation_cleanup_nonvacuous:
  "\<exists>s0 s1 cid.
     all_invariants s0 \<and>
     step s0 (OpRevoke monitor_pd cid) s1 \<and>
     cleanup_holds_after s0 (OpRevoke monitor_pd cid) s1 \<and>
     \<not> check_unmapped s0 ''agent'' ''shm'' \<and>
     check_unmapped s1 ''agent'' ''shm'' \<and>
     \<not> check_zeroed s0 ''shm'' \<and>
     check_zeroed s1 ''shm''"
proof -
  let ?s_a = "the (add_object w_shm init_state)"
  let ?s_g = "snd (the (exec_action (OpGrant monitor_pd ''agent'' ''shm'' {Read, Write}) ?s_a))"
  let ?s0  = "snd (the (exec_action (ActWrite ''agent'' 2 ''draft'') ?s_g))"
  let ?s1  = "snd (the (exec_action (OpRevoke monitor_pd 2) ?s0))"
  have ha: "add_object w_shm init_state = Some ?s_a"
    by (simp add: add_object_def init_state_def w_shm_def)
  have hs_a: "all_invariants ?s_a"
    by (rule add_object_preserves_all_invariants[OF init_state_all_invariants ha])
  have hg: "step ?s_a (OpGrant monitor_pd ''agent'' ''shm'' {Read, Write}) ?s_g"
    unfolding step_def
    by (simp add: exec_action_def add_object_def init_state_def w_shm_def
                  ensure_pd_def admits_def new_cap_def map_buffer_if_rw_def
                  do_taint_def monitor_pd_def)
  have hw: "step ?s_g (ActWrite ''agent'' 2 ''draft'') ?s0"
    unfolding step_def
    by (simp add: exec_action_def add_object_def init_state_def w_shm_def
                  ensure_pd_def admits_def new_cap_def map_buffer_if_rw_def
                  do_taint_def monitor_pd_def)
  have hs0: "all_invariants ?s0"
    by (rule step_preserves_all_invariants[OF step_preserves_all_invariants[OF hs_a hg] hw])
  have hrev: "step ?s0 (OpRevoke monitor_pd 2) ?s1"
    unfolding step_def
    by (simp add: exec_action_def add_object_def init_state_def w_shm_def
                  ensure_pd_def admits_def new_cap_def map_buffer_if_rw_def
                  do_taint_def revoke_tree_def delete_caps_def delete_map_keys_def
                  cleanup_one_def has_rw_cap_def live_caps_def List.map_filter_def
                  server_set_def monitor_pd_def numeral_eq_Suc)
  have hclean: "cleanup_holds_after ?s0 (OpRevoke monitor_pd 2) ?s1"
    by (rule revocation_cleanup[OF hs0 hrev])
  have hm0: "\<not> check_unmapped ?s0 ''agent'' ''shm''"
    by (simp add: check_unmapped_def exec_action_def add_object_def init_state_def w_shm_def
                  ensure_pd_def admits_def new_cap_def map_buffer_if_rw_def
                  do_taint_def monitor_pd_def)
  have hm1: "check_unmapped ?s1 ''agent'' ''shm''"
    by (simp add: check_unmapped_def exec_action_def add_object_def init_state_def w_shm_def
                  ensure_pd_def admits_def new_cap_def map_buffer_if_rw_def
                  do_taint_def revoke_tree_def delete_caps_def delete_map_keys_def
                  cleanup_one_def has_rw_cap_def live_caps_def List.map_filter_def
                  server_set_def monitor_pd_def numeral_eq_Suc)
  have hz0: "\<not> check_zeroed ?s0 ''shm''"
    by (simp add: check_zeroed_def exec_action_def add_object_def init_state_def w_shm_def
                  ensure_pd_def admits_def new_cap_def map_buffer_if_rw_def
                  do_taint_def monitor_pd_def)
  have hz1: "check_zeroed ?s1 ''shm''"
    by (simp add: check_zeroed_def exec_action_def add_object_def init_state_def w_shm_def
                  ensure_pd_def admits_def new_cap_def map_buffer_if_rw_def
                  do_taint_def revoke_tree_def delete_caps_def delete_map_keys_def
                  cleanup_one_def has_rw_cap_def live_caps_def List.map_filter_def
                  server_set_def monitor_pd_def numeral_eq_Suc)
  show ?thesis
    using hs0 hrev hclean hm0 hm1 hz0 hz1 by blast
qed

end
