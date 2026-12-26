(*
 * THM-01 to THM-07: the monitor's invariants hold in every state it can reach,
 * and every step cleans up after the rights it takes away.
 *)

theory Agentic_Preservation
  imports Agentic_Actions
begin

section \<open>Reachable states\<close>

text \<open>The static system description registers objects. Operations follow.\<close>

inductive booted :: "monitor_state \<Rightarrow> bool" where
  booted_init: "booted init_state"
| booted_add: "\<lbrakk> booted s; add_object ob s = Some s' \<rbrakk> \<Longrightarrow> booted s'"

definition reachable :: "monitor_state \<Rightarrow> bool" where
  "reachable s \<equiv> \<exists>b. booted b \<and> steps b s"

section \<open>Every step cleans up (I7)\<close>

lemma settled_taint: "core_inv s \<Longrightarrow> settled s (do_taint p l s)"
  using do_taint_facts(1)[OF core_base settled_refl[OF core_base]] by blast

lemma settled_self: "core_inv s \<Longrightarrow> settled s s"
  using settled_refl core_base by blast

lemma issue_keeps:
  "core_inv s \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow> m_caps (issue h x rs b pid s) cid = Some c"
  using cap_bound[OF core_wf, of s cid c]
  by (auto simp: issue_def new_cap_def map_buffer_if_rw_def use_slot_def Let_def split: option.split)

lemma new_cap_keeps:
  "core_inv s \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow> m_caps (snd (new_cap h x rs b pid s)) cid = Some c"
  using cap_bound[OF core_wf, of s cid c]
  by (auto simp: new_cap_def use_slot_def Let_def split: option.split)

lemma issue_object:
  assumes "m_objects s x = Some ob"
  shows "\<exists>ob'. m_objects (issue h x rs b pid s) x = Some ob' \<and> server_set ob' = server_set ob \<and>
    o_mapped ob' \<subseteq> insert h (o_mapped ob) \<and> o_contents ob' = o_contents ob \<and> o_kind ob' = o_kind ob"
  using assms by (auto simp: issue_def new_cap_def map_buffer_if_rw_def use_slot_def Let_def server_set_def
      split: option.split)

lemma grant_cleans:
  assumes core: "core_inv s" and st: "step s (OpGrant r h x rs) s'" and c: "m_caps s cid = Some c"
  shows "cleaned c s'"
  using st
proof (rule grant_form)
  fix ob orig pd s1
  assume h: "h \<noteq> monitor_pd" and ob: "m_objects s x = Some ob" and orig: "m_originals s x = Some orig"
    and call: "Call \<notin> rs"
    and s1: "s1 = (if o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob
      then change_client x h (ensure_pd h s) else ensure_pd h s)"
    and pd: "m_pds s1 h = Some pd"
    and s': "s' = s1 \<or> (Write \<in> rs \<longrightarrow> admits ob (p_taint pd)) \<and>
      (s' = issue h x rs None orig s1 \<or> s' = do_taint h (o_label ob) (issue h x rs None orig s1))"
  let ?e = "ensure_pd h s"
  have core1: "core_inv s1" unfolding s1 using grant_mid_core[OF core] .
  obtain t where t: "settled t s'" "t = s1 \<or> t = issue h x rs None orig s1"
    using s' settled_self settled_taint core1 grant_issue_core[OF core h ob orig call s1 pd] by metis
  have keep: "cleaned c s'" if "m_caps s1 cid = Some c"
    using t issue_keeps[OF core1 that] that settledD(5) by blast
  have cid: "c_id c = cid" using cap_id[OF core_wf[OF core] c] .
  show ?thesis
  proof (cases "m_caps s1 cid = Some c")
    case True
    then show ?thesis by (rule keep)
  next
    case False
    then have b: "o_kind ob = Buffer" and s1': "s1 = change_client x h ?e"
      using s1 c by (auto split: if_splits)
    have obe: "m_objects ?e x = Some ob" using ob by simp
    note ch = change_objects[OF ensure_pd_core[OF core] obe s1'] change_caps[OF ensure_pd_core[OF core] obe s1']
    have x: "c_obj c = x" "c_holder c \<notin> insert h (server_set ob)"
      using False c ch(2)[of cid] by (auto split: if_splits)
    let ?ob = "ob\<lparr>o_mapped := o_mapped ob \<inter> insert h (server_set ob), o_contents := ''''\<rparr>"
    have o1: "m_objects s1 x = Some ?ob" using ch(1) by simp
    have "\<exists>o2. m_objects t x = Some o2 \<and> server_set o2 = server_set ob \<and>
        o_mapped o2 \<subseteq> insert h (server_set ob) \<and> o_contents o2 = '''' \<and> o_kind o2 = Buffer"
      using t(2) issue_object[OF o1, of h rs None orig] o1 b by (auto simp: server_set_def)
    then obtain o2 where o2: "m_objects t x = Some o2" "server_set o2 = server_set ob"
      "o_mapped o2 \<subseteq> insert h (server_set ob)" "o_contents o2 = ''''" "o_kind o2 = Buffer" by blast
    obtain o3 where o3: "m_objects s' x = Some o3" "sim o2 o3" using objs_simE[OF settledD(2)[OF t(1)] o2(1)] .
    then have "o_kind o3 = Buffer" "c_holder c \<notin> o_mapped o3" "o_contents o3 = ''''"
      using o2 x(2) by (auto simp: sim_def)
    then show ?thesis using o3(1) x(1) by (simp add: cleaned_def)
  qed
qed

lemma reshape_keeps: "reshape s t \<Longrightarrow> m_caps t = m_caps s"
  by (auto simp: reshape_def)

lemma transfer_cleans:
  assumes core: "core_inv s" and st: "step s (ActTransfer h cid' via q) s'" and c: "m_caps s cid = Some c"
  shows "cleaned c s'"
  using st
proof (rule transfer_form)
  fix d ob pd s1
  assume f: "h \<noteq> monitor_pd" "q \<noteq> monitor_pd" "m_caps s cid' = Some d" "c_holder d = h"
    "m_objects s (c_obj d) = Some ob" and s1: "s1 = ensure_pd q s" and pd: "m_pds s1 q = Some pd"
    and s': "s' = s1 \<or> (Write \<in> c_rights d \<or> Call \<in> c_rights d \<longrightarrow> admits ob (p_taint pd)) \<and>
      buffer_open_to ob q (c_rights d) \<and>
      (s' = issue q (c_obj d) (c_rights d) (c_badge d) cid' s1 \<or>
       s' = do_taint q (o_label ob) (issue q (c_obj d) (c_rights d) (c_badge d) cid' s1))"
  have core1: "core_inv s1" unfolding s1 using ensure_pd_core[OF core] .
  have c1: "m_caps s1 cid = Some c" using c s1 by simp
  have "c_holder d \<noteq> monitor_pd" using f by simp
  then have "settled s1 s' \<or> settled (issue q (c_obj d) (c_rights d) (c_badge d) cid' s1) s'"
    using s' transfer_issue_core[OF core f(2,3) _ f(5) pd[unfolded s1]] settled_self settled_taint core1
    unfolding s1 by metis
  then show ?thesis using settledD(5) c1 issue_keeps[OF core1 c1] by blast
qed

lemma step_cleans:
  assumes core: "core_inv s" and st: "step s a s'" and c: "m_caps s cid = Some c"
  shows "cleaned c s'"
proof -
  have kept: ?thesis if "m_caps s' cid = Some c"
    using that cap_id[OF core_wf[OF core] c] by (auto intro: cleaned_kept)
  have re: ?thesis if "reshape s t" "settled t s'" for t
    using reshape_keeps[OF that(1)] settledD(5)[OF that(2)] c by simp
  show ?thesis
  proof (cases a)
    case (OpGrant r h x rs)
    then show ?thesis using grant_cleans core st c by blast
  next
    case (OpMint r h x rs b)
    show ?thesis
      using st[unfolded OpMint]
    proof (rule mint_form)
      fix ob orig pd s1
      assume f: "h \<noteq> monitor_pd" "m_objects s x = Some ob" "m_originals s x = Some orig" "o_kind ob = Tool"
        "badge_free s x b" "s1 = use_badge x b (ensure_pd h s)" "m_pds s1 h = Some pd"
        "s' = s1 \<or> (Write \<in> rs \<or> Call \<in> rs \<longrightarrow> admits ob (p_taint pd)) \<and>
          (s' = snd (new_cap h x rs (Some b) orig s1) \<or>
           s' = do_taint h (o_label ob) (snd (new_cap h x rs (Some b) orig s1)))"
      let ?n = "snd (new_cap h x rs (Some b) orig s1)"
      have core1: "core_inv s1" unfolding f(6) using mint_mid_core[OF core f(2)] .
      have c1: "m_caps s1 cid = Some c" using c f(6) by (simp add: use_badge_def split: option.split)
      have "o_kind ob \<noteq> Buffer" using f(4) by simp
      note issue = badge_issue_core(2)[OF core f(1,2) this f(3,5,6,7)]
      have "settled s1 s' \<or> settled ?n s'" using f(8) issue settled_self settled_taint core1 by metis
      then show ?thesis using settledD(5) c1 new_cap_keeps[OF core1 c1] by blast
    qed
  next
    case (OpNarrow r i rs)
    then show ?thesis using narrow_settled[OF core] st settledD(5) c by blast
  next
    case (OpRevoke r i)
    then show ?thesis using revoke_settled[OF core] st settledD(5) c by blast
  next
    case (OpTaint r h l)
    then show ?thesis using taint_form st settled_taint[OF core] settledD(5) c by blast
  next
    case (OpDeclassify r h x b)
    show ?thesis
      using st[unfolded OpDeclassify]
    proof (rule declassify_form)
      fix ob orig
      assume s': "s' = snd (new_cap h x {Call} (Some b) orig (use_badge x b (ensure_pd h s)))"
      have "cid < m_next_id s" using cap_bound[OF core_wf[OF core] c] .
      then show ?thesis using c s'
        by (intro kept) (auto simp: new_cap_def use_badge_def use_slot_def Let_def split: option.split)
    qed
  next
    case (ActRead h i)
    then show ?thesis using read_form st settled_taint[OF core] settledD(5) c by blast
  next
    case (ActWrite h i d)
    then show ?thesis using write_form st re settled_self reshape_core[OF core] by blast
  next
    case (ActCall h i d hold)
    then show ?thesis using call_form st re settled_self settled_taint reshape_core[OF core] by blast
  next
    case (ActSend h i d)
    then show ?thesis using send_form st re settled_self reshape_core[OF core] by blast
  next
    case (ActCopy h i rs)
    show ?thesis using st[unfolded ActCopy] by (rule copy_form) (rule kept, simp add: new_cap_keeps[OF core c])
  next
    case (ActTransfer h i via q)
    then show ?thesis using transfer_cleans core st c by blast
  next
    case (SrvProcess x)
    then show ?thesis using process_form st re settled_self reshape_core[OF core] by blast
  next
    case (SrvReply x)
    then obtain t l calls where t: "reshape s t" "s' = reply_taints l calls t" using reply_form st by blast
    have "core_inv t" using reshape_core[OF core t(1)] .
    then have "settled t s'"
      using reply_taints_settled[OF core_base settled_self core_flow] t(2) by blast
    then show ?thesis using re t(1) by blast
  qed
qed

lemma revoke_removes_tree:
  assumes core: "core_inv s" and st: "step s (OpRevoke r cid) s'" and d: "descends s c cid"
  shows "m_caps s' c = None"
  using st by (rule revoke_form) (use revoke_tree_eq[OF core_wf[OF core]] d in simp)

section \<open>Taints only grow (I6)\<close>

lemma grows_trans: "inv_taint_monotonic s t \<Longrightarrow> inv_taint_monotonic t u \<Longrightarrow> inv_taint_monotonic s u"
  unfolding inv_taint_monotonic_def by (meson subset_trans)

lemma grows_same: "m_pds t = m_pds s \<Longrightarrow> inv_taint_monotonic s t"
  by (simp add: inv_taint_monotonic_def)

lemma grows_ensure: "inv_taint_monotonic s (ensure_pd p s)"
  by (auto simp: inv_taint_monotonic_def ensure_pd_def split: option.split)

lemma grows_new_cap: "inv_taint_monotonic s (snd (new_cap h x rs b pid s))"
  by (auto simp: inv_taint_monotonic_def new_cap_def use_slot_def Let_def split: option.split)

lemma grows_issue: "inv_taint_monotonic s (issue h x rs b pid s)"
proof -
  have "m_pds (map_buffer_if_rw h x rs t) = m_pds t" for t
    by (simp add: map_buffer_if_rw_def split: option.split)
  then show ?thesis unfolding issue_def using grows_new_cap grows_same grows_trans by blast
qed

lemma grows_change: "inv_taint_monotonic s (change_client x h s)"
  by (rule grows_same) (simp add: change_client_def Let_def split: option.split)

lemma grows_badge: "inv_taint_monotonic s (use_badge x b s)"
  by (rule grows_same) (simp add: use_badge_def split: option.split)

lemma grows_taint: "inv_taint_monotonic s (do_taint p l s)"
proof -
  have cut: "m_pds (taint_cut_one q k i t) = m_pds t" for q k i t
    by (simp add: taint_cut_one_def cut_cap_def Let_def split: option.split)
  have loop: "m_pds (fold (taint_cut_one q k) is t) = m_pds t" for q k "is" t
    by (induction "is" arbitrary: t) (simp_all add: cut)
  have "inv_taint_monotonic (ensure_pd p s) (do_taint p l s)" if "p \<noteq> monitor_pd"
    using that by (auto simp: inv_taint_monotonic_def do_taint_def Let_def loop split: option.split)
  then show ?thesis
    using grows_trans[OF grows_ensure] by (cases "p = monitor_pd") (auto simp: do_taint_def intro: grows_same)
qed

lemma grows_reply: "inv_taint_monotonic s (reply_taints l calls s)"
proof (induction calls arbitrary: s)
  case (Cons a calls)
  obtain b p d where a: "a = (b, p, d)" by (cases a)
  let ?t = "if m_pds s p \<noteq> None then do_taint p l s else s"
  have "inv_taint_monotonic s ?t" using grows_taint grows_same[of s s] by simp
  then show ?case using grows_trans[OF _ Cons.IH[of ?t]] unfolding a by (simp add: reply_taints_def)
qed (simp add: reply_taints_def grows_same)

lemma grows_reshape: "reshape s t \<Longrightarrow> inv_taint_monotonic s t"
  by (rule grows_same) (auto simp: reshape_def)

lemma step_grows_taint:
  assumes st: "step s a s'"
  shows "inv_taint_monotonic s s'"
proof (cases a)
  case (OpGrant r h x rs)
  show ?thesis using st[unfolded OpGrant]
    by (rule grant_form)
      (metis grows_trans grows_ensure grows_change grows_issue grows_taint)
next
  case (OpMint r h x rs b)
  show ?thesis using st[unfolded OpMint]
    by (rule mint_form) (metis grows_trans grows_ensure grows_badge grows_new_cap grows_taint)
next
  case (OpNarrow r i rs)
  show ?thesis using st[unfolded OpNarrow] by (rule narrow_form) (simp add: grows_same narrow_cap_pds)
next
  case (OpRevoke r i)
  show ?thesis using st[unfolded OpRevoke] by (rule revoke_form) (simp add: grows_same revoke_tree_pds)
next
  case (OpDeclassify r h x b)
  show ?thesis using st[unfolded OpDeclassify]
    by (rule declassify_form) (metis grows_trans grows_ensure grows_badge grows_new_cap)
next
  case (ActCopy h i rs)
  show ?thesis using st[unfolded ActCopy] by (rule copy_form) (simp add: grows_new_cap)
next
  case (ActTransfer h i via q)
  show ?thesis using st[unfolded ActTransfer]
    by (rule transfer_form) (metis grows_trans grows_ensure grows_issue grows_taint)
next
  case (OpTaint r h l)
  show ?thesis using taint_form[OF st[unfolded OpTaint]] grows_taint by simp
next
  case (ActRead h i)
  show ?thesis using read_form[OF st[unfolded ActRead]] grows_taint by auto
next
  case (ActWrite h i d)
  show ?thesis using write_form[OF st[unfolded ActWrite]] by (rule grows_reshape)
next
  case (ActCall h i d hold)
  show ?thesis using call_form[OF st[unfolded ActCall]] grows_reshape grows_trans[OF _ grows_taint] by blast
next
  case (ActSend h i d)
  show ?thesis using send_form[OF st[unfolded ActSend]] by (rule grows_reshape)
next
  case (SrvProcess x)
  show ?thesis using process_form[OF st[unfolded SrvProcess]] by (rule grows_reshape)
next
  case (SrvReply x)
  show ?thesis using reply_form[OF st[unfolded SrvReply]] grows_reshape grows_trans[OF _ grows_reply] by blast
qed

section \<open>The initial states\<close>

lemma booted_core_init: "core_inv init_state"
  by (simp add: core_inv_def base_inv_def init_state_def wf_state_def inv_cdt_revocable_def
      inv_badge_unique_def inv_rights_derived_def inv_buffer_mapped_def inv_holder_mapped_def
      inv_single_client_def inv_flow_admissible_def)

section \<open>Registering objects\<close>

context
  fixes s t :: monitor_state and oid ob m c
  assumes core: "core_inv s" and new: "m_objects s oid = None"
    and name: "o_name ob = oid" and clear: "o_kind ob = Sanitiser \<longrightarrow> o_clearance ob = None"
    and server: "\<And>srv. o_server ob = Some srv \<Longrightarrow> m_pds s srv \<noteq> None"
    and mapped: "o_mapped ob \<subseteq> server_set ob"
    and m: "m_pds s monitor_pd = Some m"
    and c: "c = \<lparr>c_id = m_next_id s, c_slot = Suc (p_slots m), c_holder = monitor_pd, c_obj = oid,
      c_rights = all_rights, c_issued = all_rights, c_badge = None, c_parent = None\<rparr>"
    and t: "m_caps t = (m_caps s)(m_next_id s \<mapsto> c)" "m_objects t = (m_objects s)(oid \<mapsto> ob)"
      "m_originals t = (m_originals s)(oid \<mapsto> m_next_id s)" "m_next_id t = Suc (m_next_id s)"
      "m_pds t = (m_pds s)(monitor_pd \<mapsto> m\<lparr>p_slots := Suc (p_slots m)\<rparr>)"
begin

private abbreviation "n \<equiv> m_next_id s"

lemma add_old:
  assumes "m_caps s cid = Some d"
  shows "cid \<noteq> n" "m_caps t cid = Some d" "c_obj d \<noteq> oid"
proof -
  show n: "cid \<noteq> n" using cap_bound[OF core_wf[OF core] assms] by simp
  then show "m_caps t cid = Some d" using assms t(1) by simp
  obtain o1 where "m_objects s (c_obj d) = Some o1" using cap_object[OF core_wf[OF core] assms] .
  then show "c_obj d \<noteq> oid" using new by auto
qed

lemma add_cap:
  assumes "m_caps t cid = Some d"
  shows "cid = n \<and> d = c \<or> cid \<noteq> n \<and> m_caps s cid = Some d"
  using assms t(1) by (cases "cid = n") simp_all

lemma add_c: "c_id c = n" "c_slot c = Suc (p_slots m)" "c_holder c = monitor_pd" "c_obj c = oid"
  "c_rights c = all_rights" "c_issued c = all_rights" "c_badge c = None" "c_parent c = None"
  using c by simp_all

lemma add_slots:
  "next_slot t q = (if q = monitor_pd then Suc (Suc (p_slots m)) else next_slot s q)"
  "next_slot s monitor_pd = Suc (p_slots m)"
  using t(5) m by (simp_all add: next_slot_def)

lemma add_wf_cap:
  assumes d: "m_caps t cid = Some d"
  shows "wf_cap t cid d"
  using add_cap[OF d]
proof (elim disjE conjE)
  assume e: "cid = n" "d = c"
  have "cid' = n" if d': "m_caps t cid' = Some d'" "c_holder d' = monitor_pd" "c_slot d' = Suc (p_slots m)" for cid' d'
  proof (rule ccontr)
    assume "cid' \<noteq> n"
    then have "m_caps s cid' = Some d'" using add_cap[OF d'(1)] by blast
    then have "c_slot d' < next_slot s (c_holder d')"
      using wf_capD[OF core_wf[OF core]] unfolding wf_cap_def by blast
    then show False using d'(2,3) add_slots(2) by simp
  qed
  moreover have "m_pds t monitor_pd \<noteq> None" "m_objects t oid = Some ob" "next_slot t monitor_pd = Suc (Suc (p_slots m))"
    using t(2,5) add_slots(1) by simp_all
  ultimately show ?thesis unfolding wf_cap_def e add_c t(4) by simp
next
  assume n: "cid \<noteq> n" and d: "m_caps s cid = Some d"
  have w: "wf_cap s cid d" using wf_capD[OF core_wf[OF core] d] .
  have slot: "c_slot d < next_slot s (c_holder d)" using w by (simp add: wf_cap_def)
  have "cid' = cid" if d': "m_caps t cid' = Some d'" "c_holder d' = c_holder d" "c_slot d' = c_slot d" for cid' d'
    using add_cap[OF d'(1)]
  proof (elim disjE conjE)
    assume "d' = c"
    then have "c_holder d = monitor_pd" "c_slot d = Suc (p_slots m)" using d'(2,3) add_c(2,3) by simp_all
    then show ?thesis using slot add_slots(2) by simp
  next
    assume "m_caps s cid' = Some d'"
    then show ?thesis using w d'(2,3) unfolding wf_cap_def by blast
  qed
  moreover have "m_objects t (c_obj d) = m_objects s (c_obj d)" using add_old(3)[OF d] t(2) by simp
  moreover have "c_slot d < next_slot t (c_holder d)" using slot add_slots by (cases "c_holder d = monitor_pd") simp_all
  moreover have "m_pds t (c_holder d) \<noteq> None" using w t(5) unfolding wf_cap_def by simp
  moreover have "\<exists>q. m_caps t pid = Some q \<and> c_obj q = c_obj d \<and>
      (c_holder q \<noteq> monitor_pd \<longrightarrow> c_badge d = c_badge q)" if par: "c_parent d = Some pid" for pid
  proof -
    obtain q where "m_caps s pid = Some q" "c_obj q = c_obj d" "c_holder q \<noteq> monitor_pd \<longrightarrow> c_badge d = c_badge q"
      using cap_parent[OF core_wf[OF core] d par] .
    then show ?thesis using add_old(2) by blast
  qed
  ultimately show ?thesis using w unfolding wf_cap_def t(4) by simp
qed

lemma add_wf: "wf_state t"
proof -
  note wf = core_wf[OF core]
  have "wf_obj t y o1" if o1: "m_objects t y = Some o1" for y o1
  proof (cases "y = oid")
    case True
    then have "o1 = ob" using o1 t(2) by simp
    moreover have "is_original oid c" using add_c by (simp add: is_original_def)
    moreover have "m_pds t srv \<noteq> None" if "o_server ob = Some srv" for srv using server[OF that] t(5) by simp
    ultimately show ?thesis using True name clear t(1,3) by (simp add: wf_obj_def)
  next
    case False
    then have o: "m_objects s y = Some o1" using o1 t(2) by simp
    have w: "wf_obj s y o1" using wf_objD[OF wf o] .
    then obtain orig oc where "m_originals s y = Some orig" "m_caps s orig = Some oc" "is_original y oc"
      unfolding wf_obj_def by blast
    then have "\<exists>orig oc. m_originals t y = Some orig \<and> m_caps t orig = Some oc \<and> is_original y oc"
      using add_old(2) False t(3) by simp
    moreover have "m_pds t srv \<noteq> None" if "o_server o1 = Some srv" for srv using w that t(5) by (simp add: wf_obj_def)
    ultimately show ?thesis using w by (simp add: wf_obj_def)
  qed
  moreover have "p_name p = pn \<and> p_running p" if "m_pds t pn = Some p" for pn p
    using that wf m t(5) unfolding wf_state_parts by (cases "pn = monitor_pd") auto
  moreover have "m_objects t y \<noteq> None" if "m_originals t y = Some orig" for y orig
    using that wf t(2,3) unfolding wf_state_parts by (cases "y = oid") auto
  ultimately show ?thesis using add_wf_cap t(4,5) unfolding wf_state_parts by simp
qed

lemma add_rw:
  "has_rw_cap t q y \<longleftrightarrow> has_rw_cap s q y \<or> q = monitor_pd \<and> y = oid"
proof -
  have bs: "bounded s" "bounded t" using wf_bounded core_wf[OF core] add_wf by blast+
  have "(\<exists>cid d. m_caps t cid = Some d \<and> P d) \<longleftrightarrow> (\<exists>cid d. m_caps s cid = Some d \<and> P d) \<or> P c" for P
    using add_old(2) add_cap t(1) by (metis fun_upd_same)
  from this[of "\<lambda>d. c_holder d = q \<and> c_obj d = y \<and> (Read \<in> c_rights d \<or> Write \<in> c_rights d)"]
  show ?thesis unfolding has_rw_cap_iff[OF bs(1)] has_rw_cap_iff[OF bs(2)] add_c by auto
qed

lemma add_no_rw: "\<not> has_rw_cap s q oid"
  using has_rw_cap_iff[OF wf_bounded[OF core_wf[OF core]]] add_old(3) by blast

lemma add_core: "core_inv t"
proof -
  note inv = base_invD[OF core_base[OF core]]
  have desc: "descends s a b \<Longrightarrow> descends t a b" for a b
    using descends_mono[of s t] add_old(2) by blast
  have orig: "m_originals t (c_obj d) = m_originals s (c_obj d)" if "m_caps s cid = Some d" for cid d
    using add_old(3)[OF that] t(3) by simp
  have "inv_cdt_revocable t"
    unfolding inv_cdt_revocable_def
  proof (intro allI impI, elim conjE)
    fix cid d assume d: "m_caps t cid = Some d" "c_holder d \<noteq> monitor_pd"
    then have d': "m_caps s cid = Some d" using add_cap[OF d(1)] add_c(3) by blast
    then obtain og where "m_originals s (c_obj d) = Some og" "descends s cid og"
      using inv(2) d(2) unfolding inv_cdt_revocable_def by blast
    then show "\<exists>og. m_originals t (c_obj d) = Some og \<and> descends t cid og" using desc orig[OF d'] by auto
  qed
  moreover have "inv_badge_unique t"
    unfolding inv_badge_unique_def
  proof (intro allI impI, elim conjE)
    fix i c1 j c2 b
    assume a: "m_caps t i = Some c1" "m_caps t j = Some c2" "c_obj c1 = c_obj c2" "c_badge c1 = Some b" "c_badge c2 = Some b"
    then have c': "m_caps s i = Some c1" "m_caps s j = Some c2" using add_cap[OF a(1)] add_cap[OF a(2)] add_c(7) by auto
    then have "i = j \<or> same_subtree s (c_obj c1) i j" using inv(3) a(3-5) unfolding inv_badge_unique_def by blast
    then show "i = j \<or> same_subtree t (c_obj c1) i j"
      unfolding same_subtree_def orig[OF c'(1)] using desc add_old(2) by blast
  qed
  moreover have "inv_rights_derived t"
  proof (rule inv_rights_derivedI)
    fix cid d pid q
    assume d: "m_caps t cid = Some d" "c_parent d = Some pid" "m_caps t pid = Some q"
    then have d': "m_caps s cid = Some d" using add_cap[OF d(1)] add_c(8) by auto
    obtain q' where q': "m_caps s pid = Some q'" using cap_parent[OF core_wf[OF core] d' d(2)] .
    then have "q' = q" using add_old(2) d(3) by simp
    then show "c_issued d \<subseteq> c_issued q" using inv(4) d' d(2) q' unfolding inv_rights_derived_def by blast
  next
    fix cid d assume d: "m_caps t cid = Some d"
    show "c_rights d \<subseteq> c_issued d"
      using add_cap[OF d]
    proof (elim disjE conjE)
      assume "d = c"
      then show ?thesis using add_c(5,6) by simp
    next
      assume "m_caps s cid = Some d"
      then show ?thesis using inv(4) unfolding inv_rights_derived_def by blast
    qed
  qed
  moreover have "inv_buffer_mapped t"
    unfolding inv_buffer_mapped_def add_rw
  proof (intro allI impI, elim conjE)
    fix y o1 p assume a: "m_objects t y = Some o1" "o_kind o1 = Buffer" "p \<in> o_mapped o1" "p \<noteq> monitor_pd" "p \<notin> server_set o1"
    then have "y \<noteq> oid" using mapped t(2) by auto
    then show "has_rw_cap s p y \<or> p = monitor_pd \<and> y = oid"
      using inv(5) a t(2) unfolding inv_buffer_mapped_def by simp
  qed
  moreover have "inv_holder_mapped t"
    unfolding inv_holder_mapped_def add_rw
  proof (intro allI impI, elim conjE)
    fix y o1 p assume a: "m_objects t y = Some o1" "o_kind o1 = Buffer" "has_rw_cap s p y \<or> p = monitor_pd \<and> y = oid" "p \<noteq> monitor_pd"
    then have "y \<noteq> oid" using add_no_rw by blast
    then show "p \<in> o_mapped o1" using inv(6) a t(2) unfolding inv_holder_mapped_def by simp
  qed
  moreover have "inv_single_client t"
    unfolding inv_single_client_def
  proof (intro allI impI, elim conjE)
    fix y o1 p q assume a: "m_objects t y = Some o1" "o_kind o1 = Buffer" "{p, q} \<subseteq> o_mapped o1 - server_set o1"
    then have "y \<noteq> oid" using mapped t(2) by auto
    then have "m_objects s y = Some o1" using a(1) t(2) by simp
    then show "p = q" using inv(7) a(2,3) unfolding inv_single_client_def by blast
  qed
  moreover have "inv_flow_admissible t"
    unfolding inv_flow_admissible_def
  proof (intro allI impI, elim conjE)
    fix cid d o1 p
    assume a: "m_caps t cid = Some d" "c_holder d \<noteq> monitor_pd" "m_objects t (c_obj d) = Some o1"
      "m_pds t (c_holder d) = Some p" "Write \<in> c_rights d \<or> Call \<in> c_rights d"
    then have d: "m_caps s cid = Some d" using add_cap[OF a(1)] add_c(3) by blast
    then have "m_objects s (c_obj d) = Some o1" "m_pds s (c_holder d) = Some p"
      using a(2,3,4) add_old(3)[OF d] t(2,5) by simp_all
    then show "admits o1 (p_taint p)"
      using core_flow[OF core] d a(2,5) unfolding inv_flow_admissible_def by blast
  qed
  ultimately show ?thesis using add_wf by (simp add: core_inv_def base_inv_def)
qed

end

lemma booted_core_add:
  assumes core: "core_inv s" and add: "add_object ob s = Some s'"
  shows "core_inv s'"
proof -
  let ?s1 = "case o_server ob of Some srv \<Rightarrow> ensure_pd srv s | None \<Rightarrow> s"
  have core1: "core_inv ?s1" using core ensure_pd_core by (simp split: option.split)
  have same: "m_objects ?s1 = m_objects s" by (simp split: option.split)
  have new: "m_objects s (o_name ob) = None" using add by (auto simp: add_object_def Let_def split: if_splits)
  obtain m where m: "m_pds ?s1 monitor_pd = Some m" using core_wf[OF core1] unfolding wf_state_def by blast
  have srv: "m_pds ?s1 srv \<noteq> None" if "o_server ob = Some srv" for srv
    using that ensure_pd_live[of srv s] by simp
  show ?thesis
    by (rule add_core[OF core1 _ _ _ _ _ m refl, where oid = "o_name ob"
          and ob = "the (m_objects s' (o_name ob))"])
      (use add new srv m same in \<open>auto simp: add_object_def Let_def use_slot_def next_slot_def server_set_def
        split: option.splits if_splits\<close>)
qed

section \<open>Derived: the invariant holds in every reachable state\<close>

lemma booted_core: "booted s \<Longrightarrow> core_inv s"
  by (induction rule: booted.induct) (auto intro: booted_core_init booted_core_add)

lemma step_core:
  assumes "core_inv s" "step s a s'"
  shows "core_inv s'"
  using assms
  by (cases a)
    (auto intro: grant_core mint_core narrow_core revoke_core taint_core declassify_core
      read_core write_core call_core send_core copy_core transfer_core process_core reply_core)

lemma steps_core: "steps s s' \<Longrightarrow> core_inv s \<Longrightarrow> core_inv s'"
  by (induction rule: rtranclp_induct) (auto intro: step_core)

lemma reachable_core: "reachable s \<Longrightarrow> core_inv s"
  unfolding reachable_def using booted_core steps_core by blast

lemma reachable_steps: "reachable s \<Longrightarrow> steps s s' \<Longrightarrow> reachable s'"
  unfolding reachable_def by (blast intro: rtranclp_trans)

section \<open>THM-01 to THM-07\<close>

definition uses :: "action \<Rightarrow> (pd_id \<times> cap_id) set" where
  "uses a \<equiv> case a of
      ActRead h c \<Rightarrow> {(h, c)} | ActWrite h c _ \<Rightarrow> {(h, c)} | ActCall h c _ _ \<Rightarrow> {(h, c)}
    | ActSend h c _ \<Rightarrow> {(h, c)} | ActCopy h c _ \<Rightarrow> {(h, c)}
    | ActTransfer h c via _ \<Rightarrow> {(h, c), (h, via)} | _ \<Rightarrow> {}"

theorem cspace_confinement:
  assumes "step s a s'" "(h, cid) \<in> uses a"
  shows "\<exists>c. m_caps s cid = Some c \<and> c_holder c = h"
  using assms unfolding step_def uses_def exec_action_def
  by (cases a) (auto split: if_splits option.splits)

theorem cdt_revocability:
  assumes "reachable s"
  shows "inv_cdt_revocable s"
  using reachable_core[OF assms] unfolding core_inv_def base_inv_def by blast

theorem badge_uniqueness:
  assumes "reachable s"
  shows "inv_badge_unique s"
  using reachable_core[OF assms] unfolding core_inv_def base_inv_def by blast

theorem rights_monotonic:
  assumes "reachable s"
  shows "inv_rights_derived s"
  using reachable_core[OF assms] unfolding core_inv_def base_inv_def by blast

theorem flow_admissibility:
  assumes "reachable s"
  shows "inv_flow_admissible s"
  using reachable_core[OF assms] unfolding core_inv_def by blast

theorem taint_monotonic:
  assumes "steps s s'"
  shows "inv_taint_monotonic s s'"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by (simp add: inv_taint_monotonic_def)
next
  case (step y z)
  from step.hyps(2) have "inv_taint_monotonic y z" using step_grows_taint by blast
  with step.IH show ?case by (rule grows_trans)
qed

text \<open>The capabilities that a revocation removes: the one named, and all that derive from it.\<close>

definition revoked :: "monitor_state \<Rightarrow> action \<Rightarrow> cap_id set" where
  "revoked s a \<equiv> case a of OpRevoke r cid \<Rightarrow> {d. descends s d cid} | _ \<Rightarrow> {}"

theorem revocation_cleanup:
  assumes "reachable s" "step s a s'" "m_caps s cid = Some c"
  shows "cleaned c s'" and "revoked s a \<inter> dom (m_caps s') = {}"
proof -
  note core = reachable_core[OF assms(1)]
  show "cleaned c s'" by (rule step_cleans[OF core assms(2,3)])
  show "revoked s a \<inter> dom (m_caps s') = {}"
    using revoke_removes_tree[OF core] assms(2) unfolding revoked_def
    by (cases a) auto
qed

section \<open>Non-vacuity witnesses\<close>

text \<open>
  One run serves all three. A domain gets a tool capability, queues a message, is
  tainted but keeps the capability because the tool admits every label, and then
  has it revoked.
\<close>

definition a_store :: obj_state where
  "a_store \<equiv> \<lparr>o_name = ''store'', o_kind = Store, o_label = {}, o_clearance = None,
    o_external = False, o_contents = '''', o_response = '''', o_server = None, o_sink = None,
    o_filter = \<lambda>_. True, o_mapped = {}, o_badges = {}, o_queue = [], o_inflight = [], o_received = []\<rparr>"

lemma steps_exec: "exec_action a s = Some (v, s') \<Longrightarrow> steps s' t \<Longrightarrow> steps s t"
  by (rule converse_rtranclp_into_rtranclp) (auto simp: step_def)

lemma reachable_exec: "reachable s \<Longrightarrow> exec_action a s = Some (v, s') \<Longrightarrow> reachable s'"
  using reachable_steps steps_exec by blast

definition a_tool :: obj_state where
  "a_tool \<equiv> a_store\<lparr>o_name := ''tool'', o_kind := Tool\<rparr>"

definition n0 :: monitor_state where "n0 \<equiv> the (add_object a_tool init_state)"


definition n_tool :: "(badge \<times> pd_id \<times> string) list \<Rightarrow> obj_state" where
  "n_tool q \<equiv> a_tool\<lparr>o_queue := q, o_badges := {7}\<rparr>"

definition n_caps :: "cap_id \<rightharpoonup> cap" where
  "n_caps \<equiv> [1 \<mapsto> \<lparr>c_id = 1, c_slot = 1, c_holder = monitor_pd, c_obj = ''tool'', c_rights = UNIV, c_issued = UNIV, c_badge = None, c_parent = None\<rparr>]"

definition n_cap :: cap where
  "n_cap \<equiv> \<lparr>c_id = 2, c_slot = 1, c_holder = ''p'', c_obj = ''tool'', c_rights = {Write}, c_issued = {Write}, c_badge = Some 7, c_parent = Some 1\<rparr>"

definition n_state :: "(badge \<times> pd_id \<times> string) list \<Rightarrow> label \<Rightarrow> monitor_state" where
  "n_state q l \<equiv> \<lparr>m_objects = [''tool'' \<mapsto> n_tool q],
    m_pds = [monitor_pd \<mapsto> \<lparr>p_name = monitor_pd, p_taint = {}, p_running = True, p_slots = 1\<rparr>,
             ''p'' \<mapsto> \<lparr>p_name = ''p'', p_taint = l, p_running = True, p_slots = 1\<rparr>],
    m_caps = n_caps(2 \<mapsto> n_cap), m_originals = [''tool'' \<mapsto> 1], m_next_id = 3\<rparr>"

lemmas n_defs = n_state_def n_tool_def n_caps_def n_cap_def a_tool_def a_store_def monitor_pd_def

lemma n0_reachable: "reachable n0"
proof -
  have "add_object a_tool init_state = Some n0"
    by (simp add: n0_def add_object_def a_tool_def a_store_def init_state_def Let_def)
  then show ?thesis unfolding reachable_def by (auto intro: booted_add[OF booted_init])
qed

lemmas slot_defs = next_slot_def use_slot_def

lemma n1: "exec_action (OpMint monitor_pd ''p'' ''tool'' {Write} 7) n0 = Some (RetCap 2, n_state [] {})"
  by (simp add: n0_def add_object_def init_state_def exec_action_def ensure_pd_def new_cap_def slot_defs
      badge_free_def use_badge_def admits_def eff_clearance_def Let_def n_defs map_filter_simps
      upt_rec numeral_2_eq_2 numeral_3_eq_3)

lemma n2: "exec_action (ActSend ''p'' 2 ''hello'') (n_state [] {}) = Some (RetUnit, n_state [(7, ''p'', ''hello'')] {})"
  by (simp add: exec_action_def admits_def eff_clearance_def n_defs)

lemma n3: "exec_action (OpTaint monitor_pd ''p'' {''a''}) (n_state q {}) = Some (RetLabel {''a''}, n_state q {''a''})"
  by (simp add: exec_action_def do_taint_def ensure_pd_def taint_cut_one_def admits_def
      eff_clearance_def Let_def n_defs upt_rec fun_eq_iff)

lemma n_reachable: "reachable (n_state [(7, ''p'', ''hello'')] {})"
  using reachable_exec[OF reachable_exec[OF n0_reachable n1] n2] .

lemma n_reachable_tainted: "reachable (n_state [(7, ''p'', ''hello'')] {''a''})"
  using reachable_exec[OF n_reachable n3] .

lemma n_look: "m_caps (n_state q l) 2 = Some n_cap" "m_objects (n_state q l) ''tool'' = Some (n_tool q)"
  "m_pds (n_state q l) ''p'' = Some \<lparr>p_name = ''p'', p_taint = l, p_running = True, p_slots = 1\<rparr>"
  by (simp_all add: n_defs)

lemma flow_admissibility_nonvacuous:
  "\<exists>s cid c ob pd. reachable s \<and> m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
     m_objects s (c_obj c) = Some ob \<and> m_pds s (c_holder c) = Some pd \<and>
     (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and> p_taint pd \<noteq> {}"
  using n_reachable_tainted
  by (intro exI[of _ "n_state [(7, ''p'', ''hello'')] {''a''}"] exI[of _ 2] exI[of _ n_cap]
      exI[of _ "n_tool [(7, ''p'', ''hello'')]"]
      exI[of _ "\<lparr>p_name = ''p'', p_taint = {''a''}, p_running = True, p_slots = 1\<rparr>"])
    (simp add: n_defs)

lemma taint_monotonic_nonvacuous:
  "\<exists>s s' p pd pd'. reachable s \<and> steps s s' \<and> m_pds s p = Some pd \<and> m_pds s' p = Some pd' \<and>
     p_taint pd \<subset> p_taint pd'"
  by (intro exI conjI, rule n_reachable, rule steps_exec[OF n3 rtranclp.rtrancl_refl],
      rule n_look(3), rule n_look(3)) auto

lemma revocation_cleanup_nonvacuous:
  "\<exists>s s' a cid c ob. reachable s \<and> step s a s' \<and> m_caps s cid = Some c \<and>
     m_objects s (c_obj c) = Some ob \<and> o_queue ob \<noteq> [] \<and> Write \<in> lost c s'"
proof -
  let ?s = "n_state [(7, ''p'', ''hello'')] {''a''}"
  have exec: "exec_action (OpRevoke monitor_pd 2) ?s = Some (RetUnit, revoke_tree 2 ?s)"
    by (simp add: exec_action_def n_defs)
  then have "step ?s (OpRevoke monitor_pd 2) (revoke_tree 2 ?s)"
    unfolding step_def by blast
  moreover have "descends ?s 2 2" using n_look(1) by (rule descends_refl)
  ultimately have "m_caps (revoke_tree 2 ?s) 2 = None"
    using revoke_removes_tree reachable_core[OF n_reachable_tainted] by blast
  then have "Write \<in> lost n_cap (revoke_tree 2 ?s)"
    by (simp add: lost_def n_cap_def)
  then show ?thesis
    using n_reachable_tainted \<open>step ?s _ _\<close> n_look(1)
    by (intro exI[of _ ?s] exI[of _ "revoke_tree 2 ?s"] exI[of _ "OpRevoke monitor_pd 2"]
        exI[of _ 2] exI[of _ n_cap] exI[of _ "n_tool [(7, ''p'', ''hello'')]"])
      (simp add: n_defs)
qed

end
