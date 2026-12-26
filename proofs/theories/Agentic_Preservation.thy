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
  assumes core: "core_inv s" and st: "raw_step s (OpGrant r h x rs) s'" and c: "m_caps s cid = Some c"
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
  assumes core: "core_inv s" and st: "raw_step s (ActTransfer h cid' via q) s'" and c: "m_caps s cid = Some c"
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

lemma raw_cleans:
  assumes core: "core_inv s" and st: "raw_step s a s'" and c: "m_caps s cid = Some c"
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
  assumes core: "core_inv s" and st: "raw_step s (OpRevoke r cid) s'" and d: "descends s c cid"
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
  have "inv_taint_monotonic (ensure_pd p s) (do_taint p l s)" if "p \<noteq> monitor_pd"
    using that by (auto simp: inv_taint_monotonic_def do_taint_def Let_def taint_cuts_pds split: option.split)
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

lemma raw_grows_taint:
  assumes st: "raw_step s a s'"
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

section \<open>Losing a buffer cuts off its server\<close>

lemma lost_buffer_none: "(\<And>pd srv. \<not> lost_buffer s t pd srv) \<Longrightarrow> leave_servers s t = t"
proof -
  assume none: "\<And>pd srv. \<not> lost_buffer s t pd srv"
  then have c: "\<not> cut_off s t c" for c by (simp add: cut_off_def split: option.split)
  show ?thesis by (simp add: leave_servers_def map_caps_def c option.map_ident)
qed

lemma leave_same_caps:
  assumes "m_caps t = m_caps s" "m_next_id t = m_next_id s"
  shows "leave_servers s t = t"
proof (rule lost_buffer_none)
  have "live_caps t = live_caps s" using assms by (simp add: live_caps_def)
  then show "\<not> lost_buffer s t pd srv" for pd srv by (auto simp: lost_buffer_def has_rw_cap_def)
qed

lemma leave_no_buffers:
  assumes "\<And>x ob. m_objects s x = Some ob \<Longrightarrow> o_kind ob \<noteq> Buffer \<or> o_server ob = None"
  shows "leave_servers s t = t"
proof (rule lost_buffer_none)
  show "\<not> lost_buffer s t pd srv" for pd srv
  proof
    assume "lost_buffer s t pd srv"
    then obtain c :: cap where c: "case m_objects s (c_obj c) of None \<Rightarrow> False
        | Some obj \<Rightarrow> o_kind obj = Buffer \<and> o_server obj = Some srv"
      unfolding lost_buffer_def by (elim conjE bexE) (rule that; assumption)
    then obtain ob where "m_objects s (c_obj c) = Some ob" by (cases "m_objects s (c_obj c)") auto
    then show False using c assms[of "c_obj c" ob] by simp
  qed
qed

definition cut_client :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> cap \<Rightarrow> cap" where
  "cut_client s t c \<equiv> if cut_off s t c then c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr> else c"

definition cut_losses :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> (cap \<times> right set) list" where
  "cut_losses s t \<equiv> map (\<lambda>c. (c, c_rights c \<inter> {Write, Call})) (filter (cut_off s t) (live_caps t))"

lemma cut_client_fields [simp]:
  "c_id (cut_client s t c) = c_id c" "c_slot (cut_client s t c) = c_slot c" "c_holder (cut_client s t c) = c_holder c"
  "c_obj (cut_client s t c) = c_obj c" "c_issued (cut_client s t c) = c_issued c" "c_badge (cut_client s t c) = c_badge c"
  "c_parent (cut_client s t c) = c_parent c"
  by (simp_all add: cut_client_def)

lemma cut_client_rights: "c_rights (cut_client s t c) \<subseteq> c_rights c"
  by (auto simp: cut_client_def)

lemma cut_off_holder: "cut_off s t c \<Longrightarrow> c_holder c \<noteq> monitor_pd"
  by (auto simp: cut_off_def lost_buffer_def split: option.splits)

lemma leave_eq:
  "leave_servers s t = cleanups (cut_losses s t) (t\<lparr>m_caps := \<lambda>cid. map_option (cut_client s t) (m_caps t cid)\<rparr>)"
  unfolding leave_servers_def map_caps_def cleanups_def cut_losses_def cut_client_def[abs_def] Let_def fold_map
  by (simp add: comp_def)

lemma leave_caps: "m_caps (leave_servers s t) cid = map_option (cut_client s t) (m_caps t cid)"
  by (simp add: leave_eq)

lemma leave_fields:
  "m_pds (leave_servers s t) = m_pds t" "m_next_id (leave_servers s t) = m_next_id t"
  "m_originals (leave_servers s t) = m_originals t"
  by (simp_all add: leave_eq)

lemma leave_loss:
  assumes t: "base_inv t"
  shows "loss t (\<lambda>cid. map_option (cut_client s t) (m_caps t cid)) (cut_losses s t)"
  unfolding loss_def
proof (intro conjI allI impI)
  let ?K = "\<lambda>cid. map_option (cut_client s t) (m_caps t cid)"
  show "caps_fewer t (t\<lparr>m_caps := ?K\<rparr>)"
    using cut_client_rights by (auto simp: caps_fewer_def fewer_def)
  show "inv_rights_derived (t\<lparr>m_caps := ?K\<rparr>)"
    using base_invD(4)[OF t] cut_client_rights unfolding inv_rights_derived_def by fastforce
  show "?K pid \<noteq> None" if c: "?K cid = Some c \<and> c_parent c = Some pid" for cid c pid
  proof -
    obtain d where "m_caps t cid = Some d" "c_parent d = Some pid" using c by auto
    then show ?thesis using cap_parent[OF base_invD(1)[OF t], of cid d pid] by auto
  qed
  show "?K cid = Some c" if "m_caps t cid = Some c \<and> c_holder c = monitor_pd" for cid c
    using that cut_off_holder[of s t c] by (auto simp: cut_client_def)
  show "\<exists>(v, r) \<in> set (cut_losses s t). x \<in> r \<and> c_obj v = c_obj c \<and> c_holder v = c_holder c \<and> c_badge v = c_badge c"
    if c: "m_caps t cid = Some c \<and> x \<in> c_rights c \<and> (\<forall>c'. ?K cid = Some c' \<longrightarrow> x \<notin> c_rights c')" for cid c x
  proof -
    have x: "x \<notin> c_rights (cut_client s t c)" using c by simp
    then have "cut_off s t c" "x \<in> {Write, Call}" using c by (cases "cut_off s t c"; auto simp: cut_client_def)+
    moreover have "c \<in> set (live_caps t)" using c set_live_caps[OF wf_bounded[OF base_invD(1)[OF t]]] by blast
    ultimately show ?thesis using c by (auto simp: cut_losses_def intro!: bexI[of _ "(c, c_rights c \<inter> {Write, Call})"])
  qed
qed

lemma leave_settled: "core_inv t \<Longrightarrow> settled t (leave_servers s t)"
  using settled_loss[OF core_base settled_refl[OF core_base] leave_loss[OF core_base] leave_eq] by blast

lemma leave_core: "core_inv t \<Longrightarrow> core_inv (leave_servers s t)"
  using settled_core[OF _ leave_settled leave_fields(1)] by blast

lemma leave_buffer:
  assumes t: "core_inv t" and ob: "m_objects t x = Some ob" "o_kind ob = Buffer"
  shows "m_objects (leave_servers s t) x = Some ob"
proof -
  have "m_objects (cleanups vs u) x = Some ob"
    if "\<And>v r. (v, r) \<in> set vs \<Longrightarrow> c_obj v \<noteq> x" "m_objects u x = Some ob" for vs u
    using that
  proof (induction vs arbitrary: u)
    case (Cons a vs)
    obtain v r where a: "a = (v, r)" by (cases a)
    have other: "c_obj w \<noteq> x" if "(w, r') \<in> set vs" for w r' by (rule Cons.prems(1)[of w r']) (use that in simp)
    have "c_obj v \<noteq> x" by (rule Cons.prems(1)[of v r]) (simp add: a)
    then have "m_objects (cleanup_one v r u) x = Some ob"
      using Cons.prems(2) by (simp add: cleanup_one_def Let_def split: option.split)
    from Cons.IH[OF other this] show ?case unfolding a by simp
  qed simp
  moreover have "c_obj v \<noteq> x" if "(v, r) \<in> set (cut_losses s t)" for v r
    using that ob by (auto simp: cut_losses_def cut_off_def)
  ultimately show ?thesis unfolding leave_eq using ob(1) by simp
qed

text \<open>What a capability names stays the same as long as it exists.\<close>

definition own_ids :: "monitor_state \<Rightarrow> bool" where
  "own_ids s \<equiv> \<forall>cid c. m_caps s cid = Some c \<longrightarrow> c_id c = cid"

definition same_names :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "same_names s t \<equiv> own_ids s \<longrightarrow> own_ids t \<and> m_next_id s \<le> m_next_id t \<and>
    (\<forall>cid c'. cid < m_next_id s \<longrightarrow> m_caps t cid = Some c' \<longrightarrow>
      (\<exists>c. m_caps s cid = Some c \<and> c_obj c' = c_obj c \<and> c_badge c' = c_badge c))"

lemma names_trans:
  assumes "same_names s t" "same_names t u"
  shows "same_names s u"
  unfolding same_names_def
proof (intro impI conjI allI)
  assume "own_ids s"
  then have t: "own_ids t" "m_next_id s \<le> m_next_id t"
    "\<And>cid c'. cid < m_next_id s \<Longrightarrow> m_caps t cid = Some c' \<Longrightarrow>
      \<exists>c. m_caps s cid = Some c \<and> c_obj c' = c_obj c \<and> c_badge c' = c_badge c"
    using assms(1) unfolding same_names_def by blast+
  then have u: "own_ids u" "m_next_id t \<le> m_next_id u"
    "\<And>cid c'. cid < m_next_id t \<Longrightarrow> m_caps u cid = Some c' \<Longrightarrow>
      \<exists>c. m_caps t cid = Some c \<and> c_obj c' = c_obj c \<and> c_badge c' = c_badge c"
    using assms(2) unfolding same_names_def by blast+
  show "own_ids u" "m_next_id s \<le> m_next_id u" using t(2) u(1,2) by simp_all
  fix cid c' assume c': "cid < m_next_id s" "m_caps u cid = Some c'"
  then obtain c where c: "m_caps t cid = Some c" "c_obj c' = c_obj c" "c_badge c' = c_badge c"
    using u(3)[of cid c'] t(2) by auto
  then show "\<exists>c. m_caps s cid = Some c \<and> c_obj c' = c_obj c \<and> c_badge c' = c_badge c"
    using t(3)[OF c'(1) c(1)] by auto
qed

lemma names_caps: "m_caps t = m_caps s \<Longrightarrow> m_next_id t = m_next_id s \<Longrightarrow> same_names s t"
  by (simp add: same_names_def own_ids_def)

lemma names_settled:
  assumes "settled s t" "m_next_id t = m_next_id s"
  shows "same_names s t"
  unfolding same_names_def
proof (intro impI conjI allI)
  show "own_ids t" using cap_id[OF base_invD(1)[OF settledD(1)[OF assms(1)]]] by (simp add: own_ids_def)
  show "m_next_id s \<le> m_next_id t" using assms(2) by simp
  fix cid c' assume "m_caps t cid = Some c'"
  then obtain c where "m_caps s cid = Some c" "fewer c c'" using caps_fewerD[OF settledD(3)[OF assms(1)]] by blast
  then show "\<exists>c. m_caps s cid = Some c \<and> c_obj c' = c_obj c \<and> c_badge c' = c_badge c" by (auto simp: fewer_def)
qed

lemma names_ensure: "same_names s (ensure_pd p s)" by (rule names_caps) simp_all

lemma names_new_cap: "same_names s (snd (new_cap h x rs b pid s))"
  by (auto simp: same_names_def own_ids_def new_cap_def use_slot_def Let_def split: option.split)

lemma names_issue: "same_names s (issue h x rs b pid s)"
proof -
  have "m_caps (map_buffer_if_rw h x rs t) = m_caps t" "m_next_id (map_buffer_if_rw h x rs t) = m_next_id t" for t
    by (simp_all add: map_buffer_if_rw_def split: option.split)
  then show ?thesis unfolding issue_def using names_trans[OF names_new_cap names_caps] by blast
qed

lemma names_change: "same_names s (change_client x h s)"
  by (auto simp: same_names_def own_ids_def change_client_def Let_def split: option.split)

lemma names_badge: "same_names s (use_badge x b s)"
  by (auto simp: same_names_def own_ids_def use_badge_def split: option.split)

lemma names_reshape: "reshape s t \<Longrightarrow> same_names s t"
  by (rule names_caps) (auto simp: reshape_def)

lemma names_taint: "same_names s (do_taint p l s)"
proof -
  have one: "same_names u (taint_cut_one p k i u)" for k i u
    by (auto simp: same_names_def own_ids_def taint_cut_one_def cut_cap_def Let_def split: option.split)
  have cuts: "same_names u (fold (taint_cut_one p k) is u)" for k "is" u
  proof (induction "is" arbitrary: u)
    case (Cons i "is")
    then show ?case using names_trans[OF one Cons.IH] by simp
  qed (simp add: names_caps)
  have pds: "same_names (u\<lparr>m_pds := q\<rparr>) v = same_names u v" for u q v by (simp add: same_names_def own_ids_def)
  have "same_names (ensure_pd p s) (do_taint p l s)" if "p \<noteq> monitor_pd"
  proof -
    obtain pd where pd: "m_pds (ensure_pd p s) p = Some pd" using ensure_pd_live[of p s] by blast
    let ?u = "(ensure_pd p s)\<lparr>m_pds := (m_pds (ensure_pd p s))(p \<mapsto> pd\<lparr>p_taint := p_taint pd \<union> l\<rparr>)\<rparr>"
    show ?thesis using that pd cuts[of ?u "p_taint pd \<union> l" "[0..<m_next_id s]"]
      by (simp add: do_taint_def Let_def names_caps pds)
  qed
  then show ?thesis using names_trans[OF names_ensure] by (cases "p = monitor_pd") (auto simp: do_taint_def names_caps)
qed

lemma names_reply: "same_names s (reply_taints l calls s)"
proof (induction calls arbitrary: s)
  case (Cons a calls)
  obtain b p d where a: "a = (b, p, d)" by (cases a)
  let ?t = "if m_pds s p \<noteq> None then do_taint p l s else s"
  have "same_names s ?t" using names_taint names_caps[of s s] by simp
  then show ?case using names_trans[OF _ Cons.IH[of ?t]] unfolding a by (simp add: reply_taints_def)
qed (simp add: reply_taints_def names_caps)

lemma raw_names:
  assumes core: "core_inv s" and st: "raw_step s a s'"
  shows "same_names s s'"
proof (cases a)
  case (OpGrant r h x rs)
  show ?thesis using st[unfolded OpGrant]
    by (rule grant_form) (metis names_trans names_ensure names_change names_issue names_taint)
next
  case (OpMint r h x rs b)
  show ?thesis using st[unfolded OpMint]
    by (rule mint_form) (metis names_trans names_ensure names_badge names_new_cap names_taint)
next
  case (OpNarrow r i rs)
  have "m_next_id s' = m_next_id s" using st[unfolded OpNarrow]
    by (rule narrow_form) (simp add: narrow_cap_next)
  then show ?thesis using names_settled[OF narrow_settled[OF core]] st OpNarrow by blast
next
  case (OpRevoke r i)
  have "m_next_id s' = m_next_id s" using st[unfolded OpRevoke]
    by (rule revoke_form) (simp add: revoke_tree_next)
  then show ?thesis using names_settled[OF revoke_settled[OF core]] st OpRevoke by blast
next
  case (OpDeclassify r h x b)
  show ?thesis using st[unfolded OpDeclassify]
    by (rule declassify_form) (metis names_trans names_ensure names_badge names_new_cap)
next
  case (ActCopy h i rs)
  show ?thesis using st[unfolded ActCopy] by (rule copy_form) (simp add: names_new_cap)
next
  case (ActTransfer h i via q)
  show ?thesis using st[unfolded ActTransfer]
    by (rule transfer_form) (metis names_trans names_ensure names_issue names_taint)
next
  case (OpTaint r h l)
  show ?thesis using taint_form[OF st[unfolded OpTaint]] names_taint by simp
next
  case (ActRead h i)
  show ?thesis using read_form[OF st[unfolded ActRead]] names_taint by auto
next
  case (ActWrite h i d)
  show ?thesis using write_form[OF st[unfolded ActWrite]] by (rule names_reshape)
next
  case (ActCall h i d hold)
  show ?thesis using call_form[OF st[unfolded ActCall]] names_reshape names_trans[OF _ names_taint] by blast
next
  case (ActSend h i d)
  show ?thesis using send_form[OF st[unfolded ActSend]] by (rule names_reshape)
next
  case (SrvProcess x)
  show ?thesis using process_form[OF st[unfolded SrvProcess]] by (rule names_reshape)
next
  case (SrvReply x)
  show ?thesis using reply_form[OF st[unfolded SrvReply]] names_reshape names_trans[OF _ names_reply] by blast
qed

text \<open>Whatever the request cleaned up stays clean, and what the server's endpoints lose is cleaned up too.\<close>

lemma leave_cleaned:
  assumes s: "core_inv s" and t: "core_inv t" and names: "same_names s t"
    and c: "m_caps s cid = Some c" and cl: "cleaned c t"
  shows "cleaned c (leave_servers s t)"
  unfolding cleaned_def
proof (intro allI impI)
  let ?u = "leave_servers s t" and ?x = "c_obj c"
  fix ob' assume ob': "m_objects ?u ?x = Some ob'"
  note st = leave_settled[OF t, of s]
  obtain ob where ob: "m_objects t ?x = Some ob" "sim ob ob'" using objs_simD[OF settledD(2)[OF st] ob'] .
  have id: "c_id c = cid" "cid < m_next_id s" using cap_id[OF core_wf[OF s] c] cap_bound[OF core_wf[OF s] c] by simp_all
  have bounded: "bounded t" "bounded ?u"
    using wf_bounded[OF core_wf[OF t]] wf_bounded[OF core_wf[OF leave_core[OF t]]] by blast+
  have named: "c_obj d = ?x \<and> c_badge d = c_badge c" if d: "m_caps t cid = Some d" for d
  proof -
    have "own_ids s" using cap_id[OF core_wf[OF s]] by (simp add: own_ids_def)
    then obtain e where "m_caps s cid = Some e" "c_obj d = c_obj e" "c_badge d = c_badge e"
      using names d id(2) unfolding same_names_def by blast
    then show ?thesis using c by simp
  qed
  show "(o_kind ob' = Buffer \<and> lost c ?u \<inter> {Read, Write} \<noteq> {} \<longrightarrow>
       (has_rw_cap ?u (c_holder c) ?x \<or> c_holder c \<notin> o_mapped ob') \<and>
       (c_holder c \<notin> server_set ob' \<and> taint_of ?u (c_holder c) \<subseteq> o_label ob' \<and>
        o_mapped ob' \<subseteq> server_set ob' \<longrightarrow> o_contents ob' = '''')) \<and>
    (o_kind ob' \<in> {Tool, Sanitiser} \<longrightarrow> (\<forall>b. c_badge c = Some b \<longrightarrow>
       (Write \<in> lost c ?u \<and> \<not> has_badge_right ?u ?x b Write \<longrightarrow> b \<notin> fst ` set (o_queue ob')) \<and>
       (Call \<in> lost c ?u \<and> \<not> has_badge_right ?u ?x b Call \<longrightarrow> b \<notin> fst ` set (o_inflight ob'))))"
    (is "(?B \<longrightarrow> ?wiped) \<and> (?T \<longrightarrow> ?empty)")
  proof (intro conjI)
    show "?B \<longrightarrow> ?wiped"
    proof
      assume B: ?B
      have k: "o_kind ob = Buffer" using ob(2) B by (simp add: sim_def)
      have same: "ob' = ob" using leave_buffer[OF t ob(1) k, of s] ob' by simp
      have uncut: "cut_client s t d = d" if "c_obj d = ?x" for d
        using that ob(1) k by (simp add: cut_client_def cut_off_def)
      have "m_caps ?u cid = m_caps t cid" using named uncut unfolding leave_caps by (cases "m_caps t cid") auto
      then have lost: "lost c ?u = lost c t" by (simp add: lost_def id(1))
      have rw: "has_rw_cap ?u h ?x = has_rw_cap t h ?x" for h
        unfolding has_rw_cap_iff[OF bounded(1)] has_rw_cap_iff[OF bounded(2)] leave_caps using uncut by fastforce
      have taint: "taint_of ?u = taint_of t" by (rule taint_of_cong) (rule leave_fields)
      show ?wiped using cl ob(1) B unfolding cleaned_def same lost rw taint by blast
    qed
    show "?T \<longrightarrow> ?empty"
    proof (intro impI allI)
      fix b assume T: ?T and b: "c_badge c = Some b"
      have T': "o_kind ob \<in> {Tool, Sanitiser}" using ob(2) T by (simp add: sim_def)
      have old: "(Write \<in> lost c t \<and> \<not> has_badge_right t ?x b Write \<longrightarrow> b \<notin> fst ` set (o_queue ob)) \<and>
          (Call \<in> lost c t \<and> \<not> has_badge_right t ?x b Call \<longrightarrow> b \<notin> fst ` set (o_inflight ob))"
        using cl ob(1) T' b unfolding cleaned_def by blast
      have sub: "set (o_queue ob') \<subseteq> set (o_queue ob)" "set (o_inflight ob') \<subseteq> set (o_inflight ob)"
        using ob(2) by (simp_all add: sim_def)
      have gone: "r \<in> lost c t" if "\<not> has_badge_right t ?x b r" "r \<in> lost c ?u" for r
      proof -
        have "r \<notin> c_rights d" if "m_caps t cid = Some d" for d
          using \<open>\<not> has_badge_right t ?x b r\<close> named[OF that] b that has_badge_right_iff[OF bounded(1)] by metis
        then show ?thesis using that(2) by (auto simp: lost_def id(1) split: option.split)
      qed
      have new: "\<exists>i d. m_caps t i = Some d \<and> c_obj d = ?x \<and> c_badge d = Some b \<and> r \<in> lost d ?u"
        if r: "has_badge_right t ?x b r" "\<not> has_badge_right ?u ?x b r" for r
      proof -
        obtain i d where d: "m_caps t i = Some d" "c_obj d = ?x" "c_badge d = Some b" "r \<in> c_rights d"
          using r(1) has_badge_right_iff[OF bounded(1)] by blast
        have "r \<notin> c_rights (cut_client s t d)"
          using r(2) d(1-3) has_badge_right_iff[OF bounded(2)] leave_caps[of s t i] by auto
        then have "r \<in> lost d ?u" using d(1,4) cap_id[OF core_wf[OF t] d(1)] by (simp add: lost_def leave_caps)
        then show ?thesis using d by blast
      qed
      have now: "(Write \<in> lost d ?u \<and> \<not> has_badge_right ?u ?x b Write \<longrightarrow> b \<notin> fst ` set (o_queue ob')) \<and>
          (Call \<in> lost d ?u \<and> \<not> has_badge_right ?u ?x b Call \<longrightarrow> b \<notin> fst ` set (o_inflight ob'))"
        if "m_caps t i = Some d" "c_obj d = ?x" "c_badge d = Some b" for i d
        using settledD(5)[OF st that(1)] ob' T that(3) unfolding cleaned_def that(2) by blast
      show "(Write \<in> lost c ?u \<and> \<not> has_badge_right ?u ?x b Write \<longrightarrow> b \<notin> fst ` set (o_queue ob')) \<and>
          (Call \<in> lost c ?u \<and> \<not> has_badge_right ?u ?x b Call \<longrightarrow> b \<notin> fst ` set (o_inflight ob'))"
      proof (intro conjI impI; elim conjE)
        assume a: "Write \<in> lost c ?u" "\<not> has_badge_right ?u ?x b Write"
        show "b \<notin> fst ` set (o_queue ob')"
        proof (cases "has_badge_right t ?x b Write")
          case True then show ?thesis using new[OF True a(2)] now a(2) by blast
        next
          case False then show ?thesis using old gone[OF False a(1)] sub(1) by blast
        qed
      next
        assume a: "Call \<in> lost c ?u" "\<not> has_badge_right ?u ?x b Call"
        show "b \<notin> fst ` set (o_inflight ob')"
        proof (cases "has_badge_right t ?x b Call")
          case True then show ?thesis using new[OF True a(2)] now a(2) by blast
        next
          case False then show ?thesis using old gone[OF False a(1)] sub(2) by blast
        qed
      qed
    qed
  qed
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

lemma raw_core:
  assumes "core_inv s" "raw_step s a s'"
  shows "core_inv s'"
  using assms
  by (cases a)
    (auto intro: grant_core mint_core narrow_core revoke_core taint_core declassify_core
      read_core write_core call_core send_core copy_core transfer_core process_core reply_core)

lemma step_core: "core_inv s \<Longrightarrow> step s a s' \<Longrightarrow> core_inv s'"
  using raw_core leave_core unfolding step_raw by blast

lemma step_cleans:
  assumes core: "core_inv s" and st: "step s a s'" and c: "m_caps s cid = Some c"
  shows "cleaned c s'"
proof -
  obtain t where t: "raw_step s a t" "s' = leave_servers s t" using st unfolding step_raw by blast
  show ?thesis unfolding t(2)
    by (rule leave_cleaned[OF core raw_core[OF core t(1)] raw_names[OF core t(1)] c raw_cleans[OF core t(1) c]])
qed

lemma step_removes_tree:
  assumes core: "core_inv s" and st: "step s (OpRevoke r cid) s'" and d: "descends s c cid"
  shows "m_caps s' c = None"
  using st revoke_removes_tree[OF core _ d] unfolding step_raw by (auto simp: leave_caps)

lemma step_grows_taint: "step s a s' \<Longrightarrow> inv_taint_monotonic s s'"
  using raw_grows_taint grows_trans[OF _ grows_same[OF leave_fields(1)]] unfolding step_raw by blast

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
  using assms unfolding step_raw raw_step_def uses_def exec_raw_def
  by (cases a) (auto split: if_splits option.splits)

theorem cdt_revocability:
  assumes "reachable s"
  shows "inv_cdt_revocable s"
  by (rule base_invD(2)[OF core_base[OF reachable_core[OF assms]]])

theorem badge_uniqueness:
  assumes "reachable s"
  shows "inv_badge_unique s"
  by (rule base_invD(3)[OF core_base[OF reachable_core[OF assms]]])

theorem rights_monotonic:
  assumes "reachable s"
  shows "inv_rights_derived s"
  by (rule base_invD(4)[OF core_base[OF reachable_core[OF assms]]])

theorem flow_admissibility:
  assumes "reachable s"
  shows "inv_flow_admissible s"
  by (rule core_flow[OF reachable_core[OF assms]])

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
    using step_removes_tree[OF core] assms(2) unfolding revoked_def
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
    o_external = False, o_contents = '''', o_response = '''', o_answer = \<lambda>r _. r, o_server = None, o_sink = None,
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

lemma n_plain: "leave_servers n0 t = t" "leave_servers (n_state q l) t = t"
  by (rule leave_no_buffers;
      auto simp: n0_def add_object_def init_state_def Let_def use_slot_def n_defs split: if_split_asm)+

lemma exec_via: "exec_raw a s = Some (v, t) \<Longrightarrow> leave_servers s t = t \<Longrightarrow> exec_action a s = Some (v, t)"
  by (simp add: exec_action_def)

lemma n1: "exec_action (OpMint monitor_pd ''p'' ''tool'' {Write} 7) n0 = Some (RetCap 2, n_state [] {})"
  by (rule exec_via[OF _ n_plain(1)], simp add: n0_def add_object_def init_state_def exec_raw_def ensure_pd_def new_cap_def slot_defs
      badge_free_def use_badge_def admits_def eff_clearance_def Let_def n_defs map_filter_simps
      upt_rec numeral_2_eq_2 numeral_3_eq_3)

lemma n2: "exec_action (ActSend ''p'' 2 ''hello'') (n_state [] {}) = Some (RetUnit, n_state [(7, ''p'', ''hello'')] {})"
  by (rule exec_via[OF _ n_plain(2)], simp add: exec_raw_def admits_def eff_clearance_def n_defs)

lemma n3: "exec_action (OpTaint monitor_pd ''p'' {''a''}) (n_state q {}) = Some (RetLabel {''a''}, n_state q {''a''})"
  by (rule exec_via[OF _ n_plain(2)], simp add: exec_raw_def do_taint_def ensure_pd_def taint_cut_one_def admits_def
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
    by (rule exec_via[OF _ n_plain(2)], simp add: exec_raw_def n_defs)
  then have "step ?s (OpRevoke monitor_pd 2) (revoke_tree 2 ?s)"
    unfolding step_def by blast
  moreover have "descends ?s 2 2" using n_look(1) by (rule descends_refl)
  ultimately have "m_caps (revoke_tree 2 ?s) 2 = None"
    using step_removes_tree reachable_core[OF n_reachable_tainted] by blast
  then have "Write \<in> lost n_cap (revoke_tree 2 ?s)"
    by (simp add: lost_def n_cap_def)
  then show ?thesis
    using n_reachable_tainted \<open>step ?s _ _\<close> n_look(1)
    by (intro exI[of _ ?s] exI[of _ "revoke_tree 2 ?s"] exI[of _ "OpRevoke monitor_pd 2"]
        exI[of _ 2] exI[of _ n_cap] exI[of _ "n_tool [(7, ''p'', ''hello'')]"])
      (simp add: n_defs)
qed

end
