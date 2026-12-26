(*
 * The state of the reference semantics as the flow system sees it, and what the
 * monitor's own work (issuing, taking back, narrowing, revoking, tainting and the
 * clean-up) looks like from there. Agentic_Flow_Bridge.thy uses this to connect the
 * two models.
 *)

theory Agentic_Flow_View
  imports Agentic_Flow_System Agentic_Preservation
begin

section \<open>The reference state, as the flow system sees it\<close>

definition obj_field :: "monitor_state \<Rightarrow> 'a \<Rightarrow> (obj_state \<Rightarrow> 'a) \<Rightarrow> obj_id \<Rightarrow> 'a" where
  "obj_field s z f x \<equiv> case m_objects s x of None \<Rightarrow> z | Some ob \<Rightarrow> f ob"

text \<open>What add_object fixes at boot.\<close>

definition sink_of :: "monitor_state \<Rightarrow> obj_state \<Rightarrow> (obj_id \<times> (string \<Rightarrow> bool)) option" where
  "sink_of s ob \<equiv> case o_sink ob of
     Some k \<Rightarrow> if o_kind ob = Sanitiser \<and> m_objects s k \<noteq> None then Some (k, o_filter ob) else None
   | None \<Rightarrow> None"

definition cfg :: "monitor_state \<Rightarrow> config" where
  "cfg s \<equiv> \<lparr>
    g_kind = \<lambda>x. map_option o_kind (m_objects s x),
    g_label = obj_field s {} o_label,
    g_clear = obj_field s (Some {}) eff_clearance,
    g_server = obj_field s None o_server,
    g_san = obj_field s None (sink_of s),
    g_answer = \<lambda>x r d. [obj_field s (\<lambda>r _. r) o_answer x r d]\<rparr>"

definition slot_of :: "cap \<Rightarrow> slot" where
  "slot_of c \<equiv> (c_holder c, c_slot c)"

text \<open>The ancestors of a capability up to the monitor's original, which no domain sees.\<close>

fun line_of :: "(cap_id \<rightharpoonup> cap) \<Rightarrow> cap_id \<Rightarrow> (slot \<times> right set) list" where
  "line_of K cid = (case K cid of None \<Rightarrow> [] | Some c \<Rightarrow>
     (case c_parent c of None \<Rightarrow> [] | Some pid \<Rightarrow>
       if pid < cid then (case K pid of None \<Rightarrow> [] | Some p \<Rightarrow>
         if c_holder p = monitor_pd then [] else (slot_of p, c_issued p) # line_of K pid)
       else []))"

declare line_of.simps [simp del]

definition kcap_of :: "(cap_id \<rightharpoonup> cap) \<Rightarrow> cap_id \<Rightarrow> cap \<Rightarrow> kcap" where
  "kcap_of K cid c \<equiv> \<lparr>k_obj = c_obj c, k_rights = c_rights c, k_issued = c_issued c,
    k_badge = c_badge c, k_line = line_of K cid\<rparr>"

definition at_slot :: "(cap_id \<rightharpoonup> cap) \<Rightarrow> slot \<Rightarrow> cap_id \<Rightarrow> bool" where
  "at_slot K k cid \<equiv> fst k \<noteq> monitor_pd \<and> (\<exists>c. K cid = Some c \<and> slot_of c = k)"

definition cap_at :: "(cap_id \<rightharpoonup> cap) \<Rightarrow> slot \<Rightarrow> cap_id option" where
  "cap_at K k \<equiv> if \<exists>cid. at_slot K k cid then Some (THE cid. at_slot K k cid) else None"

definition see_caps :: "(cap_id \<rightharpoonup> cap) \<Rightarrow> pd_id \<Rightarrow> nat \<Rightarrow> kcap option" where
  "see_caps K p k \<equiv> map_option (\<lambda>cid. kcap_of K cid (the (K cid))) (cap_at K (p, k))"

type_synonym seen = "pd_id \<Rightarrow> obs list"

text \<open>The monitor's own slots are not part of the view, so it seems to have issued itself nothing.\<close>

definition see :: "monitor_state \<Rightarrow> seen \<Rightarrow> sys" where
  "see s h \<equiv> \<lparr>
    y_taint = taint_of s,
    y_caps = see_caps (m_caps s),
    y_next = \<lambda>p. if p = monitor_pd then 1 else next_slot s p,
    y_seen = h,
    y_mem = obj_field s '''' o_contents,
    y_recv = obj_field s [] o_received,
    y_resp = obj_field s '''' o_response,
    y_badges = obj_field s {} o_badges,
    y_queue = obj_field s [] o_queue,
    y_calls = obj_field s [] o_inflight\<rparr>"

lemma see_simps [simp]:
  "y_taint (see s h) = taint_of s" "y_caps (see s h) = see_caps (m_caps s)"
  "y_next (see s h) = (\<lambda>p. if p = monitor_pd then 1 else next_slot s p)" "y_seen (see s h) = h"
  "y_mem (see s h) = obj_field s '''' o_contents" "y_recv (see s h) = obj_field s [] o_received"
  "y_resp (see s h) = obj_field s '''' o_response" "y_badges (see s h) = obj_field s {} o_badges"
  "y_queue (see s h) = obj_field s [] o_queue" "y_calls (see s h) = obj_field s [] o_inflight"
  by (simp_all add: see_def)

section \<open>Slots and lines\<close>

lemma at_slot_unique:
  assumes "wf_state s" "at_slot (m_caps s) k a" "at_slot (m_caps s) k b"
  shows "a = b"
proof -
  obtain c d where "m_caps s a = Some c" "m_caps s b = Some d" "slot_of c = k" "slot_of d = k"
    using assms(2,3) unfolding at_slot_def by blast
  then show ?thesis using wf_capD[OF assms(1), of b d] unfolding wf_cap_def slot_of_def by auto
qed

lemma cap_at_iff:
  assumes "wf_state s"
  shows "cap_at (m_caps s) k = Some cid \<longleftrightarrow> at_slot (m_caps s) k cid"
  unfolding cap_at_def using at_slot_unique[OF assms(1)]
  by (metis (mono_tags, lifting) option.inject option.distinct(1) theI)

lemma cap_at_SomeD:
  assumes "wf_state s" "cap_at (m_caps s) k = Some cid"
  obtains c where "m_caps s cid = Some c" "slot_of c = k" "c_holder c = fst k" "c_holder c \<noteq> monitor_pd"
    "c_id c = cid"
  using assms cap_at_iff[OF assms(1)] cap_id[OF assms(1)] unfolding at_slot_def slot_of_def by fastforce

lemma see_caps_iff:
  assumes "wf_state s"
  shows "see_caps (m_caps s) p k = Some d \<longleftrightarrow>
    p \<noteq> monitor_pd \<and> (\<exists>cid c. m_caps s cid = Some c \<and> slot_of c = (p, k) \<and> d = kcap_of (m_caps s) cid c)"
  unfolding see_caps_def map_option_eq_Some cap_at_iff[OF assms(1)] at_slot_def by force

lemma see_caps_eqI:
  assumes s: "wf_state s"
    and "\<And>p k d. f p k = Some d \<longleftrightarrow> p \<noteq> monitor_pd \<and>
      (\<exists>cid c. m_caps s cid = Some c \<and> slot_of c = (p, k) \<and> d = kcap_of (m_caps s) cid c)"
  shows "see_caps (m_caps s) = f"
proof (intro ext)
  fix p k show "see_caps (m_caps s) p k = f p k"
    using see_caps_iff[OF s, of p k] assms(2)[of p k] by (metis not_Some_eq)
qed

lemma line_of_step:
  assumes "wf_state s" "m_caps s cid = Some c" "c_parent c = Some pid" "m_caps s pid = Some p"
  shows "line_of (m_caps s) cid =
    (if c_holder p = monitor_pd then [] else (slot_of p, c_issued p) # line_of (m_caps s) pid)"
  using assms cap_parent[OF assms(1-3)] by (subst line_of.simps) auto

lemma line_of_child_of_original:
  assumes "K cid = Some c" "c_parent c = None \<or> (\<exists>pid p. c_parent c = Some pid \<and> K pid = Some p \<and> c_holder p = monitor_pd)"
  shows "line_of K cid = []"
  using assms by (subst line_of.simps) auto

lemma line_of_cong:
  assumes s: "wf_state s"
    and same: "\<And>a c. descends s cid a \<Longrightarrow> m_caps s a = Some c \<Longrightarrow> \<exists>c'. K a = Some c' \<and>
      c_parent c' = c_parent c \<and> slot_of c' = slot_of c \<and> (a \<noteq> cid \<longrightarrow> c_issued c' = c_issued c)"
    and live: "m_caps s cid = Some c0"
  shows "line_of K cid = line_of (m_caps s) cid"
  using same live
proof (induction cid arbitrary: c0 rule: less_induct)
  case (less cid)
  have self: "descends s cid cid" using descends_refl[of s, OF less.prems(2)] .
  obtain c' where c': "K cid = Some c'" "c_parent c' = c_parent c0"
    using less.prems(1)[OF self less.prems(2)] by blast
  show ?case
  proof (cases "c_parent c0")
    case None
    then show ?thesis using c' less.prems(2) by (simp add: line_of_child_of_original)
  next
    case (Some pid)
    obtain p where p: "pid < cid" "m_caps s pid = Some p" using cap_parent[OF s less.prems(2) Some] .
    have d: "descends s cid a" if "descends s pid a" for a
      using descends_step[of s, OF less.prems(2) Some that] .
    have dp: "descends s cid pid" using d[OF descends_refl[of s, OF p(2)]] .
    obtain p' where p': "K pid = Some p'" "slot_of p' = slot_of p" "c_issued p' = c_issued p"
      using less.prems(1)[OF dp p(2)] p(1) by auto
    have "line_of K pid = line_of (m_caps s) pid"
    proof (rule less.IH[OF p(1) _ p(2)])
      fix a c assume a: "descends s pid a" "m_caps s a = Some c"
      moreover have "a < cid" using descends_le[OF s a(1)] p(1) by simp
      ultimately show "\<exists>c'. K a = Some c' \<and> c_parent c' = c_parent c \<and> slot_of c' = slot_of c \<and>
          (a \<noteq> pid \<longrightarrow> c_issued c' = c_issued c)"
        using less.prems(1)[OF d[OF a(1)] a(2)] by auto
    qed
    moreover have "c_holder p' = c_holder p" using p'(2) by (simp add: slot_of_def)
    ultimately show ?thesis
      using c' p p' Some less.prems(2) by (subst (1 2) line_of.simps) simp
  qed
qed

lemma line_of_members:
  assumes s: "wf_state s"
  shows "m_caps s cid = Some c \<Longrightarrow> (k, I) \<in> set (line_of (m_caps s) cid) \<longleftrightarrow>
    (\<exists>a d. descends s cid a \<and> a \<noteq> cid \<and> m_caps s a = Some d \<and> c_holder d \<noteq> monitor_pd \<and>
      k = slot_of d \<and> I = c_issued d)"
proof (induction cid arbitrary: c rule: less_induct)
  case (less cid)
  show ?case
  proof (cases "c_parent c")
    case None
    have "a = cid" if "descends s cid a" for a
      using that by cases (use less.prems None in auto)
    then show ?thesis using None less.prems line_of_child_of_original[of "m_caps s" cid c] by auto
  next
    case (Some pid)
    obtain p where p: "pid < cid" "m_caps s pid = Some p" using cap_parent[OF s less.prems Some] .
    have up: "descends s cid a \<and> a \<noteq> cid \<longleftrightarrow> descends s pid a" for a
    proof
      assume a: "descends s cid a \<and> a \<noteq> cid"
      from a[THEN conjunct1] show "descends s pid a"
        by cases (use a Some less.prems in auto)
    next
      assume a: "descends s pid a"
      then show "descends s cid a \<and> a \<noteq> cid"
        using descends_step[of s, OF less.prems Some a] descends_le[OF s a] p(1) by auto
    qed
    have self: "descends s pid pid" using descends_refl[of s, OF p(2)] .
    show ?thesis
    proof (cases "c_holder p = monitor_pd")
      case True
      then have none: "c_parent p = None" using cap_monitor[OF s p(2)] by simp
      have "a = pid" if "descends s pid a" for a using that p(2) none by cases auto
      then have "\<not> (descends s cid a \<and> a \<noteq> cid \<and> m_caps s a = Some d \<and> c_holder d \<noteq> monitor_pd)" for a d
        using True up p(2) by (metis option.inject)
      then show ?thesis using True line_of_step[OF s less.prems Some p(2)] by auto
    next
      case False
      have "(k, I) \<in> set (line_of (m_caps s) cid) \<longleftrightarrow>
          (k, I) = (slot_of p, c_issued p) \<or> (k, I) \<in> set (line_of (m_caps s) pid)"
        using False line_of_step[OF s less.prems Some p(2)] by simp
      also have "\<dots> \<longleftrightarrow> (\<exists>a d. descends s pid a \<and> m_caps s a = Some d \<and> c_holder d \<noteq> monitor_pd \<and>
          k = slot_of d \<and> I = c_issued d)"
        unfolding less.IH[OF p(1,2)] using self p(2) False by auto
      finally show ?thesis using up by blast
    qed
  qed
qed

section \<open>Rights and clients, as seen\<close>

definition plain :: "monitor_state \<Rightarrow> bool" where
  "plain s \<equiv>
    (\<forall>cid c. m_caps s cid = Some c \<and> c_holder c = monitor_pd \<longrightarrow> c_badge c = None) \<and>
    (\<forall>x ob. m_objects s x = Some ob \<longrightarrow> monitor_pd \<notin> o_mapped ob - server_set ob)"

lemma holds_see:
  assumes "wf_state s" "plain s"
  shows "(\<exists>q. holds (see s h) q x b r) \<longleftrightarrow> has_badge_right s x b r"
proof -
  have mon: "c_holder c \<noteq> monitor_pd" if c: "m_caps s cid = Some c" "c_badge c = Some b" for cid c
    using assms(2) c unfolding plain_def by auto
  show ?thesis
    unfolding holds_def has_badge_right_iff[OF wf_bounded[OF assms(1)]] see_simps see_caps_iff[OF assms(1)]
    using mon by (fastforce simp: kcap_of_def slot_of_def)
qed

lemma client_see:
  assumes "base_inv s"
  shows "client (cfg s) (see s h) x p \<longleftrightarrow> p \<noteq> monitor_pd \<and>
    (\<exists>ob. m_objects s x = Some ob \<and> o_kind ob = Buffer \<and> p \<notin> server_set ob \<and> has_rw_cap s p x)"
proof -
  note wf = base_invD(1)[OF assms]
  show ?thesis
    unfolding client_def has_rw_cap_iff[OF wf_bounded[OF wf]] see_simps see_caps_iff[OF wf]
    by (cases "m_objects s x") (fastforce simp: kcap_of_def slot_of_def cfg_def obj_field_def server_set_def split: option.splits)+
qed

lemma client_mapped:
  assumes "base_inv s" "m_objects s x = Some ob" "o_kind ob = Buffer"
  shows "client (cfg s) (see s h) x p \<longleftrightarrow> p \<noteq> monitor_pd \<and> p \<in> o_mapped ob - server_set ob"
  using assms client_see[OF assms(1)] base_invD[OF assms(1)]
  unfolding inv_buffer_mapped_def inv_holder_mapped_def by auto

section \<open>Clean-up\<close>

text \<open>
  What a run of clean-ups from s has done to an object, judged by the rights left in t:
  every message that went has lost its badge's right, and a wipe had a departed client
  whose taint the buffer admits.
\<close>

definition swept_to :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> obj_id \<Rightarrow> obj_state \<Rightarrow> obj_state \<Rightarrow> bool" where
  "swept_to s t x ob ob' \<equiv> \<exists>M d P Q.
     ob' = ob\<lparr>o_mapped := M, o_contents := d, o_queue := filter P (o_queue ob),
              o_inflight := filter Q (o_inflight ob)\<rparr> \<and> M \<subseteq> o_mapped ob \<and>
     (\<forall>b p e. (b, p, e) \<in> set (o_queue ob) \<and> \<not> P (b, p, e) \<longrightarrow> \<not> has_badge_right t x b Write) \<and>
     (\<forall>b p e. (b, p, e) \<in> set (o_inflight ob) \<and> \<not> Q (b, p, e) \<longrightarrow> \<not> has_badge_right t x b Call) \<and>
     (d = o_contents ob \<or> d = '''' \<and> o_kind ob = Buffer \<and> M \<subseteq> server_set ob \<and>
        (\<exists>p. p \<notin> insert monitor_pd (server_set ob) \<and> has_rw_cap s p x \<and> taint_of t p \<subseteq> o_label ob))"

definition trims :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "trims s t u \<equiv> \<forall>x. rel_option (swept_to s t x) (m_objects s x) (m_objects u x)"

lemma swept_to_refl: "swept_to s t x ob ob"
  unfolding swept_to_def
  by (rule exI[of _ "o_mapped ob"], rule exI[of _ "o_contents ob"], rule exI[of _ "\<lambda>_. True"],
      rule exI[of _ "\<lambda>_. True"]) simp

lemma trims_refl: "m_objects u = m_objects s \<Longrightarrow> trims s t u"
  by (simp add: trims_def option.rel_refl swept_to_refl)

lemma trimsE:
  assumes "trims s t u" "m_objects u x = Some ob'"
  obtains ob where "m_objects s x = Some ob" "swept_to s t x ob ob'"
  using assms unfolding trims_def by (metis option.rel_cases option.distinct(1) option.inject)

text \<open>t has the rights that are left in the end, so u may still have more.\<close>

definition ahead :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "ahead u t \<equiv> (\<forall>x b r. has_badge_right t x b r \<longrightarrow> has_badge_right u x b r) \<and> taint_of u = taint_of t"

lemma swept_to_cleanup:
  assumes sw: "swept_to s t x ob ob'" and ob': "m_objects u x = Some ob'"
    and u: "ahead u t" and v: "c_obj v = x"
    and had: "r \<inter> {Read, Write} \<noteq> {} \<Longrightarrow> c_holder v \<noteq> monitor_pd \<and> has_rw_cap s (c_holder v) x"
  shows "\<exists>ob''. m_objects (cleanup_one v r u) x = Some ob'' \<and> swept_to s t x ob ob''"
proof -
  obtain M d P Q where o: "ob' = ob\<lparr>o_mapped := M, o_contents := d, o_queue := filter P (o_queue ob),
        o_inflight := filter Q (o_inflight ob)\<rparr>" "M \<subseteq> o_mapped ob"
    and P: "\<And>b p e. (b, p, e) \<in> set (o_queue ob) \<Longrightarrow> \<not> P (b, p, e) \<Longrightarrow> \<not> has_badge_right t x b Write"
    and Q: "\<And>b p e. (b, p, e) \<in> set (o_inflight ob) \<Longrightarrow> \<not> Q (b, p, e) \<Longrightarrow> \<not> has_badge_right t x b Call"
    and d: "d = o_contents ob \<or> d = '''' \<and> o_kind ob = Buffer \<and> M \<subseteq> server_set ob \<and>
        (\<exists>p. p \<notin> insert monitor_pd (server_set ob) \<and> has_rw_cap s p x \<and> taint_of t p \<subseteq> o_label ob)"
    using sw unfolding swept_to_def by blast
  have srv: "server_set ob' = server_set ob" unfolding o(1) by (simp add: server_set_def)
  have rights: "has_badge_right t x b y \<Longrightarrow> has_badge_right u x b y" and taint: "taint_of u = taint_of t" for b y
    using u unfolding ahead_def by blast+
  have kind: "o_kind ob' = o_kind ob" "o_label ob' = o_label ob" "o_contents ob' = d" "o_mapped ob' = M"
    "o_queue ob' = filter P (o_queue ob)" "o_inflight ob' = filter Q (o_inflight ob)"
    unfolding o(1) by simp_all
  consider (buffer) "o_kind ob' = Buffer" "Read \<in> r \<or> Write \<in> r"
    | (tool) b where "o_kind ob' = Tool \<or> o_kind ob' = Sanitiser" "Write \<in> r \<or> Call \<in> r" "c_badge v = Some b"
    | (none) "\<not> (o_kind ob' = Buffer \<and> (Read \<in> r \<or> Write \<in> r))"
        "\<not> ((o_kind ob' = Tool \<or> o_kind ob' = Sanitiser) \<and> (Write \<in> r \<or> Call \<in> r)) \<or> c_badge v = None"
    by (cases "c_badge v") blast+
  then show ?thesis
  proof cases
    case buffer
    let ?h = "c_holder v"
    define M' where "M' = (if has_rw_cap u ?h x then M else M - {?h})"
    define w where "w \<longleftrightarrow> ?h \<notin> server_set ob \<and> M' - server_set ob = {} \<and> taint_of u ?h \<subseteq> o_label ob \<and> d \<noteq> ''''"
    define o' where "o' = ob\<lparr>o_mapped := M', o_contents := if w then '''' else d, o_queue := filter P (o_queue ob),
        o_inflight := filter Q (o_inflight ob)\<rparr>"
    have "m_objects (cleanup_one v r u) x = Some (if w then ob'\<lparr>o_mapped := M', o_contents := ''''\<rparr>
        else ob'\<lparr>o_mapped := M'\<rparr>)"
      using ob' v buffer unfolding cleanup_one_def Let_def M'_def w_def by (simp add: srv kind)
    moreover have "(if w then ob'\<lparr>o_mapped := M', o_contents := ''''\<rparr> else ob'\<lparr>o_mapped := M'\<rparr>) = o'"
      unfolding o'_def o(1) by simp
    moreover have "swept_to s t x ob o'"
      unfolding swept_to_def
    proof (intro exI conjI)
      show "o' = ob\<lparr>o_mapped := M', o_contents := if w then '''' else d, o_queue := filter P (o_queue ob),
        o_inflight := filter Q (o_inflight ob)\<rparr>" by (rule o'_def)
      show "M' \<subseteq> o_mapped ob" using o(2) by (auto simp: M'_def)
      have had': "?h \<noteq> monitor_pd \<and> has_rw_cap s ?h x" using had buffer(2) by auto
      show "(if w then '''' else d) = o_contents ob \<or> (if w then '''' else d) = '''' \<and>
          o_kind ob = Buffer \<and> M' \<subseteq> server_set ob \<and>
          (\<exists>p. p \<notin> insert monitor_pd (server_set ob) \<and> has_rw_cap s p x \<and> taint_of t p \<subseteq> o_label ob)"
      proof (cases w)
        case True
        then have "?h \<notin> server_set ob" "M' \<subseteq> server_set ob" "taint_of t ?h \<subseteq> o_label ob"
          unfolding w_def taint by auto
        then show ?thesis using True had' buffer(1) kind(1) by auto
      next
        case False
        have "M' \<subseteq> M" by (auto simp: M'_def)
        then show ?thesis using False d by auto
      qed
    qed (use P Q in blast)+
    ultimately show ?thesis by simp
  next
    case (tool b)
    define q where "q = (if Write \<in> r \<and> \<not> has_badge_right u x b Write
        then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_queue ob') else o_queue ob')"
    define i where "i = (if Call \<in> r \<and> \<not> has_badge_right u x b Call
        then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_inflight ob') else o_inflight ob')"
    define P' where "P' = (\<lambda>m. P m \<and> (Write \<in> r \<and> \<not> has_badge_right u x b Write \<longrightarrow> fst m \<noteq> b))"
    define Q' where "Q' = (\<lambda>m. Q m \<and> (Call \<in> r \<and> \<not> has_badge_right u x b Call \<longrightarrow> fst m \<noteq> b))"
    have f: "(\<lambda>(b', _, _). b' \<noteq> b) = (\<lambda>m::badge \<times> pd_id \<times> string. fst m \<noteq> b)" by auto
    have "q = filter P' (o_queue ob)" "i = filter Q' (o_inflight ob)"
      unfolding q_def i_def kind(5,6) f P'_def Q'_def filter_filter
      by (cases "Write \<in> r \<and> \<not> has_badge_right u x b Write", simp_all only: if_True if_False simp_thms)
        (cases "Call \<in> r \<and> \<not> has_badge_right u x b Call", simp_all only: if_True if_False simp_thms)
    then have o': "ob'\<lparr>o_queue := q, o_inflight := i\<rparr> = ob\<lparr>o_mapped := M, o_contents := d,
        o_queue := filter P' (o_queue ob), o_inflight := filter Q' (o_inflight ob)\<rparr>"
      unfolding o(1) by simp
    have "m_objects (cleanup_one v r u) x = Some (ob'\<lparr>o_queue := q, o_inflight := i\<rparr>)"
    proof -
      have a: "(o_kind ob' = Buffer \<and> (Read \<in> r \<or> Write \<in> r)) = False"
          "((o_kind ob' = Tool \<or> o_kind ob' = Sanitiser) \<and> (Write \<in> r \<or> Call \<in> r)) = True"
        using tool(1,2) by auto
      show ?thesis unfolding cleanup_one_def Let_def v ob' option.case tool(3) a if_True if_False q_def i_def
        by simp
    qed
    moreover have "swept_to s t x ob (ob'\<lparr>o_queue := q, o_inflight := i\<rparr>)"
      unfolding swept_to_def
    proof (intro exI conjI)
      show "\<forall>b' p e. (b', p, e) \<in> set (o_queue ob) \<and> \<not> P' (b', p, e) \<longrightarrow> \<not> has_badge_right t x b' Write"
        using P rights unfolding P'_def by fastforce
      show "\<forall>b' p e. (b', p, e) \<in> set (o_inflight ob) \<and> \<not> Q' (b', p, e) \<longrightarrow> \<not> has_badge_right t x b' Call"
        using Q rights unfolding Q'_def by fastforce
    qed (rule o' o(2) d)+
    ultimately show ?thesis by blast
  next
    case none
    then have "cleanup_one v r u = u"
      using ob' v unfolding cleanup_one_def Let_def by (cases "c_badge v") auto
    then show ?thesis using ob' sw by auto
  qed
qed

lemma cleanup_other: "c_obj v \<noteq> x \<Longrightarrow> m_objects (cleanup_one v r u) x = m_objects u x"
  by (auto simp: cleanup_one_def Let_def split: option.split)

lemma cleanup_absent: "m_objects u x = None \<Longrightarrow> m_objects (cleanup_one v r u) x = None"
  by (auto simp: cleanup_one_def Let_def split: option.split)

lemma trims_cleanup:
  assumes "trims s t u" "ahead u t"
    and had: "r \<inter> {Read, Write} \<noteq> {} \<Longrightarrow> c_holder v \<noteq> monitor_pd \<and> has_rw_cap s (c_holder v) (c_obj v)"
  shows "trims s t (cleanup_one v r u)"
  unfolding trims_def
proof
  fix x
  have rel: "rel_option (swept_to s t x) (m_objects s x) (m_objects u x)" using assms(1) by (simp add: trims_def)
  show "rel_option (swept_to s t x) (m_objects s x) (m_objects (cleanup_one v r u) x)"
  proof (cases "m_objects u x")
    case None
    then show ?thesis using rel cleanup_absent[OF None] by simp
  next
    case (Some ob')
    then obtain ob where ob: "m_objects s x = Some ob" "swept_to s t x ob ob'"
      using rel by (auto simp: option_rel_Some2)
    show ?thesis
    proof (cases "c_obj v = x")
      case True
      have "\<exists>ob''. m_objects (cleanup_one v r u) x = Some ob'' \<and> swept_to s t x ob ob''"
        by (rule swept_to_cleanup[OF ob(2) Some assms(2) True]) (use had True in blast)
      then show ?thesis using ob(1) by auto
    next
      case False
      then show ?thesis using cleanup_other rel by simp
    qed
  qed
qed

lemma ahead_cong: "ahead u t \<Longrightarrow> m_caps w = m_caps u \<Longrightarrow> m_next_id w = m_next_id u \<Longrightarrow> m_pds w = m_pds u \<Longrightarrow> ahead w t"
  using has_badge_cong[of w u] taint_of_cong[of w u] unfolding ahead_def by simp

lemma trims_cleanups:
  "\<lbrakk> trims s t u; ahead u t;
     \<And>v r. (v, r) \<in> set vs \<Longrightarrow> r \<inter> {Read, Write} \<noteq> {} \<Longrightarrow> c_holder v \<noteq> monitor_pd \<and> has_rw_cap s (c_holder v) (c_obj v) \<rbrakk>
   \<Longrightarrow> trims s t (cleanups vs u)"
proof (induction vs arbitrary: u)
  case (Cons a vs)
  obtain v r where a: "a = (v, r)" by (cases a)
  have "trims s t (cleanup_one v r u)" using trims_cleanup[OF Cons.prems(1,2)] Cons.prems(3) a by auto
  moreover have "ahead (cleanup_one v r u) t" using ahead_cong[OF Cons.prems(2)] by simp
  ultimately show ?case unfolding a cleanups_simps using Cons.IH Cons.prems(3) by auto
qed simp

text \<open>The clean-up of the reference semantics does exactly what the flow system says.\<close>

text \<open>A right that no capability in the same place still has was lost.\<close>

lemma lostI:
  assumes s: "base_inv s" and st: "settled s t" and c: "m_caps s cid = Some c" "r \<in> c_rights c"
    and no: "\<And>c'. \<lbrakk> m_caps t cid = Some c'; c_obj c' = c_obj c; c_holder c' = c_holder c; c_badge c' = c_badge c \<rbrakk>
      \<Longrightarrow> r \<notin> c_rights c'"
  shows "r \<in> lost c t"
proof -
  have "r \<notin> c_rights c'" if c': "m_caps t cid = Some c'" for c'
    using no[OF c'] caps_fewerD[OF settledD(3)[OF st] c'] c(1) by (auto simp: fewer_def)
  then show ?thesis using c(2) cap_id[OF base_invD(1)[OF s] c(1)] by (auto simp: lost_def split: option.split)
qed

lemma see_settle:
  assumes s: "base_inv s" "plain s" and t: "plain t"
    and msgs: "messages_ok (cfg s) (see s h)"
    and st: "settled s t" and trims: "trims s t t"
    and slots: "\<And>p. next_slot t p = next_slot s p"
  shows "see t h = settle (cfg s) (see s h) ((see s h)\<lparr>y_taint := taint_of t, y_caps := see_caps (m_caps t)\<rparr>)"
    (is "_ = settle ?g ?s ?t")
proof -
  note base_t = settledD(1)[OF st]
  note wf = base_invD(1)[OF s(1)] and wf_t = base_invD(1)[OF base_t]
  have caps: "y_caps ?t = y_caps (see t h)" by simp
  have holds: "(\<exists>q. holds ?t q x b r) \<longleftrightarrow> has_badge_right t x b r" for x b r
    using holds_see[OF wf_t t, of h x b r] caps unfolding holds_def by simp
  have cl: "client ?g ?t x p \<longleftrightarrow> client (cfg t) (see t h) x p" for x p
  proof -
    have "rel_option (swept_to s t x) (m_objects s x) (m_objects t x)" using trims by (simp add: trims_def)
    then have "g_kind (cfg t) x = g_kind ?g x \<and> g_server (cfg t) x = g_server ?g x"
      by (cases rule: option.rel_cases) (auto simp: cfg_def obj_field_def swept_to_def)
    then show ?thesis unfolding client_def by simp
  qed
  have obj: "obj_field t '''' o_contents x = y_mem (settle ?g ?s ?t) x \<and>
      obj_field t [] o_queue x = y_queue (settle ?g ?s ?t) x \<and>
      obj_field t [] o_inflight x = y_calls (settle ?g ?s ?t) x \<and>
      obj_field t [] o_received x = obj_field s [] o_received x \<and>
      obj_field t '''' o_response x = obj_field s '''' o_response x \<and>
      obj_field t {} o_badges x = obj_field s {} o_badges x" for x
  proof (cases "m_objects s x")
    case None
    then have n: "m_objects t x = None" using trims unfolding trims_def by (metis option.rel_cases option.distinct(1))
    have "\<not> client ?g ?s x p" for p using client_see[OF s(1)] None by simp
    then have "y_mem (settle ?g ?s ?t) x = ''''" using None by (simp add: settle_def obj_field_def)
    then show ?thesis using None n by (simp add: obj_field_def settle_def)
  next
    case (Some ob)
    then obtain ob' where ob': "m_objects t x = Some ob'" "swept_to s t x ob ob'"
      using trims unfolding trims_def by (metis option_rel_Some1)
    obtain M d P Q where o: "ob' = ob\<lparr>o_mapped := M, o_contents := d, o_queue := filter P (o_queue ob),
          o_inflight := filter Q (o_inflight ob)\<rparr>" "M \<subseteq> o_mapped ob"
      and P: "\<And>b p e. (b, p, e) \<in> set (o_queue ob) \<Longrightarrow> \<not> P (b, p, e) \<Longrightarrow> \<not> has_badge_right t x b Write"
      and Q: "\<And>b p e. (b, p, e) \<in> set (o_inflight ob) \<Longrightarrow> \<not> Q (b, p, e) \<Longrightarrow> \<not> has_badge_right t x b Call"
      and d: "d = o_contents ob \<or> d = '''' \<and> o_kind ob = Buffer \<and> M \<subseteq> server_set ob \<and>
          (\<exists>p. p \<notin> insert monitor_pd (server_set ob) \<and> has_rw_cap s p x \<and> taint_of t p \<subseteq> o_label ob)"
      using ob'(2) unfolding swept_to_def by blast
    have srv: "server_set ob' = server_set ob" unfolding o(1) by (simp add: server_set_def)
    have gone: "b \<notin> fst ` set (f ob')"
      if m: "has_badge_right s x b r" "\<not> has_badge_right t x b r"
        and k: "o_kind ob = Tool" and f: "f = o_queue \<and> r = Write \<or> f = o_inflight \<and> r = Call" for b r f
    proof -
      obtain cid c where c: "m_caps s cid = Some c" "c_obj c = x" "c_badge c = Some b" "r \<in> c_rights c"
        using m(1) has_badge_right_iff[OF wf_bounded[OF wf]] by blast
      have "r \<in> lost c t"
      proof (rule lostI[OF s(1) st c(1,4)])
        show "r \<notin> c_rights c'" if "m_caps t cid = Some c'" "c_obj c' = c_obj c" "c_badge c' = c_badge c" for c'
          using m(2) c(2,3) that has_badge_right_iff[OF wf_bounded[OF wf_t]] by metis
      qed
      moreover have "cleaned c t" using st c(1) unfolding settled_def by blast
      ultimately show ?thesis using ob'(1) c(2,3) m(2) k f o(1) unfolding cleaned_def by auto
    qed
    have msg: "(b, p, e) \<in> set (o_queue ob) \<Longrightarrow> o_kind ob = Tool \<and> has_badge_right s x b Write"
      and msg': "(b, p, e) \<in> set (o_inflight ob) \<Longrightarrow> o_kind ob = Tool \<and> has_badge_right s x b Call" for b p e
    proof -
      have "g_kind ?g x = Some (o_kind ob)" "y_queue ?s x = o_queue ob" "y_calls ?s x = o_inflight ob"
        using Some by (simp_all add: cfg_def obj_field_def)
      then show "(b, p, e) \<in> set (o_queue ob) \<Longrightarrow> o_kind ob = Tool \<and> has_badge_right s x b Write"
        "(b, p, e) \<in> set (o_inflight ob) \<Longrightarrow> o_kind ob = Tool \<and> has_badge_right s x b Call"
        using msgs unfolding messages_ok_def holds_see[OF wf s(2)] by (metis option.inject)+
    qed
    have q: "filter P (o_queue ob) = filter (\<lambda>(b, _, _). has_badge_right t x b Write) (o_queue ob)"
    proof (rule filter_cong[OF refl], clarify)
      fix b p e assume m: "(b, p, e) \<in> set (o_queue ob)"
      have "\<not> P (b, p, e)" if "\<not> has_badge_right t x b Write"
      proof
        assume "P (b, p, e)"
        then have "b \<in> fst ` set (o_queue ob')" using m unfolding o(1) by force
        then show False using gone[of b Write o_queue] msg[OF m] that by blast
      qed
      then show "P (b, p, e) = has_badge_right t x b Write" using P[OF m] by blast
    qed
    have i: "filter Q (o_inflight ob) = filter (\<lambda>(b, _, _). has_badge_right t x b Call) (o_inflight ob)"
    proof (rule filter_cong[OF refl], clarify)
      fix b p e assume m: "(b, p, e) \<in> set (o_inflight ob)"
      have "\<not> Q (b, p, e)" if "\<not> has_badge_right t x b Call"
      proof
        assume "Q (b, p, e)"
        then have "b \<in> fst ` set (o_inflight ob')" using m unfolding o(1) by force
        then show False using gone[of b Call o_inflight] msg'[OF m] that by blast
      qed
      then show "Q (b, p, e) = has_badge_right t x b Call" using Q[OF m] by blast
    qed
    let ?W = "(\<exists>p. client ?g ?s x p \<and> taint_of t p \<subseteq> o_label ob) \<and> (\<forall>p. \<not> client ?g ?t x p)"
    have mem: "d = (if ?W then '''' else o_contents ob)"
    proof (cases ?W)
      case True
      then obtain p where p: "client ?g ?s x p" "taint_of t p \<subseteq> o_label ob" by blast
      have B: "o_kind ob = Buffer" "p \<notin> server_set ob" "has_rw_cap s p x" "p \<noteq> monitor_pd"
        using p(1) client_see[OF s(1)] Some by auto
      have none: "\<not> client (cfg t) (see t h) x q" for q using True cl by blast
      obtain cid c y where c: "m_caps s cid = Some c" "c_holder c = p" "c_obj c = x" "y \<in> c_rights c"
        "y = Read \<or> y = Write"
        using B(3) has_rw_cap_iff[OF wf_bounded[OF wf]] by blast
      have no: "\<not> has_rw_cap t p x"
        using none[of p] client_see[OF base_t] ob'(1) o(1) B srv by auto
      have "y \<in> lost c t"
      proof (rule lostI[OF s(1) st c(1,4)])
        show "y \<notin> c_rights c'" if "m_caps t cid = Some c'" "c_obj c' = c_obj c" "c_holder c' = c_holder c" for c'
          using no c(2,3,5) that has_rw_cap_iff[OF wf_bounded[OF wf_t]] by metis
      qed
      moreover have "cleaned c t" using st c(1) unfolding settled_def by blast
      moreover have "o_mapped ob' \<subseteq> server_set ob'"
      proof
        fix q assume q: "q \<in> o_mapped ob'"
        have "o_kind ob' = Buffer" using B(1) unfolding o(1) by simp
        from client_mapped[OF base_t ob'(1) this, of h q] none[of q]
        have "q = monitor_pd \<or> q \<in> server_set ob'" using q by blast
        moreover have "monitor_pd \<notin> o_mapped ob' - server_set ob'" using t ob'(1) unfolding plain_def by blast
        ultimately show "q \<in> server_set ob'" using q by blast
      qed
      ultimately have "o_contents ob' = ''''"
        using ob'(1) c B p(2) srv o(1) unfolding cleaned_def by auto
      then show ?thesis using True o(1) by simp
    next
      case False
      have "d = o_contents ob"
      proof (rule ccontr)
        assume "d \<noteq> o_contents ob"
        then obtain p where p: "o_kind ob = Buffer" "M \<subseteq> server_set ob" "p \<notin> server_set ob" "p \<noteq> monitor_pd"
          "has_rw_cap s p x" "taint_of t p \<subseteq> o_label ob" using d by blast
        have "client ?g ?s x p" using p Some client_see[OF s(1)] by auto
        moreover have "\<not> client (cfg t) (see t h) x q" for q
          using client_mapped[OF base_t ob'(1)] p(1,2) o(1) srv by auto
        ultimately show False using False p(6) cl by blast
      qed
      then show ?thesis unfolding if_not_P[OF False] .
    qed
    have lab: "g_label ?g x = o_label ob" using Some by (simp add: cfg_def obj_field_def)
    have T: "y_taint ?t = taint_of t" "y_mem ?t x = o_contents ob" "y_queue ?t x = o_queue ob"
        "y_calls ?t x = o_inflight ob"
      using Some by (simp_all add: obj_field_def)
    have "y_mem (settle ?g ?s ?t) x = d"
      by (simp only: mem settle_mem lab T)
    moreover have "y_queue (settle ?g ?s ?t) x = filter P (o_queue ob)"
        "y_calls (settle ?g ?s ?t) x = filter Q (o_inflight ob)"
      by (simp_all only: q i settle_queue settle_calls T holds)
    ultimately show ?thesis using Some ob'(1) o(1) by (simp add: obj_field_def)
  qed
  show ?thesis
  proof (rule sys.equality)
    show "y_mem (see t h) = y_mem (settle ?g ?s ?t)" "y_queue (see t h) = y_queue (settle ?g ?s ?t)"
        "y_calls (see t h) = y_calls (settle ?g ?s ?t)"
      using obj by (simp_all only: see_simps fun_eq_iff simp_thms)
    show "y_recv (see t h) = y_recv (settle ?g ?s ?t)" "y_resp (see t h) = y_resp (settle ?g ?s ?t)"
        "y_badges (see t h) = y_badges (settle ?g ?s ?t)"
      using obj by (simp_all add: settle_def fun_eq_iff)
  qed (simp_all add: settle_def slots fun_eq_iff)
qed

section \<open>Small changes of state\<close>

lemma kcap_of_fields [simp]:
  "k_obj (kcap_of K cid c) = c_obj c" "k_rights (kcap_of K cid c) = c_rights c"
  "k_issued (kcap_of K cid c) = c_issued c" "k_badge (kcap_of K cid c) = c_badge c"
  "k_line (kcap_of K cid c) = line_of K cid"
  by (simp_all add: kcap_of_def)

lemma see_cong:
  assumes "m_caps t = m_caps s" "taint_of t = taint_of s" "\<And>p. next_slot t p = next_slot s p"
    "\<And>x. rel_option (\<lambda>ob ob'. o_contents ob' = o_contents ob \<and> o_received ob' = o_received ob \<and>
      o_response ob' = o_response ob \<and> o_badges ob' = o_badges ob \<and> o_queue ob' = o_queue ob \<and>
      o_inflight ob' = o_inflight ob) (m_objects s x) (m_objects t x)"
  shows "see t h = see s h"
proof -
  have "obj_field t z f x = obj_field s z f x"
    if "f \<in> {o_contents, o_response}" for z x and f :: "obj_state \<Rightarrow> string"
    using assms(4)[of x] that by (cases rule: option.rel_cases) (auto simp: obj_field_def)
  moreover have "obj_field t z o_received x = obj_field s z o_received x"
    "obj_field t zb o_badges x = obj_field s zb o_badges x"
    "obj_field t zq o_queue x = obj_field s zq o_queue x"
    "obj_field t zq o_inflight x = obj_field s zq o_inflight x" for z zb zq x
    using assms(4)[of x] by (cases rule: option.rel_cases, auto simp: obj_field_def)+
  ultimately show ?thesis by (intro sys.equality ext) (simp_all add: assms(1-3))
qed

lemma see_ensure [simp]: "see (ensure_pd p s) h = see s h"
proof (rule see_cong)
  show "taint_of (ensure_pd p s) = taint_of s" "next_slot (ensure_pd p s) q = next_slot s q" for q
    by (rule taint_of_ensure next_slot_ensure)+
qed (simp_all add: option.rel_refl)

lemma cfg_cong: "m_objects t = m_objects s \<Longrightarrow> cfg t = cfg s"
  by (simp add: cfg_def obj_field_def sink_of_def fun_eq_iff cong: option.case_cong)

lemma see_use_badge:
  "m_objects s x = Some ob \<Longrightarrow> see (use_badge x b s) h = use_kbadge x b (see s h)"
  by (rule sys.equality)
    (auto simp: use_badge_def use_kbadge_def obj_field_def fun_eq_iff taint_of_def next_slot_def)

section \<open>Issuing a capability\<close>

lemma see_caps_add:
  assumes s: "wf_state s" and t: "wf_state t"
    and caps: "m_caps t = (m_caps s)(n \<mapsto> c)" and n: "m_caps s n = None" and p: "c_holder c \<noteq> monitor_pd"
  shows "see_caps (m_caps t) = (see_caps (m_caps s))
    (c_holder c := (see_caps (m_caps s) (c_holder c))(c_slot c \<mapsto> kcap_of (m_caps t) n c))"
proof (rule see_caps_eqI[OF t])
  fix p k d
  have line: "kcap_of (m_caps t) cid e = kcap_of (m_caps s) cid e" if e: "m_caps s cid = Some e" for cid e
  proof -
    have "line_of (m_caps t) cid = line_of (m_caps s) cid"
      by (rule line_of_cong[OF s _ e]) (use n caps in auto)
    then show ?thesis by (simp add: kcap_of_def)
  qed
  have unique: "slot_of e \<noteq> slot_of c" if e: "m_caps s cid = Some e" for cid e
  proof
    assume a: "slot_of e = slot_of c"
    have ne: "cid \<noteq> n" using e n by auto
    have "m_caps t cid = Some e" "m_caps t n = Some c" using e ne caps by simp_all
    then have "at_slot (m_caps t) (slot_of c) cid" "at_slot (m_caps t) (slot_of c) n"
      using a p by (auto simp: at_slot_def slot_of_def)
    then show False using at_slot_unique[OF t] ne by blast
  qed
  show "((see_caps (m_caps s)) (c_holder c := (see_caps (m_caps s) (c_holder c))(c_slot c \<mapsto> kcap_of (m_caps t) n c))) p k
      = Some d \<longleftrightarrow> p \<noteq> monitor_pd \<and>
      (\<exists>cid e. m_caps t cid = Some e \<and> slot_of e = (p, k) \<and> d = kcap_of (m_caps t) cid e)" (is "?l \<longleftrightarrow> ?r")
  proof (cases "(p, k) = slot_of c")
    case True
    have "?r \<longleftrightarrow> d = kcap_of (m_caps t) n c"
    proof
      assume ?r
      then obtain cid e where e: "m_caps t cid = Some e" "slot_of e = (p, k)" "d = kcap_of (m_caps t) cid e" by blast
      have "cid = n" using e(1,2) caps unique True by (metis fun_upd_apply)
      then show "d = kcap_of (m_caps t) n c" using e caps by simp
    next
      assume "d = kcap_of (m_caps t) n c"
      then show ?r using caps True p by (auto simp: slot_of_def)
    qed
    then show ?thesis using True by (auto simp: slot_of_def)
  next
    case False
    have "?r \<longleftrightarrow> p \<noteq> monitor_pd \<and> (\<exists>cid e. m_caps s cid = Some e \<and> slot_of e = (p, k) \<and> d = kcap_of (m_caps s) cid e)"
      using caps False n line by (metis fun_upd_apply option.distinct(1) option.inject)
    moreover have "?l \<longleftrightarrow> see_caps (m_caps s) p k = Some d" using False by (auto simp: slot_of_def)
    ultimately show ?thesis using see_caps_iff[OF s] by simp
  qed
qed

lemma see_new_cap:
  assumes s: "wf_state s" and t: "wf_state (snd (new_cap p x R b pid s))"
    and p: "p \<noteq> monitor_pd" "m_pds s p \<noteq> None" and d: "m_caps s pid = Some d"
  shows "see (snd (new_cap p x R b pid s)) h = add_kcap p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = b,
    k_line = (if c_holder d = monitor_pd then [] else (slot_of d, c_issued d) # line_of (m_caps s) pid)\<rparr> (see s h)"
proof -
  let ?t = "snd (new_cap p x R b pid s)"
  let ?n = "m_next_id s"
  define c where "c = \<lparr>c_id = ?n, c_slot = next_slot s p, c_holder = p, c_obj = x, c_rights = R,
    c_issued = R, c_badge = b, c_parent = Some pid\<rparr>"
  obtain pd where pd: "m_pds s p = Some pd" using p(2) by blast
  have f: "m_caps ?t = (m_caps s)(?n \<mapsto> c)" "m_objects ?t = m_objects s"
    "m_pds ?t = (m_pds s)(p \<mapsto> pd\<lparr>p_slots := Suc (p_slots pd)\<rparr>)"
    using pd by (simp_all add: new_cap_def use_slot_def c_def Let_def)
  have n: "m_caps s ?n = None" using cap_fresh[OF s] .
  then have pid: "pid \<noteq> ?n" using d by auto
  have "line_of (m_caps ?t) pid = line_of (m_caps s) pid"
    by (rule line_of_cong[OF s _ d]) (use n f(1) in auto)
  then have k: "line_of (m_caps ?t) ?n =
      (if c_holder d = monitor_pd then [] else (slot_of d, c_issued d) # line_of (m_caps s) pid)"
    using line_of_step[OF t, of ?n c pid d] f(1) pid d by (simp add: c_def)
  have "see_caps (m_caps ?t) = (see_caps (m_caps s))(p := (see_caps (m_caps s) p)(next_slot s p \<mapsto> kcap_of (m_caps ?t) ?n c))"
    using see_caps_add[OF s t f(1) n] p(1) by (simp add: c_def)
  moreover have "taint_of ?t = taint_of s" by (rule ext) (simp add: taint_of_def f(3) pd)
  moreover have "next_slot ?t q = (if q = p then Suc (next_slot s p) else next_slot s q)" for q
    using f(3) pd by (simp add: next_slot_def)
  ultimately show ?thesis
    using p(1) k f(2)
    by (intro sys.equality) (auto simp: add_kcap_def obj_field_def fun_eq_iff kcap_of_def c_def)
qed

lemma see_map_buffer: "see (map_buffer_if_rw p x R s) h = see s h"
  by (rule see_cong)
    (auto simp: map_buffer_if_rw_def taint_of_def next_slot_def option.rel_refl option_rel_Some1 split: option.split)

lemma see_issue:
  assumes "wf_state s" "wf_state (snd (new_cap p x R b pid s))"
    "p \<noteq> monitor_pd" "m_pds s p \<noteq> None" "m_caps s pid = Some d"
  shows "see (issue p x R b pid s) h = add_kcap p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = b,
    k_line = (if c_holder d = monitor_pd then [] else (slot_of d, c_issued d) # line_of (m_caps s) pid)\<rparr> (see s h)"
  unfolding issue_def see_map_buffer by (rule see_new_cap[OF assms])

section \<open>Taking a buffer back\<close>

lemma line_of_same:
  assumes "\<And>a. rel_option (\<lambda>c c'. c_parent c' = c_parent c \<and> c_holder c' = c_holder c \<and>
      c_slot c' = c_slot c \<and> c_issued c' = c_issued c) (K a) (K' a)"
  shows "line_of K' cid = line_of K cid"
proof (induction cid rule: less_induct)
  case (less cid)
  have a: "K' a = None \<longleftrightarrow> K a = None" for a using assms[of a] by (cases rule: option.rel_cases) auto
  have b: "c_parent c' = c_parent c \<and> c_holder c' = c_holder c \<and> slot_of c' = slot_of c \<and> c_issued c' = c_issued c"
    if "K a = Some c" "K' a = Some c'" for a c c'
    using assms[of a] that by (simp add: slot_of_def)
  show ?case
  proof (cases "K cid")
    case None then show ?thesis using a[of cid] by (subst (1 2) line_of.simps) simp
  next
    case (Some c)
    then obtain c' where c': "K' cid = Some c'" using a[of cid] by auto
    show ?thesis
    proof (cases "c_parent c")
      case None then show ?thesis using b[OF Some c'] Some c' by (subst (1 2) line_of.simps) simp
    next
      case p: (Some pid)
      show ?thesis
      proof (cases "K pid")
        case None then show ?thesis using a[of pid] b[OF Some c'] Some c' p by (subst (1 2) line_of.simps) simp
      next
        case d: (Some d)
        then obtain d' where d': "K' pid = Some d'" using a[of pid] by auto
        show ?thesis using b[OF Some c'] b[OF d d'] Some c' p d d' less.IH[of pid]
          by (subst (1 2) line_of.simps) simp
      qed
    qed
  qed
qed

lemma see_change_client:
  assumes s: "wf_state s" and t: "wf_state (change_client x p s)" and ob: "m_objects s x = Some ob"
  shows "see (change_client x p s) h = take_back (cfg s) x p (see s h)"
proof -
  let ?t = "change_client x p s"
  let ?lose = "\<lambda>c. if c_obj c = x \<and> c_holder c \<notin> insert monitor_pd (insert p (server_set ob))
    then c\<lparr>c_rights := {}\<rparr> else c"
  have f: "m_caps ?t = (\<lambda>cid. map_option ?lose (m_caps s cid))" "m_pds ?t = m_pds s"
    "m_objects ?t = (m_objects s)(x \<mapsto> ob\<lparr>o_mapped := o_mapped ob \<inter> insert p (server_set ob), o_contents := ''''\<rparr>)"
    using ob by (simp_all add: change_client_def Let_def)
  have line: "line_of (m_caps ?t) cid = line_of (m_caps s) cid" for cid
    unfolding f(1) by (rule line_of_same) (simp add: option.rel_map option.rel_refl)
  have caps: "see_caps (m_caps ?t) = y_caps (take_back (cfg s) x p (see s h))"
  proof (rule see_caps_eqI[OF t])
    fix q k d
    have srv: "g_server (cfg s) x \<noteq> Some q \<longleftrightarrow> q \<notin> server_set ob"
      using ob by (auto simp: cfg_def obj_field_def server_set_def split: option.split)
    show "y_caps (take_back (cfg s) x p (see s h)) q k = Some d \<longleftrightarrow> q \<noteq> monitor_pd \<and>
        (\<exists>cid c. m_caps ?t cid = Some c \<and> slot_of c = (q, k) \<and> d = kcap_of (m_caps ?t) cid c)" (is "?l \<longleftrightarrow> ?r")
    proof -
      have "?l \<longleftrightarrow> (\<exists>e. see_caps (m_caps s) q k = Some e \<and>
          d = (if k_obj e = x \<and> q \<noteq> p \<and> q \<notin> server_set ob then e\<lparr>k_rights := {}\<rparr> else e))"
        by (cases "see_caps (m_caps s) q k") (simp_all add: take_back_def srv eq_commute[of d] del: if_split)
      also have "\<dots> \<longleftrightarrow> q \<noteq> monitor_pd \<and> (\<exists>cid c. m_caps s cid = Some c \<and> slot_of c = (q, k) \<and>
          d = (if c_obj c = x \<and> q \<noteq> p \<and> q \<notin> server_set ob
            then (kcap_of (m_caps s) cid c)\<lparr>k_rights := {}\<rparr> else kcap_of (m_caps s) cid c))"
      proof -
        define F where "F = (\<lambda>e::kcap. if k_obj e = x \<and> q \<noteq> p \<and> q \<notin> server_set ob then e\<lparr>k_rights := {}\<rparr> else e)"
        have F: "F (kcap_of (m_caps s) cid c) = (if c_obj c = x \<and> q \<noteq> p \<and> q \<notin> server_set ob
            then (kcap_of (m_caps s) cid c)\<lparr>k_rights := {}\<rparr> else kcap_of (m_caps s) cid c)" for cid c
          unfolding F_def by simp
        have "(\<exists>e. see_caps (m_caps s) q k = Some e \<and> d = F e) \<longleftrightarrow> q \<noteq> monitor_pd \<and>
            (\<exists>cid c. m_caps s cid = Some c \<and> slot_of c = (q, k) \<and> d = F (kcap_of (m_caps s) cid c))"
          unfolding see_caps_iff[OF s] by blast
        then show ?thesis unfolding F unfolding F_def .
      qed
      also have "\<dots> \<longleftrightarrow> q \<noteq> monitor_pd \<and> (\<exists>cid c. m_caps s cid = Some c \<and> slot_of (?lose c) = (q, k) \<and>
          d = kcap_of (m_caps ?t) cid (?lose c))"
      proof -
        define L :: "cap \<Rightarrow> cap" where "L = ?lose"
        have L: "slot_of (L c) = slot_of c" for c by (simp add: slot_of_def L_def)
        have eq: "kcap_of (m_caps ?t) cid (L c) = (if c_obj c = x \<and> q \<noteq> p \<and> q \<notin> server_set ob
            then (kcap_of (m_caps s) cid c)\<lparr>k_rights := {}\<rparr> else kcap_of (m_caps s) cid c)"
          if "slot_of c = (q, k)" "q \<noteq> monitor_pd" for cid c
          using that unfolding kcap_of_def line L_def by (auto simp: slot_of_def)
        have "(m_caps s cid = Some c \<and> slot_of c = (q, k) \<and>
            d = (if c_obj c = x \<and> q \<noteq> p \<and> q \<notin> server_set ob
              then (kcap_of (m_caps s) cid c)\<lparr>k_rights := {}\<rparr> else kcap_of (m_caps s) cid c)) \<longleftrightarrow>
            (m_caps s cid = Some c \<and> slot_of (L c) = (q, k) \<and> d = kcap_of (m_caps ?t) cid (L c))"
          if "q \<noteq> monitor_pd" for cid c
          unfolding L using eq[OF _ that] by (simp only: cong: conj_cong)
        then show ?thesis by (cases "q = monitor_pd") (simp_all only: simp_thms L_def)
      qed
      also have "\<dots> \<longleftrightarrow> ?r" unfolding f(1) by (auto simp: map_option_case split: option.splits)
      finally show ?thesis .
    qed
  qed
  show ?thesis
  proof (rule sys.equality)
    show "y_caps (see ?t h) = y_caps (take_back (cfg s) x p (see s h))" using caps by simp
  qed (use f(2,3) ob in \<open>auto simp: take_back_def taint_of_def next_slot_def obj_field_def fun_eq_iff\<close>)
qed

section \<open>Losing rights\<close>

lemma cfg_same:
  assumes "\<And>x. rel_option (\<lambda>ob ob'. o_kind ob' = o_kind ob \<and> o_label ob' = o_label ob \<and>
    o_clearance ob' = o_clearance ob \<and> o_server ob' = o_server ob \<and> o_sink ob' = o_sink ob \<and>
    o_filter ob' = o_filter ob \<and> o_answer ob' = o_answer ob) (m_objects s x) (m_objects t x)" (is "\<And>x. rel_option ?same _ _")
  shows "cfg t = cfg s"
proof -
  have none: "m_objects t x = None \<longleftrightarrow> m_objects s x = None" for x
    using assms[of x] by (cases rule: option.rel_cases) auto
  have sink: "sink_of t ob' = sink_of s ob" if "?same ob ob'" for ob ob'
    using that none by (auto simp: sink_of_def split: option.split)
  have "map_option o_kind (m_objects t x) = map_option o_kind (m_objects s x) \<and>
      obj_field t {} o_label x = obj_field s {} o_label x \<and>
      obj_field t (Some {}) eff_clearance x = obj_field s (Some {}) eff_clearance x \<and>
      obj_field t None o_server x = obj_field s None o_server x \<and>
      obj_field t None (sink_of t) x = obj_field s None (sink_of s) x \<and>
      obj_field t (\<lambda>r _. r) o_answer x = obj_field s (\<lambda>r _. r) o_answer x" for x
  proof (cases "m_objects s x")
    case None then show ?thesis using none[of x] by (simp add: obj_field_def)
  next
    case (Some ob)
    then obtain ob' where ob': "m_objects t x = Some ob'" "?same ob ob'"
      using assms[of x] by (auto simp: option_rel_Some1)
    have "eff_clearance ob' = eff_clearance ob" using ob'(2) by (auto simp: eff_clearance_def split: option.split)
    then show ?thesis using Some ob' sink[OF ob'(2)] by (simp add: obj_field_def)
  qed
  then show ?thesis unfolding cfg_def by (simp add: fun_eq_iff)
qed

lemma cfg_trims: "trims s f t \<Longrightarrow> cfg t = cfg s"
  unfolding trims_def by (rule cfg_same, drule spec, erule option.rel_mono_strong) (auto simp: swept_to_def)

lemma plain_loss:
  assumes "plain s" "caps_fewer s t" "trims s f t"
  shows "plain t"
proof -
  have "c_badge c = None" if a: "m_caps t cid = Some c" "c_holder c = monitor_pd" for cid c
  proof -
    obtain d where "m_caps s cid = Some d" "fewer d c" using caps_fewerD[OF assms(2) a(1)] .
    then show ?thesis using assms(1) a(2) unfolding plain_def fewer_def by metis
  qed
  moreover have "monitor_pd \<notin> o_mapped ob' - server_set ob'" if ob': "m_objects t x = Some ob'" for x ob'
  proof -
    obtain ob where ob: "m_objects s x = Some ob" "swept_to s f x ob ob'" using trimsE[OF assms(3) ob'] .
    then have "o_mapped ob' \<subseteq> o_mapped ob" "server_set ob' = server_set ob"
      unfolding swept_to_def by (auto simp: server_set_def)
    then show ?thesis using ob(1) assms(1) unfolding plain_def by blast
  qed
  ultimately show ?thesis unfolding plain_def by blast
qed

lemma see_loss:
  assumes core: "core_inv s" "plain s" and msgs: "messages_ok (cfg s) (see s h)"
    and loss: "loss s K vs" and t: "t = cleanups vs (s\<lparr>m_caps := K\<rparr>)"
    and vs: "\<And>v r. (v, r) \<in> set vs \<Longrightarrow> c_holder v \<noteq> monitor_pd \<and>
      (\<exists>cid c. m_caps s cid = Some c \<and> c_holder c = c_holder v \<and> c_obj c = c_obj v \<and> r \<subseteq> c_rights c)"
  shows "see t h = settle (cfg s) (see s h) ((see s h)\<lparr>y_caps := see_caps K\<rparr>)" "plain t" "base_inv t" "cfg t = cfg s"
proof -
  note base = core_base[OF core(1)]
  have st: "settled s t" by (rule settled_loss[OF base settled_refl[OF base] loss t])
  have same: "m_caps t = K" "m_pds t = m_pds s" using t by simp_all
  have trims: "trims s t t"
    unfolding t
  proof (rule trims_cleanups)
    show "trims s (cleanups vs (s\<lparr>m_caps := K\<rparr>)) (s\<lparr>m_caps := K\<rparr>)" by (rule trims_refl) simp
    show "ahead (s\<lparr>m_caps := K\<rparr>) (cleanups vs (s\<lparr>m_caps := K\<rparr>))"
      using has_badge_cong[of "s\<lparr>m_caps := K\<rparr>" "cleanups vs (s\<lparr>m_caps := K\<rparr>)"]
        taint_of_cong[of "s\<lparr>m_caps := K\<rparr>" "cleanups vs (s\<lparr>m_caps := K\<rparr>)"]
      unfolding ahead_def by simp
    fix v r assume v: "(v, r) \<in> set vs" "r \<inter> {Read, Write} \<noteq> {}"
    show "c_holder v \<noteq> monitor_pd \<and> has_rw_cap s (c_holder v) (c_obj v)"
    proof -
      obtain cid c where c: "c_holder v \<noteq> monitor_pd" "m_caps s cid = Some c" "c_holder c = c_holder v"
        "c_obj c = c_obj v" "r \<subseteq> c_rights c"
        using vs[OF v(1)] by blast
      then have "Read \<in> c_rights c \<or> Write \<in> c_rights c" using v(2) by blast
      then show ?thesis using c has_rw_cap_iff[OF wf_bounded[OF base_invD(1)[OF base]]] by blast
    qed
  qed
  show "cfg t = cfg s" using cfg_trims[OF trims] .
  show "plain t" using plain_loss[OF core(2) settledD(3)[OF st] trims] .
  show "base_inv t" using settledD(1)[OF st] .
  have ns: "next_slot t p = next_slot s p" for p using same by (simp add: next_slot_def)
  have "taint_of t = taint_of s" by (rule taint_of_cong[OF same(2)])
  then have "(see s h)\<lparr>y_taint := taint_of t, y_caps := see_caps (m_caps t)\<rparr> = (see s h)\<lparr>y_caps := see_caps K\<rparr>"
    using same by simp
  then show "see t h = settle (cfg s) (see s h) ((see s h)\<lparr>y_caps := see_caps K\<rparr>)"
    using see_settle[OF base core(2) \<open>plain t\<close> msgs st trims ns] by simp
qed

text \<open>What is left of the capabilities when everything below a slot goes.\<close>

lemma see_drop:
  assumes s: "wf_state s" and c: "m_caps s root = Some c" "c_holder c \<noteq> monitor_pd"
    and t: "wf_state t" "m_caps t = (\<lambda>cid. if cid = root then e
      else if descends s cid root then None else m_caps s cid)"
    and e: "e = None \<or> (\<exists>c'. e = Some c' \<and> slot_of c' = slot_of c \<and> c_parent c' = c_parent c)"
    and h: "y_caps z = see_caps (m_caps s)"
  shows "see_caps (m_caps t) =
    y_caps (drop_below (slot_of c) (set_kcap (slot_of c)
      (map_option (\<lambda>c'. kcap_of (m_caps s) root c') e) z))" (is "_ = y_caps ?r")
proof (rule see_caps_eqI[OF t(1)])
  fix p k d
  have at: "cid = root" if "m_caps s cid = Some a" "slot_of a = slot_of c" for cid a
    using at_slot_unique[OF s, of "slot_of c" cid root] that c by (auto simp: at_slot_def slot_of_def)
  have line: "line_of (m_caps t) cid = line_of (m_caps s) cid"
    if cid: "m_caps s cid = Some a" "cid = root \<and> e \<noteq> None \<or> \<not> descends s cid root" for cid a
  proof (rule line_of_cong[OF s _ cid(1)])
    fix b f assume b: "descends s cid b" "m_caps s b = Some f"
    show "\<exists>c'. m_caps t b = Some c' \<and> c_parent c' = c_parent f \<and> slot_of c' = slot_of f \<and>
        (b \<noteq> cid \<longrightarrow> c_issued c' = c_issued f)"
    proof (cases "b = root")
      case True
      have self: "descends s root root" using descends_refl[of s, OF c(1)] .
      have "cid = root" using cid(2) b(1) True by blast
      then show ?thesis using True cid(2) self e t(2) b(2) c(1) by auto
    next
      case False
      have "\<not> descends s b root"
      proof
        assume d: "descends s b root"
        have tr: "descends s x y \<Longrightarrow> descends s y w \<Longrightarrow> descends s x w" for x y w
          by (induction rule: descends.induct) (auto intro: descends.intros)
        have "descends s cid root" using tr[OF b(1) d] .
        then have "cid = root" using cid(2) by blast
        then have "b \<le> root" using descends_le[OF s b(1)] by simp
        moreover have "root \<le> b" using descends_le[OF s d] .
        ultimately show False using False by simp
      qed
      then show ?thesis using False t(2) b(2) by simp
    qed
  qed
  have below: "slot_of c \<in> fst ` set (line_of (m_caps s) cid) \<longleftrightarrow> descends s cid root \<and> cid \<noteq> root"
    if a: "m_caps s cid = Some a" for cid a
  proof -
    have "slot_of c \<in> fst ` set (line_of (m_caps s) cid) \<longleftrightarrow> (\<exists>I. (slot_of c, I) \<in> set (line_of (m_caps s) cid))"
      by force
    also have "\<dots> \<longleftrightarrow> (\<exists>b f. descends s cid b \<and> b \<noteq> cid \<and> m_caps s b = Some f \<and> c_holder f \<noteq> monitor_pd \<and>
        slot_of f = slot_of c)"
      unfolding line_of_members[OF s a] by metis
    also have "\<dots> \<longleftrightarrow> descends s cid root \<and> cid \<noteq> root" using at c by blast
    finally show ?thesis .
  qed
  have r: "y_caps ?r p k = Some d \<longleftrightarrow> (\<exists>f. (if (p, k) = slot_of c
      then map_option (\<lambda>c'. kcap_of (m_caps s) root c') e else see_caps (m_caps s) p k) = Some f \<and>
      slot_of c \<notin> fst ` set (k_line f) \<and> d = f)"
    unfolding drop_below_def set_kcap_def using h
    by (auto simp: slot_of_def split: option.splits if_splits)
  show "y_caps ?r p k = Some d \<longleftrightarrow> p \<noteq> monitor_pd \<and>
      (\<exists>cid a. m_caps t cid = Some a \<and> slot_of a = (p, k) \<and> d = kcap_of (m_caps t) cid a)" (is "_ \<longleftrightarrow> ?rhs")
  proof (cases "(p, k) = slot_of c")
    case True
    have p: "p \<noteq> monitor_pd" using True c(2) by (simp add: slot_of_def)
    have only: "cid = root" if "m_caps t cid = Some a" "slot_of a = (p, k)" for cid a
      using that at True t(2) by (metis option.distinct(1))
    have "?rhs \<longleftrightarrow> (\<exists>a. e = Some a \<and> d = kcap_of (m_caps t) root a)"
    proof
      assume ?rhs
      then obtain cid a where a: "m_caps t cid = Some a" "slot_of a = (p, k)" "d = kcap_of (m_caps t) cid a" by blast
      then show "\<exists>a. e = Some a \<and> d = kcap_of (m_caps t) root a" using only[OF a(1,2)] t(2) by auto
    next
      assume "\<exists>a. e = Some a \<and> d = kcap_of (m_caps t) root a"
      then obtain a where a: "e = Some a" "d = kcap_of (m_caps t) root a" by blast
      then have "slot_of a = (p, k)" "m_caps t root = Some a" using e True t(2) by auto
      then show ?rhs using p a(2) by blast
    qed
    also have "\<dots> \<longleftrightarrow> (\<exists>a. e = Some a \<and> d = kcap_of (m_caps s) root a)"
      using line[OF c(1)] by (auto simp: kcap_of_def)
    also have "\<dots> \<longleftrightarrow> y_caps ?r p k = Some d"
      unfolding r using True below[OF c(1)] by auto
    finally show ?thesis by blast
  next
    case False
    have ne: "cid \<noteq> root" if "m_caps t cid = Some a" "slot_of a = (p, k)" for cid a
      using that False e t(2) by auto
    have "?rhs \<longleftrightarrow> p \<noteq> monitor_pd \<and> (\<exists>cid a. m_caps s cid = Some a \<and> slot_of a = (p, k) \<and>
        \<not> descends s cid root \<and> d = kcap_of (m_caps s) cid a)"
    proof (intro conj_cong refl iffI; elim exE conjE)
      fix cid a assume a: "m_caps t cid = Some a" "slot_of a = (p, k)" "d = kcap_of (m_caps t) cid a"
      then have b: "m_caps s cid = Some a" "\<not> descends s cid root"
        using ne[OF a(1,2)] t(2) by (auto split: if_split_asm)
      then show "\<exists>cid a. m_caps s cid = Some a \<and> slot_of a = (p, k) \<and> \<not> descends s cid root \<and>
          d = kcap_of (m_caps s) cid a"
      proof -
        have "kcap_of (m_caps t) cid a = kcap_of (m_caps s) cid a" using line[OF b(1)] b(2) by (simp add: kcap_of_def)
        then show ?thesis using a b by blast
      qed
    next
      fix cid a assume a: "m_caps s cid = Some a" "slot_of a = (p, k)" "\<not> descends s cid root"
        "d = kcap_of (m_caps s) cid a"
      then have "cid \<noteq> root" using descends_refl[of s, OF a(1)] by blast
      then have "m_caps t cid = Some a" using a t(2) by simp
      then show "\<exists>cid a. m_caps t cid = Some a \<and> slot_of a = (p, k) \<and> d = kcap_of (m_caps t) cid a"
      proof -
        have "kcap_of (m_caps t) cid a = kcap_of (m_caps s) cid a" using line[OF a(1)] a(3) by (simp add: kcap_of_def)
        then show ?thesis using a \<open>m_caps t cid = Some a\<close> by metis
      qed
    qed
    also have "\<dots> \<longleftrightarrow> (\<exists>f. see_caps (m_caps s) p k = Some f \<and> slot_of c \<notin> fst ` set (k_line f) \<and> d = f)"
    proof -
      have "\<not> descends s cid root \<longleftrightarrow> slot_of c \<notin> fst ` set (line_of (m_caps s) cid)"
        if a: "m_caps s cid = Some a" "slot_of a = (p, k)" for cid a
        using below[OF a(1)] a c(1) False by auto
      then show ?thesis unfolding see_caps_iff[OF s] by (metis kcap_of_fields(5))
    qed
    finally show ?thesis unfolding r using False by simp
  qed
qed

lemma kcap_at_see:
  assumes "wf_state s"
  shows "kcap_at (see s h) k = map_option (\<lambda>cid. kcap_of (m_caps s) cid (the (m_caps s cid))) (cap_at (m_caps s) k)"
  by (simp add: kcap_at_def see_caps_def)

lemma see_revoke:
  assumes core: "core_inv s" "plain s" "messages_ok (cfg s) (see s h)"
    and c: "m_caps s root = Some c" "c_holder c \<noteq> monitor_pd"
  shows "see (revoke_tree root s) h =
      settle (cfg s) (see s h) (drop_below (slot_of c) (set_kcap (slot_of c) None (see s h)))"
    and "plain (revoke_tree root s)" and "cfg (revoke_tree root s) = cfg s"
proof -
  note base = core_base[OF core(1)]
  note wf = base_invD(1)[OF base]
  let ?K = "\<lambda>cid. if descends s cid root then None else m_caps s cid"
  let ?vs = "all_lost (victims s (\<lambda>cid. descends s cid root))"
  let ?t = "revoke_tree root s"
  have vs: "c_holder v \<noteq> monitor_pd \<and>
      (\<exists>cid c. m_caps s cid = Some c \<and> c_holder c = c_holder v \<and> c_obj c = c_obj v \<and> r \<subseteq> c_rights c)"
    if "(v, r) \<in> set ?vs" for v r
  proof -
    have m: "v \<in> set (victims s (\<lambda>cid. descends s cid root))" "r = c_rights v"
      using that by (auto simp: all_lost_def)
    obtain cid where v: "m_caps s cid = Some v" "descends s cid root" "r = c_rights v"
      using m set_victims[OF wf, of v "\<lambda>cid. descends s cid root"] by blast
    then show ?thesis using descends_holder[OF wf v(2,1) c] by blast
  qed
  note L = see_loss[OF core revoke_loss[OF base c] revoke_tree_eq[OF wf] vs]
  show "plain ?t" "cfg ?t = cfg s" using L(2,4) by simp_all
  have K: "?K = (\<lambda>cid. if cid = root then None else if descends s cid root then None else m_caps s cid)"
    using descends_refl[of s, OF c(1)] by auto
  have t: "m_caps ?t = (\<lambda>cid. if cid = root then None else if descends s cid root then None else m_caps s cid)"
    unfolding revoke_tree_eq[OF wf] K[symmetric] by simp
  have "see_caps (m_caps ?t) = y_caps (drop_below (slot_of c) (set_kcap (slot_of c) None (see s h)))"
    using see_drop[OF wf c base_invD(1)[OF L(3)] t, of "see s h"] by simp
  then have "(see s h)\<lparr>y_caps := see_caps ?K\<rparr> = drop_below (slot_of c) (set_kcap (slot_of c) None (see s h))"
    unfolding t K by (simp add: drop_below_def set_kcap_def)
  then show "see ?t h = settle (cfg s) (see s h) (drop_below (slot_of c) (set_kcap (slot_of c) None (see s h)))"
    using L(1) by simp
qed

lemma see_narrow:
  assumes core: "core_inv s" "plain s" "messages_ok (cfg s) (see s h)"
    and c: "m_caps s root = Some c" "c_holder c \<noteq> monitor_pd" and R: "R \<subseteq> c_issued c"
  shows "see (narrow_cap c R s) h = settle (cfg s) (see s h) (drop_below (slot_of c) (set_kcap (slot_of c)
      (Some ((kcap_of (m_caps s) root c)\<lparr>k_rights := c_rights c \<inter> R, k_issued := R\<rparr>)) (see s h)))"
    and "plain (narrow_cap c R s)" and "cfg (narrow_cap c R s) = cfg s"
proof -
  note base = core_base[OF core(1)]
  note wf = base_invD(1)[OF base]
  have id: "c_id c = root" using cap_id[OF wf c(1)] .
  have c': "m_caps s (c_id c) = Some c" using id c(1) by simp
  let ?D = "\<lambda>cid. cid \<noteq> c_id c \<and> descends s cid (c_id c)"
  let ?c = "c\<lparr>c_rights := c_rights c \<inter> R, c_issued := R\<rparr>"
  let ?K = "(\<lambda>cid. if ?D cid then None else m_caps s cid)(c_id c \<mapsto> ?c)"
  let ?vs = "all_lost (victims s ?D) @ [(?c, c_rights c - c_rights ?c)]"
  let ?t = "narrow_cap c R s"
  have vs: "c_holder v \<noteq> monitor_pd \<and>
      (\<exists>cid c. m_caps s cid = Some c \<and> c_holder c = c_holder v \<and> c_obj c = c_obj v \<and> r \<subseteq> c_rights c)"
    if "(v, r) \<in> set ?vs" for v r
  proof (cases "(v, r) \<in> set (all_lost (victims s ?D))")
    case True
    then have m: "v \<in> set (victims s ?D)" "r = c_rights v" by (auto simp: all_lost_def)
    obtain cid where v: "m_caps s cid = Some v" "descends s cid root" "r = c_rights v"
      using m set_victims[OF wf, of v ?D] unfolding id by blast
    then show ?thesis using descends_holder[OF wf v(2,1) c] by blast
  next
    case False
    then have "v = ?c" "r = c_rights c - c_rights ?c" using that by auto
    then show ?thesis using c by auto
  qed
  note L = see_loss[OF core narrow_loss[OF base c' c(2) R] narrow_cap_eq[OF wf c'] vs]
  show "plain ?t" "cfg ?t = cfg s" using L(2,4) by simp_all
  have K: "?K = (\<lambda>cid. if cid = root then Some ?c else if descends s cid root then None else m_caps s cid)"
    using id by auto
  have t: "m_caps ?t = (\<lambda>cid. if cid = root then Some ?c else if descends s cid root then None else m_caps s cid)"
    unfolding narrow_cap_eq[OF wf c'] K[symmetric] by simp
  let ?k = "(kcap_of (m_caps s) root c)\<lparr>k_rights := c_rights c \<inter> R, k_issued := R\<rparr>"
  have "see_caps (m_caps ?t) = y_caps (drop_below (slot_of c) (set_kcap (slot_of c) (Some ?k) (see s h)))"
    using see_drop[OF wf c base_invD(1)[OF L(3)] t, of "see s h"] by (simp add: slot_of_def kcap_of_def)
  then have "(see s h)\<lparr>y_caps := see_caps ?K\<rparr> = drop_below (slot_of c) (set_kcap (slot_of c) (Some ?k) (see s h))"
    unfolding t K by (simp add: drop_below_def set_kcap_def)
  then show "see ?t h = settle (cfg s) (see s h) (drop_below (slot_of c) (set_kcap (slot_of c) (Some ?k) (see s h)))"
    using L(1) by simp
qed

section \<open>Raising a taint\<close>

definition cut_at :: "monitor_state \<Rightarrow> label \<Rightarrow> cap \<Rightarrow> cap" where
  "cut_at t l c \<equiv> if \<exists>ob. m_objects t (c_obj c) = Some ob \<and> \<not> admits ob l
     then c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr> else c"

lemma cut_at_fields [simp]:
  "c_id (cut_at t l c) = c_id c" "c_slot (cut_at t l c) = c_slot c" "c_holder (cut_at t l c) = c_holder c"
  "c_obj (cut_at t l c) = c_obj c" "c_issued (cut_at t l c) = c_issued c" "c_badge (cut_at t l c) = c_badge c"
  "c_parent (cut_at t l c) = c_parent c" "slot_of (cut_at t l c) = slot_of c"
  by (simp_all add: cut_at_def slot_of_def)

lemma cut_at_rights: "c_rights (cut_at t l c) \<subseteq> c_rights c"
  by (auto simp: cut_at_def)

context
  fixes s t :: monitor_state and pd :: pd_id and l :: label and u :: "nat \<Rightarrow> monitor_state" and F
  assumes base: "base_inv s" and st: "settled s t" and pd: "pd \<noteq> monitor_pd"
    and same_caps: "m_caps t = m_caps s" "m_objects t = m_objects s" "m_next_id t = m_next_id s"
  defines "u \<equiv> \<lambda>n. fold (taint_cut_one pd l) [0..<n] t"
    and "F \<equiv> fold (taint_cut_one pd l) [0..<m_next_id t] t"
begin

lemma u_fold: "fold (taint_cut_one pd l) [0..<n] t = u n"
  by (simp add: u_def)

lemmas loop = cut_loop[OF base st pd, where l = l, unfolded u_fold]

lemma cut_caps:
  "m_caps (u n) cid = map_option (\<lambda>c. if c_holder c = pd \<and> cid < n then cut_at t l c else c) (m_caps t cid)"
proof (induction n arbitrary: cid)
  case 0
  then show ?case by (simp add: u_def option.map_ident)
next
  case (Suc n)
  have step: "u (Suc n) = taint_cut_one pd l n (u n)" by (simp add: u_def)
  have objs: "objs_sim t (u n)" using loop[of n] settledD(2) by blast
  have b: "base_inv (u n)" using loop[of n] settledD(1) by blast
  show ?case
  proof (cases "m_caps t n")
    case None
    then have "m_caps (u n) n = None" using Suc[of n] by simp
    then have "u (Suc n) = u n" unfolding step taint_cut_one_def by simp
    then show ?thesis using Suc[of cid] None by (cases "m_caps t cid") (auto simp: less_Suc_eq)
  next
    case (Some c)
    then have c: "m_caps (u n) n = Some c" using Suc[of n] by simp
    then have id: "c_id c = n" using cap_id[OF base_invD(1)[OF b]] by blast
    let ?bad = "\<exists>ob. m_objects t (c_obj c) = Some ob \<and> \<not> admits ob l"
    obtain o1 where o1: "m_objects (u n) (c_obj c) = Some o1" using cap_object[OF base_invD(1)[OF b] c] .
    obtain o0 where o0: "m_objects t (c_obj c) = Some o0" "sim o0 o1" using objs_simD[OF objs o1] .
    have bad: "?bad \<longleftrightarrow> \<not> admits o1 l" using o0 sim_admits[OF o0(2)] by simp
    have "m_caps (u (Suc n)) = (if c_holder c = pd \<and> (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and> ?bad
        then (m_caps (u n))(n \<mapsto> c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>) else m_caps (u n))"
      unfolding step taint_cut_one_def bad using c o1 by (auto simp: cut_cap_eq id fun_upd_idem)
    moreover have "cut_at t l c = c" if "Write \<notin> c_rights c" "Call \<notin> c_rights c"
      using that by (simp add: cut_at_def)
    ultimately show ?thesis using Suc[of cid] Some
      by (cases "cid = n") (auto simp: less_Suc_eq cut_at_def map_option_case split: option.split)
  qed
qed

lemma F_u: "F = u (m_next_id t)"
  by (simp add: F_def u_def)

lemma cut_ahead:
  assumes "n \<le> m_next_id t"
  shows "ahead (u n) F"
  unfolding ahead_def
proof (intro conjI allI impI)
  have bn: "bounded (u n)" for n
  proof -
    have "settled s (u n)" using loop[of n] by blast
    from wf_bounded[OF base_invD(1)[OF settledD(1)[OF this]]] show ?thesis .
  qed
  then have b: "bounded (u n)" "bounded F" unfolding F_u by blast+
  have pds: "m_pds (u n) = m_pds F" using loop[of n] loop[of "m_next_id t"] unfolding F_u by simp
  show "taint_of (u n) = taint_of F" by (rule taint_of_cong[OF pds])
  fix x b' r assume "has_badge_right F x b' r"
  then obtain cid c where c: "m_caps F cid = Some c" "c_obj c = x" "c_badge c = Some b'" "r \<in> c_rights c"
    using has_badge_right_iff[OF b(2)] by blast
  then obtain d where d: "m_caps t cid = Some d"
    "c = (if c_holder d = pd \<and> cid < m_next_id t then cut_at t l d else d)"
    unfolding F_u cut_caps by auto
  have live: "cid < m_next_id t"
    using cap_bound[OF base_invD(1)[OF settledD(1)[OF st]] d(1)] .
  let ?e = "if c_holder d = pd \<and> cid < n then cut_at t l d else d"
  have "m_caps (u n) cid = Some ?e" using cut_caps d(1) by simp
  moreover have "c_obj ?e = x" "c_badge ?e = Some b'" using c d(2) by (auto split: if_split_asm)
  moreover have "r \<in> c_rights ?e" using c(4) d(2) live cut_at_rights by (auto split: if_split_asm)
  ultimately show "has_badge_right (u n) x b' r" using has_badge_right_iff[OF b(1)] by blast
qed

lemma cut_trims: "n \<le> m_next_id t \<Longrightarrow> trims s F (u n)"
proof (induction n)
  case 0
  then show ?case by (intro trims_refl) (simp add: u_def same_caps)
next
  case (Suc n)
  then have IH: "trims s F (u n)" by simp
  have step: "u (Suc n) = taint_cut_one pd l n (u n)" by (simp add: u_def)
  show ?case
  proof (cases "u (Suc n) = u n")
    case True then show ?thesis using IH by simp
  next
    case False
    then obtain c where c: "m_caps (u n) n = Some c" "c_holder c = pd" "Write \<in> c_rights c \<or> Call \<in> c_rights c"
      "u (Suc n) = cut_cap c (u n)"
      unfolding step taint_cut_one_def by (auto split: option.splits if_split_asm)
    let ?c = "c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>"
    let ?v = "u n\<lparr>m_caps := (m_caps (u n))(c_id c \<mapsto> ?c)\<rparr>"
    have eq: "u (Suc n) = cleanup_one ?c (c_rights c \<inter> {Write, Call}) ?v"
      unfolding c(4) cut_cap_eq by simp
    show ?thesis
      unfolding eq
    proof (rule trims_cleanup)
      show "trims s F ?v" using IH by (simp add: trims_def)
      have "ahead (u (Suc n)) F" using cut_ahead Suc.prems by blast
      then show "ahead ?v F" by (rule ahead_cong) (simp_all add: eq)
      assume r: "c_rights c \<inter> {Write, Call} \<inter> {Read, Write} \<noteq> {}"
      obtain d where d: "m_caps s n = Some d" "c_rights c \<subseteq> c_rights d" "c_holder d = pd" "c_obj d = c_obj c"
        using c(1,2) cut_at_rights unfolding cut_caps same_caps by (auto split: if_split_asm)
      then have "Write \<in> c_rights d" using r by blast
      then have "has_rw_cap s pd (c_obj c)"
        using d has_rw_cap_iff[OF wf_bounded[OF base_invD(1)[OF base]]] by blast
      then show "c_holder ?c \<noteq> monitor_pd \<and> has_rw_cap s (c_holder ?c) (c_obj ?c)" using c(2) pd by simp
    qed
  qed
qed

lemma cut_final: "m_caps F cid = map_option (\<lambda>c. if c_holder c = pd then cut_at t l c else c) (m_caps t cid)"
proof -
  have "cid < m_next_id t" if "m_caps t cid = Some c" for c
    using cap_bound[OF base_invD(1)[OF settledD(1)[OF st]] that] .
  then show ?thesis unfolding F_u cut_caps by (cases "m_caps t cid") auto
qed

end

lemma see_cut:
  assumes s: "wf_state s" and F: "wf_state F"
    and caps: "\<And>cid. m_caps F cid = map_option (\<lambda>c. if c_holder c = p then cut_at s l c else c) (m_caps s cid)"
  shows "see_caps (m_caps F) = (see_caps (m_caps s))(p := \<lambda>k. map_option (cut_kcap (cfg s) l) (see_caps (m_caps s) p k))"
proof (rule see_caps_eqI[OF F])
  fix q k d
  have line: "line_of (m_caps F) cid = line_of (m_caps s) cid" for cid
    by (rule line_of_same) (simp add: caps option.rel_map option.rel_refl)
  have cut: "cut_kcap (cfg s) l (kcap_of (m_caps s) cid c) = kcap_of (m_caps F) cid (cut_at s l c)"
    if c: "m_caps s cid = Some c" for cid c
  proof -
    obtain ob where ob: "m_objects s (c_obj c) = Some ob" using cap_object[OF s c] .
    have "clears (g_clear (cfg s) (c_obj c)) l \<longleftrightarrow> admits ob l"
      using ob by (simp add: cfg_def obj_field_def clears_def admits_def)
    then show ?thesis using ob by (simp add: cut_kcap_def cut_at_def kcap_of_def line)
  qed
  have other: "kcap_of (m_caps F) cid c = kcap_of (m_caps s) cid c" for cid c by (simp add: kcap_of_def line)
  let ?rhs = "q \<noteq> monitor_pd \<and> (\<exists>cid c. m_caps F cid = Some c \<and> slot_of c = (q, k) \<and> d = kcap_of (m_caps F) cid c)"
  have rhs: "?rhs \<longleftrightarrow> q \<noteq> monitor_pd \<and> (\<exists>cid c. m_caps s cid = Some c \<and> slot_of c = (q, k) \<and>
      d = kcap_of (m_caps F) cid (if q = p then cut_at s l c else c))"
    unfolding caps by (auto simp: slot_of_def map_option_case split: option.splits if_split_asm)
  show "((see_caps (m_caps s))(p := \<lambda>k. map_option (cut_kcap (cfg s) l) (see_caps (m_caps s) p k))) q k = Some d
      \<longleftrightarrow> ?rhs"
  proof (cases "q = p")
    case True
    have "?rhs \<longleftrightarrow> q \<noteq> monitor_pd \<and> (\<exists>cid c. m_caps s cid = Some c \<and> slot_of c = (q, k) \<and>
        d = cut_kcap (cfg s) l (kcap_of (m_caps s) cid c))"
      unfolding rhs using cut True by (simp cong: conj_cong)
    also have "\<dots> \<longleftrightarrow> (\<exists>e. see_caps (m_caps s) q k = Some e \<and> d = cut_kcap (cfg s) l e)"
      unfolding see_caps_iff[OF s] by blast
    finally show ?thesis using True by (simp add: eq_commute[of d])
  next
    case False
    then show ?thesis unfolding rhs using see_caps_iff[OF s, of q k d] by (simp add: other)
  qed
qed

lemma see_taint:
  assumes core: "core_inv s" "plain s" and msgs: "messages_ok (cfg s) (see s h)"
  shows "see (do_taint p l s) h = raise (cfg s) p l (see s h)" and "plain (do_taint p l s)" and "cfg (do_taint p l s) = cfg s"
proof -
  note base = core_base[OF core(1)]
  note wf = base_invD(1)[OF base]
  have plain_ens: "plain (ensure_pd p s)" using core(2) unfolding plain_def ensure_pd_same(1,2) .
  have "see (do_taint p l s) h = raise (cfg s) p l (see s h) \<and> plain (do_taint p l s) \<and>
      cfg (do_taint p l s) = cfg s"
  proof (cases "p = monitor_pd")
    case True
    then show ?thesis using core(2) by (simp add: do_taint_def raise_def)
  next
    case p: False
    obtain Q where Q: "ensure_pd p s = s\<lparr>m_pds := Q\<rparr>" "pds_grow (m_pds s) Q" "Q p \<noteq> None"
      using ensure_grow[OF wf, of p] by metis
    then obtain pd where pd: "Q p = Some pd" by blast
    have tq: "taint_of (s\<lparr>m_pds := Q\<rparr>) = taint_of s" using taint_of_ensure[of p s] unfolding Q(1) .
    from fun_cong[OF this, of p] have tnt: "taint_of s p = p_taint pd" using pd by (simp add: taint_of_def)
    let ?l = "p_taint pd \<union> l"
    let ?R = "Q(p \<mapsto> pd\<lparr>p_taint := ?l\<rparr>)"
    let ?t = "s\<lparr>m_pds := ?R\<rparr>"
    let ?F = "fold (taint_cut_one p ?l) [0..<m_next_id ?t] ?t"
    have eq: "do_taint p l s = (if l \<subseteq> p_taint pd then ensure_pd p s else ?F)"
      using Q(1) pd p by (simp add: do_taint_def Let_def)
    show ?thesis
    proof (cases "l \<subseteq> p_taint pd")
      case True
      then show ?thesis unfolding eq using plain_ens tnt cfg_cong[OF ensure_pd_same(2)] by (simp add: raise_def)
    next
      case False
      have grow: "pds_grow (m_pds s) ?R" by (rule pds_grow_taint[OF Q(2) pd])
      have st: "settled s ?t" using grow_settled[OF settled_refl[OF base] grow] .
      have same: "m_caps ?t = m_caps s" "m_objects ?t = m_objects s" "m_next_id ?t = m_next_id s" by simp_all
      note L = cut_loop[OF base st p, of ?l "m_next_id ?t"]
      have stF: "settled s ?F" using L by blast
      have trims: "trims s ?F ?F" using cut_trims[OF base st p same, of "m_next_id ?t" ?l] by simp
      have caps: "m_caps ?F cid = map_option (\<lambda>c. if c_holder c = p then cut_at s ?l c else c) (m_caps s cid)" for cid
      proof -
        have "cut_at ?t ?l = cut_at s ?l" by (simp add: cut_at_def fun_eq_iff)
        then show ?thesis using cut_final[OF base st p same, of ?l cid] unfolding same by (simp only:)
      qed
      have pds: "m_pds ?F = ?R" using L by simp
      have ns: "next_slot ?F q = next_slot s q" for q
      proof -
        have "next_slot (s\<lparr>m_pds := Q\<rparr>) q = next_slot s q" using next_slot_ensure[of p s q] unfolding Q(1) .
        then show ?thesis using pd pds by (cases "q = p") (simp_all add: next_slot_def)
      qed
      have tF: "taint_of ?F = (taint_of s)(p := ?l)"
      proof
        fix q show "taint_of ?F q = ((taint_of s)(p := ?l)) q"
          using fun_cong[OF tq, of q] pds by (cases "q = p") (simp_all add: taint_of_def)
      qed
      have plainF: "plain ?F" using plain_loss[OF core(2) settledD(3)[OF stF] trims] .
      have "see ?F h = settle (cfg s) (see s h) ((see s h)\<lparr>y_taint := taint_of ?F, y_caps := see_caps (m_caps ?F)\<rparr>)"
        by (rule see_settle[OF base core(2) plainF msgs stF trims ns])
      moreover have "see_caps (m_caps ?F) = (see_caps (m_caps s))
          (p := \<lambda>k. map_option (cut_kcap (cfg s) ?l) (see_caps (m_caps s) p k))"
        by (rule see_cut[OF wf base_invD(1)[OF settledD(1)[OF stF]] caps])
      ultimately show ?thesis
        unfolding eq using False p plainF tF cfg_trims[OF trims] by (simp add: raise_def tnt)
    qed
  qed
  then show "see (do_taint p l s) h = raise (cfg s) p l (see s h)" "plain (do_taint p l s)"
    "cfg (do_taint p l s) = cfg s" by blast+
qed

section \<open>Cutting off a domain that lost a buffer\<close>

lemma lost_see:
  assumes s: "base_inv s" and t: "base_inv t" and same: "cfg t = cfg s"
  shows "lost_server (cfg s) (see s h) (see t h') p S \<longleftrightarrow> lost_buffer s t p S"
proof -
  have obj: "\<exists>ob'. m_objects t x = Some ob' \<and> o_kind ob' = o_kind ob \<and> server_set ob' = server_set ob"
    if ob: "m_objects s x = Some ob" for x ob
  proof -
    have "g_kind (cfg t) x = Some (o_kind ob)" "g_server (cfg t) x = o_server ob"
      using ob unfolding same by (simp_all add: cfg_def obj_field_def)
    then show ?thesis by (cases "m_objects t x") (auto simp: cfg_def obj_field_def server_set_def)
  qed
  have after: "client (cfg s) (see t h') x p \<longleftrightarrow> has_rw_cap t p x"
    if x: "m_objects s x = Some ob" "o_kind ob = Buffer" "p \<noteq> monitor_pd" "p \<notin> server_set ob" for x ob
    using obj[OF x(1)] client_see[OF t, of h' x p] x(2-4) unfolding same by auto
  have srv: "g_server (cfg s) x = Some S \<and> client (cfg s) (see s h) x p \<longleftrightarrow> p \<noteq> monitor_pd \<and> p \<noteq> S \<and>
      (\<exists>ob. m_objects s x = Some ob \<and> o_kind ob = Buffer \<and> o_server ob = Some S \<and> has_rw_cap s p x)" for x
    unfolding client_see[OF s] by (cases "m_objects s x") (auto simp: cfg_def obj_field_def server_set_def)
  have "lost_server (cfg s) (see s h) (see t h') p S \<longleftrightarrow> p \<noteq> monitor_pd \<and> p \<noteq> S \<and>
      (\<exists>x ob. m_objects s x = Some ob \<and> o_kind ob = Buffer \<and> o_server ob = Some S \<and> has_rw_cap s p x \<and>
        \<not> has_rw_cap t p x)"
    unfolding lost_server_def conj_assoc[symmetric] srv using after by (auto simp: server_set_def) blast+
  also have "\<dots> \<longleftrightarrow> lost_buffer s t p S"
    unfolding lost_buffer_def has_rw_cap_def[of s] by (fastforce split: option.splits)
  finally show ?thesis .
qed

lemma see_caps_map:
  assumes t: "wf_state t"
    and f: "\<And>c. c_holder (f c) = c_holder c \<and> c_slot (f c) = c_slot c \<and> c_parent (f c) = c_parent c \<and>
      c_issued (f c) = c_issued c"
    and g: "\<And>cid c. m_caps t cid = Some c \<Longrightarrow> c_holder c = p \<Longrightarrow>
      kcap_of (m_caps t) cid (f c) = g (kcap_of (m_caps t) cid c)"
  shows "see_caps (\<lambda>cid. map_option f (m_caps t cid)) p k = map_option g (see_caps (m_caps t) p k)"
proof -
  let ?K = "\<lambda>cid. map_option f (m_caps t cid)"
  have slot: "slot_of (f c) = slot_of c" for c using f[of c] by (simp add: slot_of_def)
  have "at_slot ?K i = at_slot (m_caps t) i" for i
  proof
    show "at_slot ?K i cid = at_slot (m_caps t) i cid" for cid
      unfolding at_slot_def by (cases "m_caps t cid") (simp_all add: slot)
  qed
  then have at: "cap_at ?K = cap_at (m_caps t)" by (intro ext) (simp add: cap_at_def)
  have line: "line_of ?K cid = line_of (m_caps t) cid" for cid
    by (rule line_of_same) (simp add: option.rel_map option.rel_refl f slot)
  then have cap: "kcap_of ?K cid c = kcap_of (m_caps t) cid c" for cid c by (simp add: kcap_of_def)
  show ?thesis
  proof (cases "cap_at (m_caps t) (p, k)")
    case None
    then show ?thesis by (simp add: see_caps_def at)
  next
    case (Some cid)
    obtain c where c: "m_caps t cid = Some c" "c_holder c = p" using cap_at_SomeD[OF t Some] by auto
    then show ?thesis using Some g[OF c] by (simp add: see_caps_def at cap)
  qed
qed

lemma see_leave:
  assumes s: "base_inv s" and t: "core_inv t" "plain t" and msgs: "messages_ok (cfg t) (see t h')"
    and same: "cfg t = cfg s"
  shows "see (leave_servers s t) h' = leave (cfg s) (see s h) (see t h')"
    and "plain (leave_servers s t)" and "cfg (leave_servers s t) = cfg s"
proof -
  let ?K = "\<lambda>cid. map_option (cut_client s t) (m_caps t cid)"
  let ?g = "cfg s" and ?s = "see s h" and ?t = "see t h'"
  note base = core_base[OF t(1)]
  note wf = base_invD(1)[OF base]
  have live: "\<exists>cid. m_caps t cid = Some c" if "c \<in> set (live_caps t)" for c
    using that set_live_caps[OF wf_bounded[OF wf]] by blast
  have vs: "c_holder v \<noteq> monitor_pd \<and>
      (\<exists>cid c. m_caps t cid = Some c \<and> c_holder c = c_holder v \<and> c_obj c = c_obj v \<and> r \<subseteq> c_rights c)"
    if "(v, r) \<in> set (cut_losses s t)" for v r
    using that live cut_off_holder[of s t v] unfolding cut_losses_def by fastforce
  note L = see_loss[OF t msgs leave_loss[OF base] leave_eq vs]
  have cut: "unserved ?g ?s ?t (c_holder c) (kcap_of (m_caps t) cid c) \<longleftrightarrow> cut_off s t c"
    if c: "m_caps t cid = Some c" for cid c
  proof -
    obtain ob where ob: "m_objects t (c_obj c) = Some ob" using cap_object[OF wf c] .
    then have "g_kind ?g (c_obj c) = Some (o_kind ob)" "g_server ?g (c_obj c) = o_server ob"
      unfolding same[symmetric] by (simp_all add: cfg_def obj_field_def)
    then show ?thesis using ob lost_see[OF s base same]
      by (simp add: unserved_def cut_off_def kcap_of_def split: option.split)
  qed
  have caps: "see_caps ?K p k = y_caps (strip ?g ?s ?t) p k" for p k
    unfolding strip_def
    by (simp, rule see_caps_map[OF wf]) (use cut in \<open>auto simp: cut_client_def kcap_of_def\<close>)
  have "?t\<lparr>y_caps := see_caps ?K\<rparr> = strip ?g ?s ?t"
    by (rule sys.equality) (simp_all add: caps fun_eq_iff)
  then show "see (leave_servers s t) h' = leave ?g ?s ?t" using L(1) unfolding leave_def same by simp
  show "plain (leave_servers s t)" "cfg (leave_servers s t) = cfg s" using L(2,4) same by simp_all
qed

end
