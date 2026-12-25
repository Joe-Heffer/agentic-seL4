(*
 * THM-08: labelled data leaves only through a sanitiser, and then only the message
 * that the sanitiser accepted.
 *)

theory Agentic_Declassification
  imports Agentic_Flow_System
begin

section \<open>What a sanitiser releases\<close>

definition release ::
  "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> sys \<Rightarrow> (obj_id \<times> string) option" where
  "release g prog e s \<equiv> case e of
     Ask _ \<Rightarrow> None
   | Go p \<Rightarrow> (case prog p (y_seen s p) (y_taint s p) (y_caps s p) of
       DCall k d _ \<Rightarrow> (case y_caps s p k of
         Some c \<Rightarrow> (case g_san g (k_obj c) of
           Some (snk, ok) \<Rightarrow>
             if Call \<in> k_rights c \<and> g_kind g (k_obj c) = Some Sanitiser \<and> ok d then Some (snk, d) else None
         | None \<Rightarrow> None)
       | None \<Rightarrow> None)
     | _ \<Rightarrow> None)"

definition visible :: "config \<Rightarrow> label \<Rightarrow> (obj_id \<times> string) option \<Rightarrow> (obj_id \<times> string) option" where
  "visible g L r \<equiv> case r of
     Some (snk, d) \<Rightarrow> if g_label g snk \<subseteq> L then Some (snk, d) else None | None \<Rightarrow> None"

text \<open>
  The releases that an observer at L sees, with one entry for each event. This is the
  declassification bound: two secrets may be told apart only if these lists differ.
\<close>

fun releases ::
  "config \<Rightarrow> label \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> sys \<Rightarrow> (obj_id \<times> string) option list" where
  "releases g L prog [] s = []"
| "releases g L prog (e # es) s =
     visible g L (release g prog e s) # releases g L prog es (ystep g prog e s)"

lemma release_filtered:
  "release g prog e s = Some (snk, d) \<Longrightarrow> \<exists>x ok. g_san g x = Some (snk, ok) \<and> ok d"
  by (auto simp: release_def split: sys_event.splits dom_action.splits option.splits if_splits) blast

section \<open>What a domain above L can change\<close>

text \<open>
  A domain above L has no way to write to or call an object within L, other than a
  sanitiser, because its rights on the object would exceed the object's clearance.
\<close>

lemma high_no_outbound:
  assumes "sys_ok g s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
    and "y_caps s p k = Some c" "outbound (k_rights c)" "g_kind g (k_obj c) \<noteq> Some Sanitiser"
  shows "\<not> g_label g (k_obj c) \<subseteq> L"
proof -
  have "clears (g_clear g (k_obj c)) (y_taint s p)" by (rule sys_ok_cap(4)[OF assms(1,4,5)])
  moreover obtain C where "g_clear g (k_obj c) = Some C" "C \<subseteq> g_label g (k_obj c)"
    using assms(2,6) unfolding tight_config_def by blast
  ultimately show ?thesis using assms(3) by (auto simp: clears_def)
qed

text \<open>
  The part of sole_caller that concerns the observer. Unlike sole_caller, it survives a
  domain above L passing a capability on.
\<close>

definition low_callers_sole :: "label \<Rightarrow> sys \<Rightarrow> bool" where
  "low_callers_sole L s \<equiv> \<forall>x b r d q.
     (b, r, d) \<in> set (y_calls s x) \<and> y_taint s r \<subseteq> L \<and> holds s q x b Call \<longrightarrow> q = r"

lemma sole_low_callers: "sole_caller s \<Longrightarrow> low_callers_sole L s"
  unfolding sole_caller_def low_callers_sole_def by blast

lemma high_raise:
  assumes ok: "sys_ok g s" and sole: "low_callers_sole L s" and tight: "tight_config g"
    and high: "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (raise g p l s)"
proof (cases "p = monitor_pd \<or> l \<subseteq> y_taint s p")
  case True
  then show ?thesis by (simp add: raise_def ylow_refl)
next
  case False
  let ?l = "y_taint s p \<union> l"
  let ?t = "s\<lparr>y_taint := (y_taint s)(p := ?l),
      y_caps := (y_caps s)(p := \<lambda>k. map_option (cut_kcap g ?l) (y_caps s p k))\<rparr>"
  have raise: "raise g p l s = settle g s ?t" using False by (simp add: raise_def)
  have other: "holds ?t q x b r" if "holds s q x b r" "q \<noteq> p" for q x b r
    using that by (simp add: holds_def)
  \<comment> \<open>messages at an object within L are backed by another domain\<close>
  have keep: "\<exists>q. holds ?t q x b r"
    if x: "g_label g x \<subseteq> L" "g_kind g x = Some Tool" and q: "holds s q x b r" and r: "r \<in> {Write, Call}" for x b r q
  proof -
    obtain k c where c: "y_caps s q k = Some c" "k_obj c = x" "r \<in> k_rights c"
      using q unfolding holds_def by blast
    then have "outbound (k_rights c)" using r by (auto simp: outbound_def)
    then have "q \<noteq> p" using high_no_outbound[OF ok tight high] c x by auto
    then show ?thesis using other[OF q] by blast
  qed
  have msgs: "(b, r, d) \<in> set (y_queue s x) \<Longrightarrow> g_kind g x = Some Tool \<and> (\<exists>q. holds s q x b Write)"
    "(b, r, d) \<in> set (y_calls s x) \<Longrightarrow> g_kind g x = Some Tool \<and> (\<exists>q. holds s q x b Call)" for x b r d
    using sys_okD(2)[OF ok] unfolding messages_ok_def by blast+
  have queue: "y_queue (settle g s ?t) x = y_queue s x" if "g_label g x \<subseteq> L" for x
  proof -
    have "\<exists>q. holds ?t q x b Write" if "(b, r, d) \<in> set (y_queue s x)" for b r d
      using msgs(1)[OF that] keep[OF \<open>g_label g x \<subseteq> L\<close>] by blast
    then show ?thesis unfolding settle_queue by (auto intro!: filter_True)
  qed
  have calls: "y_calls (settle g s ?t) x = y_calls s x" if "g_label g x \<subseteq> L" for x
  proof -
    have "\<exists>q. holds ?t q x b Call" if "(b, r, d) \<in> set (y_calls s x)" for b r d
      using msgs(2)[OF that] keep[OF \<open>g_label g x \<subseteq> L\<close>] by blast
    then show ?thesis unfolding settle_calls by (auto intro!: filter_True)
  qed
  have mem: "y_mem (settle g s ?t) x = y_mem s x" if x: "g_label g x \<subseteq> L" for x
  proof -
    have "client g ?t x q" if "client g s x q" "y_taint ?t q \<subseteq> g_label g x" for q
    proof -
      have "q \<noteq> p" using that(2) x high by auto
      then show ?thesis using that(1) by (simp add: client_def)
    qed
    then have "\<not> ((\<exists>q. client g s x q \<and> y_taint ?t q \<subseteq> g_label g x) \<and> (\<forall>q. \<not> client g ?t x q))" by blast
    then show ?thesis unfolding settle_mem by (simp only: if_False) simp
  qed
  have own: "filter (\<lambda>m. fst (snd m) = r) (y_calls (settle g s ?t) x) = filter (\<lambda>m. fst (snd m) = r) (y_calls s x)"
    if r: "y_taint s r \<subseteq> L" for r x
  proof -
    have "\<exists>q. holds ?t q x b Call" if m: "(b, r, d) \<in> set (y_calls s x)" for b d
    proof -
      obtain q where q: "holds s q x b Call" using msgs(2)[OF m] by blast
      then have "q = r" using sole m r unfolding low_callers_sole_def by blast
      then show ?thesis using other[OF q] r high by blast
    qed
    then show ?thesis unfolding settle_calls filter_filter by (auto intro!: filter_cong)
  qed
  have "ydom_view L s r = ydom_view L (settle g s ?t) r" for r
  proof (cases "r = p")
    case True
    then show ?thesis using high by (auto simp: ydom_view_def)
  next
    case False
    then show ?thesis using own[of r] by (simp add: ydom_view_def)
  qed
  moreover have "yobj_view g L s x = yobj_view g L (settle g s ?t) x" for x
    using queue mem calls by (simp add: yobj_view_def)
  ultimately show ?thesis unfolding raise ylow_def by (simp add: fun_eq_iff)
qed

text \<open>Changes that touch only a domain above L and objects above L.\<close>

lemma ylow_tell: "\<not> y_taint s p \<subseteq> L \<Longrightarrow> ylow g L s (tell {p} a s)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def tell_def fun_eq_iff)

lemma ylow_add: "\<not> y_taint s p \<subseteq> L \<Longrightarrow> ylow g L s (add_kcap p c s)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def add_kcap_def fun_eq_iff)

lemma ylow_mem: "\<not> g_label g x \<subseteq> L \<Longrightarrow> ylow g L s (s\<lparr>y_mem := (y_mem s)(x := d)\<rparr>)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def fun_eq_iff)

lemma ylow_queue: "\<not> g_label g x \<subseteq> L \<Longrightarrow> ylow g L s (s\<lparr>y_queue := (y_queue s)(x := ms)\<rparr>)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def fun_eq_iff)

lemma ylow_calls: "\<not> g_label g x \<subseteq> L \<Longrightarrow> \<not> y_taint s p \<subseteq> L \<Longrightarrow>
    ylow g L s (s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [(b, p, d)])\<rparr>)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def fun_eq_iff)

lemma ylow_put_high: "\<not> g_label g x \<subseteq> L \<Longrightarrow> ylow g L s (put x d s)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def put_def fun_eq_iff)

lemma tell_put_fields [simp]:
  "y_taint (tell P a s) = y_taint s" "y_taint (put x d s) = y_taint s"
  "low_callers_sole L (tell P a s) = low_callers_sole L s"
  "low_callers_sole L (put x d s) = low_callers_sole L s"
  by (simp_all add: tell_def put_def low_callers_sole_def holds_def)

text \<open>A domain above L that passes a capability on does not back a call by a domain within L.\<close>

lemma low_callers_add:
  assumes sole: "low_callers_sole L s" and high: "\<not> y_taint s p \<subseteq> L"
    and c: "y_caps s p k = Some c" and same: "k_obj c' = k_obj c" "k_badge c' = k_badge c" "k_rights c' = k_rights c"
  shows "low_callers_sole L (add_kcap q c' s)"
  unfolding low_callers_sole_def
proof (intro allI impI, elim conjE)
  fix x b r d q'
  assume m: "(b, r, d) \<in> set (y_calls (add_kcap q c' s) x)" and r: "y_taint (add_kcap q c' s) r \<subseteq> L"
    and h: "holds (add_kcap q c' s) q' x b Call"
  have "holds s q' x b Call \<or> holds s p x b Call"
    using h c same unfolding holds_def add_kcap_def by (auto split: if_split_asm)
  then show "q' = r" using sole high m r unfolding low_callers_sole_def add_kcap_fields by blast
qed

lemma high_issue:
  assumes ok: "sys_ok g (add_kcap q c s)" and sole: "low_callers_sole L (add_kcap q c s)"
    and tight: "tight_config g" and high: "\<not> y_taint s q \<subseteq> L"
  shows "ylow g L s (issue_kcap g q c s)"
proof -
  have "ylow g L (add_kcap q c s) (raise g q l (add_kcap q c s))" for l
    by (rule high_raise[OF ok sole tight]) (simp add: high)
  then show ?thesis using ylow_add[OF high] by (auto simp: issue_kcap_def intro: ylow_trans)
qed

lemma sys_ok_give:
  assumes ok: "sys_ok g s" and c: "y_caps s p k = Some c" and quiet: "\<not> refused_quietly g s p q c"
    and q: "q \<noteq> monitor_pd"
  shows "sys_ok g (add_kcap q (derive (p, k) c (k_rights c)) s)"
proof (rule sys_ok_add[OF ok q])
  let ?d = "derive (p, k) c (k_rights c)"
  show "clears (g_clear g (k_obj ?d)) (y_taint s q)" if "outbound (k_rights ?d)"
    using that quiet by (simp add: refused_quietly_def unsafe_def)
  show "\<exists>a. kcap_at s j = Some a \<and> k_issued a = I \<and> set (k_line a) \<subseteq> set (k_line ?d)"
    if "(j, I) \<in> set (k_line ?d)" for j I using line_derive[OF ok c that] .
  show "r = q" if r: "g_kind g (k_obj ?d) = Some Buffer" "k_rights ?d \<inter> {Read, Write} \<noteq> {}"
    "g_server g (k_obj ?d) \<noteq> Some q" "client g s (k_obj ?d) r" for r
  proof -
    have "client g s (k_obj c) q" using r(1-3) quiet unfolding refused_quietly_def derive_fields by blast
    then show ?thesis using r(4) sys_okD(4)[OF ok] unfolding one_client_def derive_fields by blast
  qed
qed

lemma issue_taint: "y_taint s p \<subseteq> y_taint (issue_kcap g q c s) p"
  by (auto simp: issue_kcap_def raise_def)

definition calls_sanitiser :: "config \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> dom_action \<Rightarrow> bool" where
  "calls_sanitiser g s p a \<equiv> \<exists>k d hold c.
     a = DCall k d hold \<and> y_caps s p k = Some c \<and> Call \<in> k_rights c \<and> g_kind g (k_obj c) = Some Sanitiser"

lemma high_dom:
  assumes ok: "sys_ok g s" and sole: "low_callers_sole L s" and tight: "tight_config g"
    and high: "\<not> y_taint s p \<subseteq> L" and san: "\<not> calls_sanitiser g s p a"
  shows "ylow g L s (dom_step g p a s)"
proof -
  have refused: "ylow g L s (tell {p} b s)" for b by (rule ylow_tell[OF high])
  have then_tell: "ylow g L s (tell {p} b t)" if "ylow g L s t" "y_taint t = y_taint s" for b t
    using ylow_trans[OF that(1) ylow_tell[of t p L g b]] that(2) high by simp
  have out: "\<not> g_label g (k_obj c) \<subseteq> L"
    if "y_caps s p k = Some c" "Write \<in> k_rights c \<or> Call \<in> k_rights c" "g_kind g (k_obj c) \<noteq> Some Sanitiser" for k c
    using high_no_outbound[OF ok tight high that(1) _ that(3)] that(2) by (auto simp: outbound_def)
  show ?thesis
  proof (cases a)
    case (DRead k)
    have "ylow g L s (raise g p l (tell {p} b s))" for l b
      by (rule ylow_trans[OF refused high_raise]) (use ok sole tight high in simp_all)
    then show ?thesis unfolding DRead using refused by (auto simp: Let_def split: option.split)
  next
    case (DWrite k d)
    show ?thesis
    proof (cases "\<exists>c. y_caps s p k = Some c \<and> Write \<in> k_rights c \<and> g_kind g (k_obj c) \<noteq> Some Sanitiser")
      case True
      then obtain c where c: "y_caps s p k = Some c" "Write \<in> k_rights c" "g_kind g (k_obj c) \<noteq> Some Sanitiser"
        by blast
      have x: "\<not> g_label g (k_obj c) \<subseteq> L" using out[OF c(1) _ c(3)] c(2) by blast
      show ?thesis unfolding DWrite using c(1) refused then_tell[OF ylow_mem[OF x]] then_tell[OF ylow_queue[OF x]]
        by (auto simp: Let_def split: option.split)
    next
      case False
      then show ?thesis unfolding DWrite using refused by (auto simp: Let_def is_mem_def split: option.split)
    qed
  next
    case (DCall k d hold)
    show ?thesis
    proof (cases "\<exists>c. y_caps s p k = Some c \<and> Call \<in> k_rights c")
      case True
      then obtain c where c: "y_caps s p k = Some c" "Call \<in> k_rights c" by blast
      then have k: "g_kind g (k_obj c) \<noteq> Some Sanitiser" using san DCall unfolding calls_sanitiser_def by blast
      have x: "\<not> g_label g (k_obj c) \<subseteq> L" using out[OF c(1) _ k] c(2) by blast
      have "ylow g L s (raise g p l (tell {p} b (put (k_obj c) d s)))" for l b
        by (rule ylow_trans[OF then_tell[OF ylow_put_high[OF x]] high_raise])
          (use ok sole tight high in simp_all)
      then show ?thesis unfolding DCall using c k refused then_tell[OF ylow_calls[OF x high]]
        by (auto simp: Let_def split: option.split)
    next
      case False
      then show ?thesis unfolding DCall using refused by (auto simp: Let_def split: option.split)
    qed
  next
    case (DCopy k R)
    then show ?thesis using refused then_tell[OF ylow_add[OF high]] by (auto split: option.split)
  next
    case (DGive k via q)
    have "ylow g L s (issue_kcap g q (derive (p, k) c (k_rights c)) s)"
      if c: "y_caps s p k = Some c" and quiet: "\<not> refused_quietly g s p q c" and q: "q \<noteq> monitor_pd" for c
    proof (rule high_issue[OF sys_ok_give[OF ok c quiet q] low_callers_add[OF sole high c] tight])
      show "\<not> y_taint s q \<subseteq> L" using quiet high unfolding refused_quietly_def by blast
    qed simp_all
    then have give: "ylow g L s (tell {p} b (issue_kcap g q (derive (p, k) c (k_rights c)) s))"
      if "y_caps s p k = Some c" "\<not> refused_quietly g s p q c" "q \<noteq> monitor_pd" for c b
      by (rule ylow_trans[OF _ ylow_tell]) (use that high issue_taint in blast)+
    show ?thesis unfolding DGive using refused give by (auto split: option.split)
  qed (simp add: ylow_refl)
qed

section \<open>What a domain above L can release\<close>

lemma sanitiser_call:
  assumes "calls_sanitiser g s p (prog p (y_seen s p) (y_taint s p) (y_caps s p))"
  shows "case release g prog (Go p) s of
      Some (snk, d) \<Rightarrow> ystep g prog (Go p) s = tell {p} (Data [''delivered'']) (put snk d s)
    | None \<Rightarrow> ystep g prog (Go p) s = tell {p} Refused s"
  using assms by (auto simp: calls_sanitiser_def release_def split: option.split)

text \<open>A domain above L that releases nothing visible changes nothing visible.\<close>

lemma high_silent:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
    and "visible g L (release g prog (Go p) s) = None"
  shows "ylow g L s (ystep g prog (Go p) s)"
proof (cases "calls_sanitiser g s p (prog p (y_seen s p) (y_taint s p) (y_caps s p))")
  case False
  then show ?thesis using high_dom[OF assms(1) sole_low_callers[OF assms(2)] assms(3,4)] by simp
next
  case True
  show ?thesis
  proof (cases "release g prog (Go p) s")
    case None
    then show ?thesis using sanitiser_call[where prog = prog, OF True] ylow_tell[OF assms(4)] by simp
  next
    case (Some r)
    obtain snk d where r: "r = (snk, d)" by (cases r)
    have "\<not> g_label g snk \<subseteq> L" using assms(5) Some r by (simp add: visible_def split: if_splits)
    then have "ylow g L s (tell {p} b (put snk d s))" for b
      by (rule ylow_trans[OF ylow_put_high ylow_tell]) (simp add: assms(4))
    then show ?thesis using sanitiser_call[where prog = prog, OF True] Some r by simp
  qed
qed

text \<open>If it does release something, the observer learns that message and no more.\<close>

lemma high_release:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
    and "visible g L (release g prog (Go p) s) = Some (snk, d)"
  shows "ylow g L (put snk d s) (ystep g prog (Go p) s)"
proof -
  have r: "release g prog (Go p) s = Some (snk, d)"
    using assms(5) by (auto simp: visible_def split: option.splits if_splits)
  then have "calls_sanitiser g s p (prog p (y_seen s p) (y_taint s p) (y_caps s p))"
    by (auto simp: release_def calls_sanitiser_def split: dom_action.splits option.splits if_splits)
  from sanitiser_call[where prog = prog, OF this] have "ystep g prog (Go p) s = tell {p} (Data [''delivered'']) (put snk d s)"
    using r by simp
  then show ?thesis using ylow_tell[of "put snk d s" p L] assms(4) by simp
qed

section \<open>THM-08\<close>

theorem sanitised_declassification:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
    and changed: "\<not> ylow g L s (ystep g prog (Go p) s)"
  shows "\<exists>snk d x ok.
    release g prog (Go p) s = Some (snk, d) \<and> g_san g x = Some (snk, ok) \<and> ok d \<and>
    ylow g L (put snk d s) (ystep g prog (Go p) s)"
proof -
  have "visible g L (release g prog (Go p) s) \<noteq> None"
    using high_silent[OF assms(1-4)] changed by blast
  then obtain snk d where v: "visible g L (release g prog (Go p) s) = Some (snk, d)"
    by auto
  then have r: "release g prog (Go p) s = Some (snk, d)"
    by (auto simp: visible_def split: option.splits if_splits)
  show ?thesis
    using r release_filtered[OF r] high_release[OF assms(1-4) v] by blast
qed

section \<open>Runs of domains above L\<close>

text \<open>
  The theorem bounds one action. This section lifts it to a run in which only domains
  above L act, and states the result as bounded-deducibility security does: replace the
  secret by any other within the bound, and the observations stay the same. The bound
  is that the observer sees the same at the start and the sanitisers release the same.
  proofs/afp/Agentic_BD_Security.thy shows that this is an instance of the AFP's
  Abstract_BD_Security. Runs that also contain requests and domains within L are the
  subject of THM-09.
\<close>

definition calls_unshared :: "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> sys \<Rightarrow> bool" where
  "calls_unshared g prog es s \<equiv> \<forall>n. sole_caller (yrun g prog (take n es) s)"

lemma calls_unshared_Cons:
  assumes "calls_unshared g prog (e # es) s"
  shows "sole_caller s" "calls_unshared g prog es (ystep g prog e s)"
proof -
  show "sole_caller s" using assms[unfolded calls_unshared_def, THEN spec[of _ 0]] by (simp add: yrun_def)
  have "sole_caller (yrun g prog (take n es) (ystep g prog e s))" for n
    using assms[unfolded calls_unshared_def, THEN spec[of _ "Suc n"]] by (simp add: yrun_def)
  then show "calls_unshared g prog es (ystep g prog e s)" by (simp add: calls_unshared_def)
qed

fun only_high :: "config \<Rightarrow> label \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> sys \<Rightarrow> bool" where
  "only_high g L prog [] s \<longleftrightarrow> True"
| "only_high g L prog (Ask r # es) s \<longleftrightarrow> False"
| "only_high g L prog (Go p # es) s \<longleftrightarrow>
     \<not> y_taint s p \<subseteq> L \<and> only_high g L prog es (ystep g prog (Go p) s)"

text \<open>What an observer at L sees before the run and after each event.\<close>

definition low_view :: "config \<Rightarrow> label \<Rightarrow> sys \<Rightarrow>
    (pd_id \<Rightarrow> (label \<times> (nat \<Rightarrow> kcap option) \<times> nat \<times> obs list \<times> (obj_id \<Rightarrow> message list)) option) \<times>
    (obj_id \<Rightarrow> (string \<times> string list \<times> string \<times> message list \<times> message list) option) \<times>
    (obj_id \<Rightarrow> badge set)" where
  "low_view g L s \<equiv> (ydom_view L s, yobj_view g L s, y_badges s)"

lemma low_view_eq: "low_view g L s = low_view g L t \<longleftrightarrow> ylow g L s t"
  by (simp add: low_view_def ylow_def)

definition low_views where
  "low_views g L prog es s \<equiv> map (\<lambda>n. low_view g L (yrun g prog (take n es) s)) [0..<Suc (length es)]"

lemma low_views_Nil: "low_views g L prog [] s = [low_view g L s]"
  by (simp add: low_views_def yrun_def)

lemma low_views_Cons: "low_views g L prog (e # es) s = low_view g L s # low_views g L prog es (ystep g prog e s)"
  by (simp add: low_views_def yrun_def map_upt_Suc del: upt_Suc)

lemma high_step_consistent:
  assumes low: "ylow g L s t" and tight: "tight_config g" and ok: "sys_ok g s" "sys_ok g t"
    and sole: "sole_caller s" "sole_caller t" and high: "\<not> y_taint s p \<subseteq> L"
    and same: "visible g L (release g prog (Go p) s) = visible g L (release g prog (Go p) t)"
  shows "ylow g L (ystep g prog (Go p) s) (ystep g prog (Go p) t)"
proof -
  have t_high: "\<not> y_taint t p \<subseteq> L" using ylow_high[OF low] high by blast
  show ?thesis
  proof (cases "visible g L (release g prog (Go p) s)")
    case None
    then have "ylow g L s (ystep g prog (Go p) s)" "ylow g L t (ystep g prog (Go p) t)"
      using same high_silent[OF ok(1) sole(1) tight high] high_silent[OF ok(2) sole(2) tight t_high] by auto
    then show ?thesis using low by (blast intro: ylow_sym ylow_trans)
  next
    case (Some r)
    obtain snk d where r: "r = (snk, d)" by (cases r)
    have "ylow g L (put snk d s) (ystep g prog (Go p) s)" "ylow g L (put snk d t) (ystep g prog (Go p) t)"
      using Some r same high_release[OF ok(1) sole(1) tight high] high_release[OF ok(2) sole(2) tight t_high] by auto
    then show ?thesis using ylow_put[OF low, of snk d] by (blast intro: ylow_sym ylow_trans)
  qed
qed

lemma high_run_bounded:
  assumes "tight_config g" "sys_ok g s" "sys_ok g t" "ylow g L s t"
    and "calls_unshared g prog es s" "calls_unshared g prog es t" "only_high g L prog es s"
    and "releases g L prog es s = releases g L prog es t"
  shows "low_views g L prog es s = low_views g L prog es t"
  using assms(2-)
proof (induction es arbitrary: s t)
  case Nil
  then show ?case by (simp add: low_views_Nil low_view_eq)
next
  case (Cons e es)
  obtain p where e: "e = Go p" using Cons.prems(6) by (cases e) simp_all
  note s = calls_unshared_Cons[OF Cons.prems(4)] and t = calls_unshared_Cons[OF Cons.prems(5)]
  have san: "open_sanitisers g" using assms(1) by (simp add: tight_config_def)
  have high: "\<not> y_taint s p \<subseteq> L" "only_high g L prog es (ystep g prog e s)"
    using Cons.prems(6) unfolding e by simp_all
  have rel: "visible g L (release g prog e s) = visible g L (release g prog e t)"
    "releases g L prog es (ystep g prog e s) = releases g L prog es (ystep g prog e t)"
    using Cons.prems(7) by simp_all
  have low: "ylow g L (ystep g prog e s) (ystep g prog e t)"
    using high_step_consistent[OF Cons.prems(3) assms(1) Cons.prems(1,2) s(1) t(1) high(1)] rel(1) unfolding e by blast
  have "low_views g L prog es (ystep g prog e s) = low_views g L prog es (ystep g prog e t)"
    by (rule Cons.IH[OF sys_ok_step[OF san Cons.prems(1)] sys_ok_step[OF san Cons.prems(2)] low s(2) t(2) high(2) rel(2)])
  then show ?case using Cons.prems(3) by (simp add: low_views_Cons low_view_eq)
qed

section \<open>An example system, also used by the later witnesses\<close>

text \<open>
  An agent uses the network, is then granted the vault, reads it, loses the network,
  and reports through a sanitiser that accepts only the word report.
\<close>

definition x_config :: config where
  "x_config \<equiv> \<lparr>
    g_kind = [''vault'' \<mapsto> Store, ''net'' \<mapsto> Tool, ''san'' \<mapsto> Sanitiser],
    g_label = \<lambda>x. if x = ''vault'' then {''cred''} else {},
    g_clear = \<lambda>x. if x = ''vault'' then Some {''cred''} else if x = ''san'' then None else Some {},
    g_server = \<lambda>_. None,
    g_san = \<lambda>x. if x = ''san'' then Some (''net'', \<lambda>d. d = ''report'') else None,
    g_answer = \<lambda>_ r _. [r]\<rparr>"

definition x_data :: "string \<Rightarrow> obj_id \<Rightarrow> string" where
  "x_data v x \<equiv> if x = ''vault'' then v else ''''"

definition x_agent :: "pd_id \<Rightarrow> program" where
  "x_agent p h l caps \<equiv>
    if p \<noteq> ''agent'' then DIdle
    else if length h = 0 then DCall 1 ''hello'' False
    else if length h = 1 then DRead 2
    else if length h = 2 then DCall 1 ''secret'' False
    else DCall 3 ''report'' False"

definition x_before :: "sys_event list" where
  "x_before \<equiv> [Ask (SMint ''agent'' ''net'' {Call} 7), Go ''agent'',
    Ask (SGrant ''agent'' ''vault'' {Read}), Go ''agent'', Go ''agent'',
    Ask (SDeclassify ''agent'' ''san'' 9)]"

text \<open>The state after each event, so that each step is checked on its own.\<close>

definition x_net :: kcap where
  "x_net \<equiv> \<lparr>k_obj = ''net'', k_rights = {Call}, k_issued = {Call}, k_badge = Some 7, k_line = []\<rparr>"
definition x_lost :: kcap where
  "x_lost \<equiv> \<lparr>k_obj = ''net'', k_rights = {}, k_issued = {Call}, k_badge = Some 7, k_line = []\<rparr>"
definition x_vault :: kcap where
  "x_vault \<equiv> \<lparr>k_obj = ''vault'', k_rights = {Read}, k_issued = {Read}, k_badge = None, k_line = []\<rparr>"
definition x_san :: kcap where
  "x_san \<equiv> \<lparr>k_obj = ''san'', k_rights = {Call}, k_issued = {Call}, k_badge = Some 9, k_line = []\<rparr>"

definition x_state :: "string \<Rightarrow> label \<Rightarrow> (nat \<Rightarrow> kcap option) \<Rightarrow> nat \<Rightarrow> obs list \<Rightarrow> string list \<Rightarrow>
    badge set \<Rightarrow> badge set \<Rightarrow> sys" where
  "x_state v l caps n h net b b' \<equiv> \<lparr>
    y_taint = \<lambda>p. if p = ''agent'' then l else {},
    y_caps = \<lambda>p. if p = ''agent'' then caps else Map.empty,
    y_next = \<lambda>p. if p = ''agent'' then n else 1,
    y_seen = \<lambda>p. if p = ''agent'' then h else [],
    y_mem = \<lambda>x. if x = ''vault'' then v else '''',
    y_recv = \<lambda>x. if x = ''net'' then net else [],
    y_resp = \<lambda>_. '''',
    y_badges = \<lambda>x. if x = ''net'' then b else if x = ''san'' then b' else {},
    y_queue = \<lambda>_. [], y_calls = \<lambda>_. []\<rparr>"

lemmas x_step_defs = x_state_def x_net_def x_lost_def x_vault_def x_san_def x_config_def x_agent_def
  add_kcap_def issue_kcap_def use_kbadge_def unsafe_def is_mem_def raise_def settle_def client_def tell_def
  put_def cut_kcap_def clears_def outbound_def Let_def monitor_pd_def

abbreviation "x_caps1 \<equiv> [1 \<mapsto> x_net]"
abbreviation "x_caps2 \<equiv> [1 \<mapsto> x_lost, 2 \<mapsto> x_vault]"
abbreviation "x_caps3 \<equiv> [1 \<mapsto> x_lost, 2 \<mapsto> x_vault, 3 \<mapsto> x_san]"

lemma x0: "yboot (x_data v) (\<lambda>_. '''') = x_state v {} (Map.empty) 1 [] [] {} {}"
  by (simp add: yboot_def x_state_def x_data_def fun_eq_iff)

lemma x1: "ystep x_config x_agent (Ask (SMint ''agent'' ''net'' {Call} 7))
    (x_state v {} (Map.empty) 1 [] [] {} {}) = x_state v {} x_caps1 2 [] [] {7} {}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x2: "ystep x_config x_agent (Go ''agent'') (x_state v {} x_caps1 2 [] [] {7} {}) =
    x_state v {} x_caps1 2 [Data ['''']] [''hello''] {7} {}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x3: "ystep x_config x_agent (Ask (SGrant ''agent'' ''vault'' {Read}))
    (x_state v {} x_caps1 2 [Data ['''']] [''hello''] {7} {}) =
    x_state v {''cred''} x_caps2 3 [Data ['''']] [''hello''] {7} {}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x4: "ystep x_config x_agent (Go ''agent'') (x_state v {''cred''} x_caps2 3 [Data ['''']] [''hello''] {7} {}) =
    x_state v {''cred''} x_caps2 3 [Data [''''], Data [v]] [''hello''] {7} {}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x5: "ystep x_config x_agent (Go ''agent'')
    (x_state v {''cred''} x_caps2 3 [Data [''''], Data [v]] [''hello''] {7} {}) =
    x_state v {''cred''} x_caps2 3 [Data [''''], Data [v], Refused] [''hello''] {7} {}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x6: "ystep x_config x_agent (Ask (SDeclassify ''agent'' ''san'' 9))
    (x_state v {''cred''} x_caps2 3 [Data [''''], Data [v], Refused] [''hello''] {7} {}) =
    x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x7: "ystep x_config x_agent (Go ''agent'')
    (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}) =
    x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered'']]
      [''hello'', ''report''] {7} {9}"
  by (simp add: x_step_defs fun_eq_iff)

lemma x_run: "yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. '''')) =
    x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}"
  by (simp only: x_before_def yrun_def fold_simps x0 x1 x2 x3 x4 x5 x6)

lemma x_last: "release x_config x_agent (Go ''agent'')
    (x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused] [''hello''] {7} {9}) = Some (''net'', ''report'')"
  by (simp add: release_def x_step_defs)

lemma x_tight: "tight_config x_config"
  by (simp add: tight_config_def open_sanitisers_def x_config_def)

lemma x_open: "open_sanitisers x_config"
  using x_tight by (simp add: tight_config_def)

lemma sanitised_declassification_nonvacuous:
  fixes v
  defines "s \<equiv> yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. ''''))"
  shows "sys_ok x_config s" "sole_caller s" "tight_config x_config" "\<not> y_taint s ''agent'' \<subseteq> {}"
    and "\<not> ylow x_config {} s (ystep x_config x_agent (Go ''agent'') s)"
proof -
  show "sys_ok x_config s" unfolding s_def by (rule sys_ok_run[OF x_open sys_ok_boot])
  show "sole_caller s" unfolding s_def x_run by (simp add: sole_caller_def x_state_def)
  show "tight_config x_config" by (rule x_tight)
  show "\<not> y_taint s ''agent'' \<subseteq> {}" unfolding s_def x_run by (simp add: x_state_def)
  have "y_recv s ''net'' \<noteq> y_recv (ystep x_config x_agent (Go ''agent'') s) ''net''"
    unfolding s_def x_run x7 by (simp add: x_state_def)
  moreover have "g_label x_config ''net'' = {}" by (simp add: x_config_def)
  ultimately have "yobj_view x_config {} s ''net'' \<noteq>
      yobj_view x_config {} (ystep x_config x_agent (Go ''agent'') s) ''net''"
    by (simp add: yobj_view_def del: ystep.simps)
  then show "\<not> ylow x_config {} s (ystep x_config x_agent (Go ''agent'') s)"
    using ylow_objD by blast
qed

end
