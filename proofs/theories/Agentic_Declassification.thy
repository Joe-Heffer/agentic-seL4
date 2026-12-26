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

section \<open>What a domain above L can reach\<close>

text \<open>
  If every object is tight, a domain above L holds no right to write to or call an
  object that the observer sees, unless the object is a sanitiser.
\<close>

lemma high_outbound:
  assumes "tight_config g" "\<not> y_taint s p \<subseteq> L" "clears (g_clear g x) (y_taint s p)"
    and "g_kind g x \<noteq> Some Sanitiser"
  shows "\<not> g_label g x \<subseteq> L"
  using assms unfolding tight_config_def clears_def by fastforce

text \<open>
  What keeps the visible messages in place when a domain above L loses rights: a
  domain within L holds a capability behind each of them.
\<close>

definition backed_low :: "config \<Rightarrow> label \<Rightarrow> sys \<Rightarrow> bool" where
  "backed_low g L s \<equiv> \<forall>x b r d.
     ((b, r, d) \<in> set (y_queue s x) \<and> g_label g x \<subseteq> L \<longrightarrow> (\<exists>q. y_taint s q \<subseteq> L \<and> holds s q x b Write)) \<and>
     ((b, r, d) \<in> set (y_calls s x) \<and> (g_label g x \<subseteq> L \<or> y_taint s r \<subseteq> L) \<longrightarrow>
        (\<exists>q. y_taint s q \<subseteq> L \<and> holds s q x b Call))"

lemma backed_queue:
  assumes "backed_low g L s" "(b, r, d) \<in> set (y_queue s x)" "g_label g x \<subseteq> L"
  shows "\<exists>q. y_taint s q \<subseteq> L \<and> holds s q x b Write"
  using assms unfolding backed_low_def by blast

lemma backed_call:
  assumes "backed_low g L s" "(b, r, d) \<in> set (y_calls s x)" "g_label g x \<subseteq> L \<or> y_taint s r \<subseteq> L"
  shows "\<exists>q. y_taint s q \<subseteq> L \<and> holds s q x b Call"
  using assms unfolding backed_low_def by blast

lemma sys_ok_backed:
  assumes ok: "sys_ok g s" and sole: "sole_caller s" and tight: "tight_config g"
  shows "backed_low g L s"
proof -
  have low: "y_taint s q \<subseteq> L"
    if h: "holds s q x b r" and r: "r = Write \<or> r = Call" and x: "g_kind g x = Some Tool" "g_label g x \<subseteq> L"
    for q x b r
  proof (rule ccontr)
    assume q: "\<not> y_taint s q \<subseteq> L"
    obtain k c where c: "y_caps s q k = Some c" "k_obj c = x" "r \<in> k_rights c" using h unfolding holds_def by blast
    then have "clears (g_clear g x) (y_taint s q)" using sys_ok_cap(4)[OF ok c(1)] r by (auto simp: outbound_def)
    then show False using high_outbound[OF tight q] x by simp
  qed
  have "\<exists>q. y_taint s q \<subseteq> L \<and> holds s q x b Write"
    if m: "(b, r, d) \<in> set (y_queue s x)" and x: "g_label g x \<subseteq> L" for x b r d
  proof -
    obtain q where "g_kind g x = Some Tool" "holds s q x b Write"
      using m sys_okD(2)[OF ok] unfolding messages_ok_def by blast
    then show ?thesis using low x by blast
  qed
  moreover have "\<exists>q. y_taint s q \<subseteq> L \<and> holds s q x b Call"
    if m: "(b, r, d) \<in> set (y_calls s x)" and v: "g_label g x \<subseteq> L \<or> y_taint s r \<subseteq> L" for x b r d
  proof -
    obtain q where q: "g_kind g x = Some Tool" "holds s q x b Call"
      using m sys_okD(2)[OF ok] unfolding messages_ok_def by blast
    then have "q = r" using m sole unfolding sole_caller_def by blast
    then show ?thesis using q v low by blast
  qed
  ultimately show ?thesis unfolding backed_low_def by blast
qed

lemma backed_low_add:
  assumes ok: "sys_ok g s" and backed: "backed_low g L s"
  shows "backed_low g L (add_kcap p c s)"
proof -
  have "y_caps s p (y_next s p) = None" using sys_ok_cap(3)[OF ok] by (metis less_irrefl not_None_eq)
  then have keep: "y_caps s q k = Some e \<Longrightarrow> y_caps (add_kcap p c s) q k = Some e" for q k e
    by (auto simp: add_kcap_def)
  have "holds s q x b r \<Longrightarrow> holds (add_kcap p c s) q x b r" for q x b r
    unfolding holds_def using keep by blast
  then show ?thesis using backed unfolding backed_low_def add_kcap_fields by blast
qed

section \<open>What it can change\<close>

text \<open>Raising the taint of a domain above L changes nothing visible, clean-up included.\<close>

lemma high_raise:
  assumes tight: "tight_config g" and high: "\<not> y_taint s p \<subseteq> L" and backed: "backed_low g L s"
    and flow: "\<And>k c. y_caps s p k = Some c \<Longrightarrow> outbound (k_rights c) \<Longrightarrow> clears (g_clear g (k_obj c)) (y_taint s p)"
  shows "ylow g L s (raise g p l s)"
proof (cases "p = monitor_pd \<or> l \<subseteq> y_taint s p")
  case True then show ?thesis by (simp add: raise_def ylow_refl)
next
  case False
  let ?l = "y_taint s p \<union> l"
  let ?t = "s\<lparr>y_taint := (y_taint s)(p := ?l),
      y_caps := (y_caps s)(p := \<lambda>k. map_option (cut_kcap g ?l) (y_caps s p k))\<rparr>"
  have r: "raise g p l s = settle g s ?t" using False by (simp add: raise_def)
  have same: "y_queue ?t = y_queue s" "y_calls ?t = y_calls s" by simp_all
  have keep: "holds ?t q x b i" if "holds s q x b i" "y_taint s q \<subseteq> L" for q x b i
    using that high unfolding holds_def by auto
  have queue: "y_queue (settle g s ?t) x = y_queue s x" if "g_label g x \<subseteq> L" for x
    unfolding settle_queue same
  proof (intro filter_True ballI)
    fix m assume m: "m \<in> set (y_queue s x)"
    obtain b r d where e: "m = (b, r, d)" by (cases m)
    have "\<exists>q. holds ?t q x b Write" using backed_queue[OF backed m[unfolded e]] that keep by blast
    then show "case m of (b, _, _) \<Rightarrow> \<exists>q. holds ?t q x b Write" unfolding e by simp
  qed
  have calls: "y_calls (settle g s ?t) x = y_calls s x" if "g_label g x \<subseteq> L" for x
    unfolding settle_calls same
  proof (intro filter_True ballI)
    fix m assume m: "m \<in> set (y_calls s x)"
    obtain b r d where e: "m = (b, r, d)" by (cases m)
    have "\<exists>q. holds ?t q x b Call" using backed_call[OF backed m[unfolded e]] that keep by blast
    then show "case m of (b, _, _) \<Rightarrow> \<exists>q. holds ?t q x b Call" unfolding e by simp
  qed
  have own: "filter (\<lambda>m. fst (snd m) = q) (y_calls (settle g s ?t) x) = filter (\<lambda>m. fst (snd m) = q) (y_calls s x)"
    if "y_taint s q \<subseteq> L" for q x
    unfolding settle_calls filter_filter same
  proof (rule filter_cong)
    fix m assume m: "m \<in> set (y_calls s x)"
    obtain b r d where e: "m = (b, r, d)" by (cases m)
    have "\<exists>q. holds ?t q x b Call" if "r = q"
      using backed_call[OF backed m[unfolded e]] \<open>y_taint s q \<subseteq> L\<close> that keep by blast
    then show "((case m of (b, _, _) \<Rightarrow> \<exists>q. holds ?t q x b Call) \<and> fst (snd m) = q) = (fst (snd m) = q)"
      unfolding e by auto
  qed simp
  have mem: "y_mem (settle g s ?t) x = y_mem s x" if x: "g_label g x \<subseteq> L" for x
  proof -
    have "client g ?t x q" if c: "client g s x q" for q
    proof (cases "q = p")
      case False then show ?thesis using c unfolding client_def by simp
    next
      case True
      obtain k c where k: "g_kind g x = Some Buffer" "g_server g x \<noteq> Some p" "y_caps s p k = Some c" "k_obj c = x"
        "k_rights c \<inter> {Read, Write} \<noteq> {}" using c True unfolding client_def by blast
      have "\<not> outbound (k_rights c)" using high_outbound[OF tight high, of x] flow[OF k(3)] k(1,4) x by auto
      then have "k_rights (cut_kcap g ?l c) = k_rights c" by (auto simp: cut_kcap_def outbound_def)
      moreover have "y_caps ?t p k = Some (cut_kcap g ?l c)" using k(3) by simp
      ultimately show ?thesis unfolding client_def True using k(1,2,4,5)
        by (intro conjI exI[of _ k] exI[of _ "cut_kcap g ?l c"]) simp_all
    qed
    then show ?thesis unfolding settle_mem by auto
  qed
  have "ydom_view L s q = ydom_view L (settle g s ?t) q" for q
    using high own by (auto simp: ydom_view_def fun_eq_iff)
  moreover have "yobj_view g L s x = yobj_view g L (settle g s ?t) x" for x
    using queue calls mem by (simp add: yobj_view_def)
  ultimately show ?thesis unfolding r ylow_def by (simp add: fun_eq_iff)
qed

lemma high_raise_ok:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (raise g p l s)"
  by (rule high_raise[OF assms(3,4) sys_ok_backed[OF assms(1-3)]]) (rule sys_ok_cap(4)[OF assms(1)])

lemma high_tell: "\<not> y_taint s p \<subseteq> L \<Longrightarrow> ylow g L s (tell {p} a s)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def tell_def fun_eq_iff)

lemma high_put: "\<not> g_label g x \<subseteq> L \<Longrightarrow> ylow g L s (put x d s)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def put_def fun_eq_iff)

lemma high_mem: "\<not> g_label g x \<subseteq> L \<Longrightarrow> ylow g L s (s\<lparr>y_mem := (y_mem s)(x := d)\<rparr>)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def fun_eq_iff)

lemma high_queue: "\<not> g_label g x \<subseteq> L \<Longrightarrow> ylow g L s (s\<lparr>y_queue := (y_queue s)(x := ms)\<rparr>)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def fun_eq_iff)

lemma high_hold:
  "\<not> g_label g x \<subseteq> L \<Longrightarrow> \<not> y_taint s p \<subseteq> L \<Longrightarrow>
    ylow g L s (s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [(b, p, d)])\<rparr>)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def fun_eq_iff)

lemma high_add: "\<not> y_taint s p \<subseteq> L \<Longrightarrow> ylow g L s (add_kcap p c s)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def add_kcap_def fun_eq_iff)

lemma tell_put_same [simp]:
  "sole_caller (tell P a s) = sole_caller s" "sole_caller (put x d s) = sole_caller s"
  "y_taint (tell P a s) = y_taint s" "y_taint (put x d s) = y_taint s"
  by (simp_all add: sole_caller_def holds_def tell_def put_def)

lemma high_issue:
  assumes ok: "sys_ok g s" and sole: "sole_caller s" and tight: "tight_config g" and high: "\<not> y_taint s q \<subseteq> L"
    and flow: "outbound (k_rights c) \<Longrightarrow> clears (g_clear g (k_obj c)) (y_taint s q)"
  shows "ylow g L s (issue_kcap g q c s)"
proof -
  let ?t = "add_kcap q c s"
  have caps: "y_caps ?t q k = (if k = y_next s q then Some c else y_caps s q k)" for k
    by (simp add: add_kcap_def)
  have "ylow g L ?t (raise g q l ?t)" for l
  proof (rule high_raise[OF tight])
    show "\<not> y_taint ?t q \<subseteq> L" using high by simp
    show "backed_low g L ?t" by (rule backed_low_add[OF ok sys_ok_backed[OF ok sole tight]])
    show "clears (g_clear g (k_obj e)) (y_taint ?t q)" if "y_caps ?t q k = Some e" "outbound (k_rights e)" for k e
      using that flow sys_ok_cap(4)[OF ok, of q k e] unfolding caps add_kcap_fields by (cases "k = y_next s q") simp_all
  qed
  then have "ylow g L s (raise g q l ?t)" for l by (rule ylow_trans[OF high_add[OF high]])
  then show ?thesis using high_add[OF high] unfolding issue_kcap_def by simp
qed

text \<open>A domain above L that releases nothing visible changes nothing visible.\<close>

lemma high_silent:
  assumes ok: "sys_ok g s" and sole: "sole_caller s" and tight: "tight_config g" and high: "\<not> y_taint s p \<subseteq> L"
    and quiet: "visible g L (release g prog (Go p) s) = None"
  shows "ylow g L s (ystep g prog (Go p) s)"
proof -
  have hidden: "\<not> g_label g (k_obj c) \<subseteq> L"
    if "y_caps s p k = Some c" "Write \<in> k_rights c \<or> Call \<in> k_rights c" "g_kind g (k_obj c) \<noteq> Some Sanitiser" for k c
    using high_outbound[OF tight high _ that(3)] sys_ok_cap(4)[OF ok that(1)] that(2) unfolding outbound_def by blast
  have refused: "ylow g L s (tell {p} a s)" for a by (rule high_tell[OF high])
  have told: "ylow g L s (tell {p} a t)" if "ylow g L s t" for a t
    using that high_tell[of t p L g a] ylow_high[OF that, of p] high ylow_trans by blast
  show ?thesis
  proof (cases "prog p (y_seen s p) (y_taint s p) (y_caps s p)")
    case (DRead k)
    have "ylow g L s (raise g p l (tell {p} a s))" for l a
      by (rule ylow_trans[OF refused high_raise_ok]) (use ok sole tight high in simp_all)
    then show ?thesis using DRead refused by (auto simp: Let_def split: option.split)
  next
    case (DWrite k d)
    then show ?thesis using refused hidden
      by (auto simp: Let_def is_mem_def split: option.split intro!: told high_mem high_queue)
  next
    case (DCall k d hold)
    show ?thesis
    proof (cases "y_caps s p k")
      case None then show ?thesis using DCall refused by simp
    next
      case (Some c)
      let ?x = "k_obj c"
      show ?thesis
      proof (cases "Call \<in> k_rights c \<and> g_kind g ?x = Some Sanitiser")
        case True
        then show ?thesis using DCall Some refused quiet
          by (auto simp: release_def visible_def split: option.split if_splits intro!: told high_put)
      next
        case False
        have "ylow g L s (raise g p l (tell {p} a (put ?x d s)))" if x: "\<not> g_label g ?x \<subseteq> L" for l a
          by (rule ylow_trans[OF told[OF high_put[OF x]] high_raise_ok]) (use ok sole tight high in simp_all)
        then show ?thesis using False DCall Some refused hidden[OF Some] high
          by (auto simp: Let_def split: option.split intro!: told high_hold)
      qed
    qed
  next
    case (DCopy k R)
    then show ?thesis using refused by (auto split: option.split intro!: told high_add[OF high])
  next
    case (DGive k via q)
    have "ylow g L s (issue_kcap g q (derive (p, k) c (k_rights c)) s)" if "\<not> refused_quietly g s p q c" for c
    proof (rule high_issue[OF ok sole tight])
      show "\<not> y_taint s q \<subseteq> L" using that high unfolding refused_quietly_def by blast
      show "clears (g_clear g (k_obj (derive (p, k) c (k_rights c)))) (y_taint s q)"
        if "outbound (k_rights (derive (p, k) c (k_rights c)))"
        using that \<open>\<not> refused_quietly g s p q c\<close> by (simp add: refused_quietly_def unsafe_def)
    qed
    then show ?thesis using DGive refused by (auto split: option.split intro!: told)
  next
    case DIdle then show ?thesis by (simp add: ylow_refl)
  qed
qed

text \<open>If it does release something, the observer learns that message and no more.\<close>

lemma high_release:
  assumes high: "\<not> y_taint s p \<subseteq> L"
    and seen: "visible g L (release g prog (Go p) s) = Some (snk, d)"
  shows "ylow g L (put snk d s) (ystep g prog (Go p) s)"
proof -
  have "release g prog (Go p) s = Some (snk, d)"
    using seen by (auto simp: visible_def split: option.splits if_splits)
  then have "ystep g prog (Go p) s = tell {p} (Data [''delivered'']) (put snk d s)"
    by (auto simp: release_def split: dom_action.splits option.splits if_splits)
  moreover have "\<not> y_taint (put snk d s) p \<subseteq> L" using high by (simp add: put_def)
  ultimately show ?thesis using high_tell by simp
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
    using r release_filtered[OF r] high_release[OF assms(4) v] by blast
qed

section \<open>Runs of domains above L\<close>

text \<open>
  THM-08 bounds one action. This section lifts it to a run in which only domains above
  L act: replace the starting state by another that looks the same at L and from which
  the sanitisers release the same, and the observations at L stay the same. This is the
  form of bounded-deducibility security, although the AFP framework is not used. Runs
  that also contain requests and domains within L are the subject of THM-09.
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
      using Some r same high_release[OF high] high_release[OF t_high] by auto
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
  add_kcap_def issue_kcap_def mint_kcap_def use_kbadge_def unsafe_def is_mem_def raise_def settle_def client_def tell_def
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
