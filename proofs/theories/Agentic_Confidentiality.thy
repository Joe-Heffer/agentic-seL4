(*
 * THM-09: end-to-end confidentiality while permissions change, up to what the
 * sanitisers release. THM-10, THM-13 and THM-14: revocation is not a covert channel.
 *)

theory Agentic_Confidentiality
  imports Agentic_Declassification
begin

section \<open>Clean-up tells the observer nothing new\<close>

text \<open>
  Every request and action that removes rights ends in settle. If the observer cannot
  tell two states apart before clean-up, it cannot tell them apart afterwards. An
  outbound right on an object within L is held by a domain within L, whose capabilities
  the observer already sees, so the two runs drop the same messages.
\<close>

lemma low_outbound:
  assumes "sys_ok g s" "tight_config g" "g_label g x \<subseteq> L" "g_kind g x \<noteq> Some Sanitiser"
    and "holds s p x b r" "r \<in> {Write, Call}"
  shows "y_taint s p \<subseteq> L"
proof (rule ccontr)
  assume high: "\<not> y_taint s p \<subseteq> L"
  obtain k c where c: "y_caps s p k = Some c" "k_obj c = x" "r \<in> k_rights c"
    using assms(5) unfolding holds_def by blast
  then have "clears (g_clear g x) (y_taint s p)"
    using sys_ok_cap(4)[OF assms(1) c(1)] assms(6) by (auto simp: outbound_def)
  then show False using high_outbound[OF assms(2) high _ assms(4)] assms(3) by blast
qed

lemma ylow_holds:
  assumes "ylow g L s t" "y_taint s p \<subseteq> L"
  shows "holds t p = holds s p"
  using ylow_dom(2)[OF assms] by (simp add: holds_def fun_eq_iff)

lemma ylow_client:
  assumes "ylow g L s t" "y_taint s p \<subseteq> L"
  shows "client g t x p = client g s x p"
  using ylow_dom(2)[OF assms] by (simp add: client_def)

lemma ylow_calls_own:
  assumes "ylow g L s t" "y_taint s p \<subseteq> L"
  shows "filter (\<lambda>m. fst (snd m) = p) (y_calls t x) = filter (\<lambda>m. fst (snd m) = p) (y_calls s x)"
  using ylow_domD[OF assms(1), of p] assms(2)
  by (simp add: ydom_view_def fun_eq_iff split: if_splits)

lemma ylow_calls_iff:
  assumes "ylow g L s t" "y_taint s p \<subseteq> L"
  shows "(b, p, d) \<in> set (y_calls t x) \<longleftrightarrow> (b, p, d) \<in> set (y_calls s x)"
  using arg_cong[OF ylow_calls_own[OF assms, of x], of "\<lambda>ms. (b, p, d) \<in> set ms"] by simp

lemma settle_backed:
  assumes low: "ylow g L s' t'" and ok: "sys_ok g (settle g s s')" and tight: "tight_config g"
    and x: "g_label g x \<subseteq> L" "g_kind g x = Some Tool" and h: "holds s' q x b r" "r \<in> {Write, Call}"
  shows "holds t' q x b r"
proof -
  have "y_taint s' q \<subseteq> L"
    using low_outbound[OF ok tight x(1) _ _ h(2), of q b] x(2) h(1) by simp
  then show ?thesis using ylow_holds[OF low] h(1) by simp
qed

text \<open>A buffer loses its contents in one run only if it does in the other.\<close>

lemma settle_wipe:
  assumes low: "ylow g L s t" "ylow g L s' t'" and one: "one_client g t" and less: "shrinks t t'"
    and up: "y_taint s p \<subseteq> y_taint s' p"
    and x: "g_label g x \<subseteq> L" and p: "client g s x p" "y_taint s' p \<subseteq> g_label g x" "\<forall>q. \<not> client g s' x q"
  shows "(\<exists>q. client g t x q \<and> y_taint t' q \<subseteq> g_label g x) \<and> (\<forall>q. \<not> client g t' x q)"
proof -
  have p': "y_taint s' p \<subseteq> L" "y_taint s p \<subseteq> L" using p(2) x up by blast+
  have t: "client g t x p" "y_taint t' p \<subseteq> g_label g x" "\<not> client g t' x p"
    using ylow_client[OF low(1) p'(2)] ylow_client[OF low(2) p'(1)] ylow_dom(1)[OF low(2) p'(1)] p by simp_all
  have "\<not> client g t' x q" for q
    using shrinks_client[OF less] one t(1,3) unfolding one_client_def by blast
  then show ?thesis using t(1,2) by blast
qed

lemma settle_consistent:
  assumes low: "ylow g L s t" "ylow g L s' t'" and tight: "tight_config g"
    and ok: "sys_ok g s" "sys_ok g t" "sys_ok g (settle g s s')" "sys_ok g (settle g t t')"
    and less: "shrinks s s'" "shrinks t t'"
    and up: "\<And>p. y_taint s p \<subseteq> y_taint s' p" "\<And>p. y_taint t p \<subseteq> y_taint t' p"
    and tools: "\<And>x m. m \<in> set (y_queue s' x) \<union> set (y_calls s' x) \<Longrightarrow> g_kind g x = Some Tool"
    and own: "\<And>x b p d. \<lbrakk> y_taint s' p \<subseteq> L; (b, p, d) \<in> set (y_calls s' x) \<rbrakk> \<Longrightarrow>
      (\<exists>q. holds s' q x b Call) \<longleftrightarrow> (\<exists>q. holds t' q x b Call)"
  shows "ylow g L (settle g s s') (settle g t t')"
proof -
  note sym = ylow_sym[OF low(1)] ylow_sym[OF low(2)]
  have backed: "(\<exists>q. holds s' q x b r) \<longleftrightarrow> (\<exists>q. holds t' q x b r)"
    if "g_label g x \<subseteq> L" "g_kind g x = Some Tool" "r \<in> {Write, Call}" for x b r
    using settle_backed[OF low(2) ok(3) tight that(1,2) _ that(3)]
      settle_backed[OF sym(2) ok(4) tight that(1,2) _ that(3)] by blast
  have obj: "yobj_view g L (settle g s s') x = yobj_view g L (settle g t t') x" for x
  proof (cases "g_label g x \<subseteq> L")
    case x: True
    have same: "y_mem t' x = y_mem s' x" "y_recv t' x = y_recv s' x" "y_resp t' x = y_resp s' x"
      "y_queue t' x = y_queue s' x" "y_calls t' x = y_calls s' x"
      using ylow_objD[OF low(2), of x] x by (simp_all add: yobj_view_def)
    have kept: "(case m of (b, _, _) \<Rightarrow> \<exists>q. holds s' q x b r) \<longleftrightarrow> (case m of (b, _, _) \<Rightarrow> \<exists>q. holds t' q x b r)"
      if "m \<in> set (y_queue s' x) \<union> set (y_calls s' x)" "r \<in> {Write, Call}" for m r
      using backed[OF x tools[OF that(1)] that(2)] by (cases m) simp
    have "y_queue (settle g s s') x = y_queue (settle g t t') x"
      unfolding settle_queue same by (rule filter_cong[OF refl kept]) simp_all
    moreover have "y_calls (settle g s s') x = y_calls (settle g t t') x"
      unfolding settle_calls same by (rule filter_cong[OF refl kept]) simp_all
    moreover have "(\<exists>p. client g s x p \<and> y_taint s' p \<subseteq> g_label g x) \<and> (\<forall>p. \<not> client g s' x p) \<longleftrightarrow>
        (\<exists>p. client g t x p \<and> y_taint t' p \<subseteq> g_label g x) \<and> (\<forall>p. \<not> client g t' x p)"
      using settle_wipe[OF low sys_okD(4)[OF ok(2)] less(2) up(1) x]
        settle_wipe[OF sym sys_okD(4)[OF ok(1)] less(1) up(2) x] by blast
    then have "y_mem (settle g s s') x = y_mem (settle g t t') x"
      unfolding settle_mem same(1) by (simp only:)
    ultimately show ?thesis using same by (simp add: yobj_view_def)
  qed (simp add: yobj_view_def)
  have dom: "ydom_view L (settle g s s') p = ydom_view L (settle g t t') p" for p
  proof (cases "y_taint s' p \<subseteq> L")
    case p: True
    have calls: "filter (\<lambda>m. fst (snd m) = p) (y_calls (settle g s s') x) =
        filter (\<lambda>m. fst (snd m) = p) (y_calls (settle g t t') x)" for x
    proof -
      have swap: "filter (\<lambda>m. fst (snd m) = p) (y_calls (settle g u u') x) =
          filter (\<lambda>(b, _, _). \<exists>q. holds u' q x b Call) (filter (\<lambda>m. fst (snd m) = p) (y_calls u' x))" for u u'
        unfolding settle_calls filter_filter by (rule filter_cong) auto
      show ?thesis unfolding swap ylow_calls_own[OF low(2) p]
      proof (rule filter_cong[OF refl])
        fix m assume m: "m \<in> set (filter (\<lambda>m. fst (snd m) = p) (y_calls s' x))"
        then have "fst (snd m) = p" by simp
        then obtain b d where "m = (b, p, d)" by (cases m) simp
        then show "(case m of (b, _, _) \<Rightarrow> \<exists>q. holds s' q x b Call) \<longleftrightarrow> (case m of (b, _, _) \<Rightarrow> \<exists>q. holds t' q x b Call)"
          using own[OF p, of b d x] m by simp
      qed
    qed
    then show ?thesis using ylow_domD[OF low(2), of p] ylow_dom(1)[OF low(2) p] p
      by (simp add: ydom_view_def)
  next
    case False
    then show ?thesis using ylow_high[OF low(2)] by (simp add: ydom_view_def)
  qed
  show ?thesis using dom obj low(2) unfolding ylow_def by (simp add: fun_eq_iff)
qed

text \<open>Clean-up does nothing if no right has gone.\<close>

lemma settle_idle:
  assumes "sys_ok g s"
  shows "settle g s s = s"
proof -
  have "y_queue (settle g s s) x = y_queue s x" "y_calls (settle g s s) x = y_calls s x" for x
    unfolding settle_queue settle_calls using sys_okD(2)[OF assms] unfolding messages_ok_def
    by (auto intro!: filter_True)
  moreover have "y_mem (settle g s s) x = y_mem s x" for x by (auto simp: settle_mem)
  ultimately show ?thesis by (intro sys.equality) (simp_all add: fun_eq_iff)
qed

lemma tools_only:
  "sys_ok g s \<Longrightarrow> m \<in> set (y_queue s x) \<union> set (y_calls s x) \<Longrightarrow> g_kind g x = Some Tool"
  using sys_okD(2)[of g s] unfolding messages_ok_def by (cases m) blast

section \<open>Revoking and narrowing\<close>

definition without :: "slot \<Rightarrow> kcap option \<Rightarrow> sys \<Rightarrow> sys" where
  "without k e s \<equiv> drop_below k (set_kcap k e s)"

lemma without_fields [simp]:
  "y_taint (without k e s) = y_taint s" "y_next (without k e s) = y_next s" "y_seen (without k e s) = y_seen s"
  "y_mem (without k e s) = y_mem s" "y_recv (without k e s) = y_recv s" "y_resp (without k e s) = y_resp s"
  "y_badges (without k e s) = y_badges s" "y_queue (without k e s) = y_queue s" "y_calls (without k e s) = y_calls s"
  by (simp_all add: without_def drop_below_def set_kcap_def)

lemma without_view [simp]: "yobj_view g L (without k e s) = yobj_view g L s"
  by (simp add: yobj_view_def fun_eq_iff)

lemma no_descendants:
  assumes "sys_ok g s" "kcap_at s k = None" "y_caps s p i = Some c"
  shows "k \<notin> fst ` set (k_line c)"
  using sys_okD(3)[OF assms(1)] assms(2,3) unfolding lines_ok_def by force

lemma without_absent:
  assumes "sys_ok g s" "kcap_at s k = None"
  shows "without k None s = s"
proof -
  have "y_caps (without k None s) p i = y_caps s p i" for p i
    using no_descendants[OF assms] assms(2) unfolding without_def drop_below_at kcap_at_def
    by (cases k) (auto split: option.split)
  then show ?thesis by (intro sys.equality) (simp_all add: fun_eq_iff)
qed

lemma revoke_eq:
  assumes "sys_ok g s"
  shows "sup_step g (SRevoke k) s = settle g s (without k None s)"
  using without_absent[OF assms] settle_idle[OF assms] by (cases "kcap_at s k") (simp_all add: without_def)

lemma without_shrinks:
  assumes "e = None \<or> (\<exists>c c'. kcap_at s k = Some c \<and> e = Some c' \<and> kfewer c c')"
  shows "shrinks s (without k e s)"
  unfolding shrinks_def
proof (intro allI impI)
  fix p i c' assume "y_caps (without k e s) p i = Some c'"
  then have "(if (p, i) = k then e else y_caps s p i) = Some c'"
    unfolding without_def drop_below_at by (auto split: option.splits if_split_asm)
  then show "\<exists>c. y_caps s p i = Some c \<and> kfewer c c'"
    using assms by (cases "(p, i) = k") (auto simp: kcap_at_def kfewer_def)
qed

lemma sys_ok_without:
  assumes "sys_ok g s" "e = None \<or> (\<exists>c c'. kcap_at s k = Some c \<and> e = Some c' \<and> kfewer c c')"
  shows "sys_ok g (settle g s (without k e s))"
proof (cases "kcap_at s k")
  case None
  then show ?thesis using assms without_absent[OF assms(1) None] settle_idle[OF assms(1)] by simp
next
  case (Some c)
  then show ?thesis unfolding without_def using assms by (intro sys_ok_drop) auto
qed

lemma shrinks_holds:
  assumes "shrinks s t" "holds t p x b r"
  shows "holds s p x b r"
proof -
  obtain k c where c: "y_caps t p k = Some c" "k_obj c = x" "k_badge c = Some b" "r \<in> k_rights c"
    using assms(2) unfolding holds_def by blast
  obtain c0 where "y_caps s p k = Some c0" "kfewer c0 c" using shrinksE[OF assms(1) c(1)] .
  then show ?thesis using c(2-4) unfolding holds_def kfewer_def by (metis subsetD)
qed

lemma without_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and sole: "sole_caller s" "sole_caller t"
    and tight: "tight_config g"
    and e: "e = None \<or> (\<exists>c c'. kcap_at s k = Some c \<and> e = Some c' \<and> kfewer c c')"
      "e' = None \<or> (\<exists>c c'. kcap_at t k = Some c \<and> e' = Some c' \<and> kfewer c c')"
    and same: "y_taint s (fst k) \<subseteq> L \<Longrightarrow> e' = e"
  shows "ylow g L (settle g s (without k e s)) (settle g t (without k e' t))"
proof (rule settle_consistent[OF low _ tight ok sys_ok_without[OF ok(1) e(1)] sys_ok_without[OF ok(2) e(2)]
      without_shrinks[OF e(1)] without_shrinks[OF e(2)]])
  have caps: "y_caps (without k e s) p i = y_caps (without k e' t) p i" if p: "y_taint s p \<subseteq> L" for p i
    using ylow_dom(2)[OF low p] same p unfolding without_def drop_below_at by (cases "(p, i) = k") auto
  then have "ydom_view L (without k e s) p = ydom_view L (without k e' t) p" for p
    using ylow_domD[OF low, of p] by (auto simp: ydom_view_def fun_eq_iff split: if_splits)
  then show low': "ylow g L (without k e s) (without k e' t)"
    using low by (simp add: ylow_def fun_eq_iff)
  show "g_kind g x = Some Tool" if "m \<in> set (y_queue (without k e s) x) \<union> set (y_calls (without k e s) x)" for x m
    using tools_only[OF ok(1)] that by simp
  show "(\<exists>q. holds (without k e s) q x b Call) \<longleftrightarrow> (\<exists>q. holds (without k e' t) q x b Call)"
    if p: "y_taint (without k e s) p \<subseteq> L" and m: "(b, p, d) \<in> set (y_calls (without k e s) x)" for x b p d
  proof -
    have p': "y_taint s p \<subseteq> L" and m': "(b, p, d) \<in> set (y_calls s x)" using p m by simp_all
    have t: "(b, p, d) \<in> set (y_calls t x)" using ylow_calls_iff[OF low p'] m' by blast
    have "holds (without k e s) q x b Call \<Longrightarrow> q = p" for q
      using shrinks_holds[OF without_shrinks[OF e(1)]] sole(1) m' unfolding sole_caller_def by blast
    moreover have "holds (without k e' t) q x b Call \<Longrightarrow> q = p" for q
      using shrinks_holds[OF without_shrinks[OF e(2)]] sole(2) t unfolding sole_caller_def by blast
    ultimately show ?thesis using ylow_holds[OF low' p] by metis
  qed
qed simp_all

lemma without_invisible:
  assumes ok: "sys_ok g s" and sole: "sole_caller s" and tight: "tight_config g"
    and high: "\<not> y_taint s (fst k) \<subseteq> L"
    and e: "e = None \<or> (\<exists>c c'. kcap_at s k = Some c \<and> e = Some c' \<and> kfewer c c')"
    and none: "\<And>p i c. \<lbrakk> y_taint s p \<subseteq> L; y_caps s p i = Some c \<rbrakk> \<Longrightarrow> k \<notin> fst ` set (k_line c)"
  shows "ylow g L s (settle g s (without k e s))"
proof -
  have less: "shrinks s (without k e s)" by (rule without_shrinks[OF e])
  have caps: "y_caps (without k e s) p i = y_caps s p i" if p: "y_taint s p \<subseteq> L" for p i
    using none[OF p] p high unfolding without_def drop_below_at by (auto split: option.split)
  then have "ydom_view L s p = ydom_view L (without k e s) p" for p
    by (auto simp: ydom_view_def fun_eq_iff)
  then have low: "ylow g L s (without k e s)" by (simp add: ylow_def fun_eq_iff)
  have "ylow g L (settle g s s) (settle g s (without k e s))"
  proof (rule settle_consistent[OF ylow_refl low tight ok ok _ sys_ok_without[OF ok e] shrinks_refl less])
    show "sys_ok g (settle g s s)" using ok settle_idle[OF ok] by simp
    show "g_kind g x = Some Tool" if "m \<in> set (y_queue s x) \<union> set (y_calls s x)" for x m
      by (rule tools_only[OF ok that])
    show "(\<exists>q. holds s q x b Call) \<longleftrightarrow> (\<exists>q. holds (without k e s) q x b Call)"
      if p: "y_taint s p \<subseteq> L" and m: "(b, p, d) \<in> set (y_calls s x)" for x b p d
    proof -
      have "holds s q x b Call \<Longrightarrow> q = p" for q using sole m unfolding sole_caller_def by blast
      then show ?thesis using ylow_holds[OF low p] shrinks_holds[OF less] by metis
    qed
  qed simp_all
  then show ?thesis using settle_idle[OF ok] by simp
qed

lemma high_revoke_invisible:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s (fst k) \<subseteq> L"
    and "\<And>p i c. \<lbrakk> y_taint s p \<subseteq> L; y_caps s p i = Some c \<rbrakk> \<Longrightarrow> k \<notin> fst ` set (k_line c)"
  shows "ylow g L s (sup_step g (SRevoke k) s)" "ylow g L s (sup_step g (SNarrow k R) s)"
proof -
  show "ylow g L s (sup_step g (SRevoke k) s)"
    unfolding revoke_eq[OF assms(1)] by (rule without_invisible[OF assms(1-4) _ assms(5)]) simp
  show "ylow g L s (sup_step g (SNarrow k R) s)"
  proof (cases "kcap_at s k")
    case (Some c)
    have "ylow g L s (settle g s (without k (Some (c\<lparr>k_rights := k_rights c \<inter> R, k_issued := R\<rparr>)) s))"
      by (rule without_invisible[OF assms(1-4) _ assms(5)]) (simp add: Some kfewer_def)
    then show ?thesis using Some by (simp add: without_def ylow_refl)
  qed (simp add: ylow_refl)
qed

lemma revoke_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t)"
  unfolding revoke_eq[OF assms(2)] revoke_eq[OF assms(3)] by (rule without_consistent[OF assms]) simp_all

text \<open>
  A descendant records the rights that its ancestor was issued with. If the observer
  sees a descendant, both runs therefore accept the request or both refuse it.
\<close>

lemma narrow_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)"
proof (cases "\<exists>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<and> (p, i) = k \<or>
    y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<and> k \<in> fst ` set (k_line c)")
  case True
  obtain c c' where c: "kcap_at s k = Some c" "kcap_at t k = Some c'" "k_issued c' = k_issued c"
    "y_taint s (fst k) \<subseteq> L \<Longrightarrow> c' = c"
  proof -
    obtain p i d where p: "y_taint s p \<subseteq> L" "y_caps s p i = Some d" "(p, i) = k \<or> k \<in> fst ` set (k_line d)"
      using True by blast
    have d: "y_caps t p i = Some d" using ylow_dom(2)[OF assms(1) p(1)] p(2) by simp
    have low: "kcap_at t k = kcap_at s k" if "y_taint s (fst k) \<subseteq> L"
      using ylow_dom(2)[OF assms(1) that] by (simp add: kcap_at_def)
    show thesis
    proof (cases "(p, i) = k")
      case True
      then show thesis using that[of d d] p(2) d by (auto simp: kcap_at_def)
    next
      case False
      then obtain I where I: "(k, I) \<in> set (k_line d)" using p(3) by force
      obtain c where "kcap_at s k = Some c" "k_issued c = I"
        using sys_okD(3)[OF assms(2)] p(2) I unfolding lines_ok_def by blast
      moreover obtain c' where "kcap_at t k = Some c'" "k_issued c' = I"
        using sys_okD(3)[OF assms(3)] d I unfolding lines_ok_def by blast
      ultimately show thesis using that[of c c'] low by simp
    qed
  qed
  let ?e = "\<lambda>c. Some (c\<lparr>k_rights := k_rights c \<inter> R, k_issued := R\<rparr>)"
  have "ylow g L (settle g s (without k (?e c) s)) (settle g t (without k (?e c') t))"
    by (rule without_consistent[OF assms]) (use c in \<open>simp_all add: kfewer_def\<close>)
  then show ?thesis using assms(1) c(1-3) by (simp add: without_def)
next
  case False
  then have none: "k \<notin> fst ` set (k_line c)" if "y_taint s p \<subseteq> L" "y_caps s p i = Some c" for p i c
    using that by blast
  have none': "k \<notin> fst ` set (k_line c)" if "y_taint t p \<subseteq> L" "y_caps t p i = Some c" for p i c
    using none[of p i c] that ylow_high[OF assms(1)] ylow_dom(2)[OF assms(1), of p] by simp
  show ?thesis
  proof (cases "y_taint s (fst k) \<subseteq> L")
    case True
    have "kcap_at s k = None"
    proof (rule ccontr)
      assume "kcap_at s k \<noteq> None"
      then obtain c where "y_caps s (fst k) (snd k) = Some c" by (auto simp: kcap_at_def)
      then show False using False \<open>y_taint s (fst k) \<subseteq> L\<close> by (metis prod.collapse)
    qed
    moreover have "kcap_at t k = None" using calculation ylow_dom(2)[OF assms(1) True] by (simp add: kcap_at_def)
    ultimately show ?thesis using assms(1) by simp
  next
    case high: False
    then have "\<not> y_taint t (fst k) \<subseteq> L" using ylow_high[OF assms(1)] by blast
    then have "ylow g L t (sup_step g (SNarrow k R) t)"
      by (rule high_revoke_invisible(2)[OF assms(3,5,6)]) (rule none')
    moreover have "ylow g L s (sup_step g (SNarrow k R) s)"
      by (rule high_revoke_invisible(2)[OF assms(2,4,6) high]) (rule none)
    ultimately show ?thesis using assms(1) by (blast intro: ylow_sym ylow_trans)
  qed
qed

section \<open>Raising taints\<close>

text \<open>Raise several domains at once and leave the clean-up to one settle.\<close>

definition raised :: "config \<Rightarrow> pd_id set \<Rightarrow> label \<Rightarrow> sys \<Rightarrow> sys" where
  "raised g P l s \<equiv> s\<lparr>
    y_taint := \<lambda>p. if p \<in> P then y_taint s p \<union> l else y_taint s p,
    y_caps := \<lambda>p k. if p \<in> P then map_option (cut_kcap g (y_taint s p \<union> l)) (y_caps s p k) else y_caps s p k\<rparr>"

lemma raised_fields [simp]:
  "y_taint (raised g P l s) p = (if p \<in> P then y_taint s p \<union> l else y_taint s p)"
  "p \<notin> P \<Longrightarrow> y_caps (raised g P l s) p = y_caps s p"
  "y_next (raised g P l s) = y_next s" "y_seen (raised g P l s) = y_seen s"
  "y_mem (raised g P l s) = y_mem s" "y_recv (raised g P l s) = y_recv s" "y_resp (raised g P l s) = y_resp s"
  "y_badges (raised g P l s) = y_badges s" "y_queue (raised g P l s) = y_queue s" "y_calls (raised g P l s) = y_calls s"
  by (simp_all add: raised_def)

lemma raised_view [simp]: "yobj_view g L (raised g' P l s) = yobj_view g L s"
  by (simp add: yobj_view_def fun_eq_iff)

lemma raised_shrinks: "shrinks s (raised g P l s)"
  unfolding shrinks_def kfewer_def raised_def using cut_kcap_rights(1) by (auto split: if_split_asm)

lemma raised_none: "raised g {} l s = s"
  by (intro sys.equality) (simp_all add: raised_def)

lemma cut_idle: "(outbound (k_rights c) \<Longrightarrow> clears (g_clear g (k_obj c)) l) \<Longrightarrow> cut_kcap g l c = c"
  by (cases c) (auto simp: cut_kcap_def outbound_def)

lemma raise_eq:
  assumes ok: "sys_ok g s" and p: "p \<noteq> monitor_pd"
  shows "raise g p l s = settle g s (raised g {p} l s)"
proof (cases "l \<subseteq> y_taint s p")
  case True
  then have l: "y_taint s p \<union> l = y_taint s p" by blast
  have "cut_kcap g (y_taint s p) c = c" if "y_caps s p k = Some c" for k c
    by (rule cut_idle) (rule sys_ok_cap(4)[OF ok that])
  then have "map_option (cut_kcap g (y_taint s p)) (y_caps s p k) = y_caps s p k" for k
    by (cases "y_caps s p k") simp_all
  then have "raised g {p} l s = s"
    by (intro sys.equality) (simp_all add: raised_def l fun_eq_iff)
  then show ?thesis using True settle_idle[OF ok] by (simp add: raise_def)
next
  case False
  have "s\<lparr>y_taint := (y_taint s)(p := y_taint s p \<union> l),
      y_caps := (y_caps s)(p := \<lambda>k. map_option (cut_kcap g (y_taint s p \<union> l)) (y_caps s p k))\<rparr> = raised g {p} l s"
    by (intro sys.equality) (auto simp: raised_def fun_eq_iff)
  then show ?thesis using False p by (simp add: raise_def)
qed

lemma cut_cut: "cut_kcap g l (cut_kcap g l c) = cut_kcap g l c"
  by (cases c) (auto simp: cut_kcap_def)

text \<open>The order of the raises, and how often each domain is raised, make no difference.\<close>

lemma settle_raised:
  fixes P l p
  assumes one: "one_client g s"
  defines "s1 \<equiv> raised g P l s" and "s2 \<equiv> raised g (insert p P) l s"
  shows "settle g (settle g s s1) (raised g {p} l (settle g s s1)) = settle g s s2"
proof -
  let ?u = "settle g s s1"
  let ?v = "raised g {p} l ?u"
  have caps: "y_caps ?v q k = y_caps s2 q k" for q k
    by (cases "y_caps s q k") (auto simp: s1_def s2_def raised_def cut_cut Un_assoc)
  have taint: "y_taint ?v q = y_taint s2 q" for q by (auto simp: s1_def s2_def)
  have h: "holds ?v = holds s2" "client g ?v = client g s2"
    unfolding holds_def client_def caps by simp_all
  have less: "shrinks s s1" "shrinks s1 s2"
  proof -
    show "shrinks s s1" unfolding s1_def by (rule raised_shrinks)
    have "shrinks ?u ?v" by (rule raised_shrinks)
    then show "shrinks s1 s2" unfolding shrinks_def caps settle_same .
  qed
  have holds: "\<exists>q. holds s1 q x b r" if "holds s2 q x b r" for q x b r
    using shrinks_holds[OF less(2) that] by blast
  have "y_queue (settle g ?u ?v) x = y_queue (settle g s s2) x" for x
    unfolding settle_queue h using holds
    by (auto simp: s1_def s2_def settle_queue intro!: filter_cong)
  moreover have "y_calls (settle g ?u ?v) x = y_calls (settle g s s2) x" for x
    unfolding settle_calls h using holds
    by (auto simp: s1_def s2_def settle_calls intro!: filter_cong)
  moreover have "y_mem (settle g ?u ?v) x = y_mem (settle g s s2) x" for x
  proof -
    let ?first = "(\<exists>q. client g s x q \<and> y_taint s1 q \<subseteq> g_label g x) \<and> (\<forall>q. \<not> client g s1 x q)"
    let ?then = "(\<exists>q. client g s1 x q \<and> y_taint s2 q \<subseteq> g_label g x) \<and> (\<forall>q. \<not> client g s2 x q)"
    let ?once = "(\<exists>q. client g s x q \<and> y_taint s2 q \<subseteq> g_label g x) \<and> (\<forall>q. \<not> client g s2 x q)"
    have kept: "y_taint s2 q = y_taint s1 q" if "client g s x q" "\<not> client g s1 x q" for q
    proof -
      have "q \<in> P" using that unfolding s1_def client_def by (metis raised_fields(2))
      then show ?thesis by (simp add: s1_def s2_def)
    qed
    have mono: "y_taint s1 q \<subseteq> y_taint s2 q" for q by (auto simp: s1_def s2_def)
    have "?first \<or> ?then \<longleftrightarrow> ?once"
    proof
      assume "?first \<or> ?then"
      then show ?once using kept shrinks_client[OF less(1)] shrinks_client[OF less(2)] by metis
    next
      assume once: ?once
      then obtain q where q: "client g s x q" "y_taint s2 q \<subseteq> g_label g x" by blast
      show "?first \<or> ?then"
      proof (cases "client g s1 x q")
        case True then show ?thesis using q once by blast
      next
        case False
        then have "\<not> client g s1 x r" for r
          using one q(1) shrinks_client[OF less(1)] unfolding one_client_def by blast
        then show ?thesis using q mono[of q] by blast
      qed
    qed
    moreover have mem: "y_mem s1 x = y_mem s x" "y_mem s2 x = y_mem s x" "y_mem ?v x = y_mem ?u x"
      by (simp_all add: s1_def s2_def)
    have "y_mem (settle g ?u ?v) x = (if ?then then '''' else if ?first then '''' else y_mem s x)"
      by (simp only: settle_mem h taint client_settle mem)
    moreover have "y_mem (settle g s s2) x = (if ?once then '''' else y_mem s x)"
      by (simp only: settle_mem mem)
    ultimately show ?thesis by argo
  qed
  ultimately show ?thesis
    by (intro sys.equality) (simp_all add: fun_eq_iff caps taint del: raised_fields(1), simp_all add: s1_def s2_def)
qed

lemma raise_fold:
  assumes ok: "sys_ok g s"
  shows "monitor_pd \<notin> set ps \<Longrightarrow> fold (\<lambda>p. raise g p l) ps s = settle g s (raised g (set ps) l s)"
proof (induction ps rule: rev_induct)
  case Nil
  then show ?case by (simp add: raised_none settle_idle[OF ok])
next
  case (snoc p ps)
  let ?u = "fold (\<lambda>p. raise g p l) ps s"
  have "raise g p l ?u = settle g ?u (raised g {p} l ?u)"
    by (rule raise_eq[OF sys_ok_raises[OF ok]]) (use snoc.prems in auto)
  then show ?case using snoc settle_raised[OF sys_okD(4)[OF ok], of "set ps" l p] by simp
qed

text \<open>
  What raising the domains in P needs of calls in flight: each caller within L backs
  its own call, and a caller in P is the only one to do so. This is weaker than
  sole_caller, and still holds once a domain has passed on the capability that it
  called with.
\<close>

definition backs_own :: "label \<Rightarrow> pd_id set \<Rightarrow> sys \<Rightarrow> bool" where
  "backs_own L P s \<equiv> \<forall>x b p d. (b, p, d) \<in> set (y_calls s x) \<and> y_taint s p \<subseteq> L \<longrightarrow>
     holds s p x b Call \<and> (p \<in> P \<longrightarrow> (\<forall>q. holds s q x b Call \<longrightarrow> q = p))"

lemma backs_ownD:
  assumes "backs_own L P s" "(b, p, d) \<in> set (y_calls s x)" "y_taint s p \<subseteq> L"
  shows "holds s p x b Call" "p \<in> P \<Longrightarrow> holds s q x b Call \<Longrightarrow> q = p"
  using assms unfolding backs_own_def by blast+

lemma sole_backs_own:
  assumes "sys_ok g s" "sole_caller s"
  shows "backs_own L P s"
  using sys_okD(2)[OF assms(1)] assms(2) unfolding backs_own_def messages_ok_def sole_caller_def by metis

lemma sys_ok_raised:
  assumes ok: "sys_ok g s"
  shows "sys_ok g (settle g s (raised g P l s))"
proof (rule sys_ok_settle[OF ok raised_shrinks])
  show "lines_ok (raised g P l s)"
    by (rule lines_ok_same[OF sys_okD(3)[OF ok]]) (simp add: raised_def option.rel_map option.rel_refl)
  show "clears (g_clear g (k_obj c)) (y_taint (raised g P l s) p)"
    if c: "y_caps (raised g P l s) p k = Some c" "outbound (k_rights c)" for p k c
  proof (cases "p \<in> P")
    case True
    then show ?thesis using c cut_kcap_rights(2) by (auto simp: raised_def)
  next
    case False
    then show ?thesis using c sys_ok_cap(4)[OF ok] by simp
  qed
qed simp_all

lemma raised_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and tight: "tight_config g"
    and own: "backs_own L P s" "backs_own L Q t"
    and same: "\<And>p. y_taint s p \<subseteq> L \<Longrightarrow> p \<in> P \<longleftrightarrow> p \<in> Q"
  shows "ylow g L (settle g s (raised g P l s)) (settle g t (raised g Q l t))"
proof (rule settle_consistent[OF low _ tight ok sys_ok_raised[OF ok(1)] sys_ok_raised[OF ok(2)]
      raised_shrinks raised_shrinks])
  have "ydom_view L (raised g P l s) p = ydom_view L (raised g Q l t) p" for p
  proof (cases "y_taint s p \<subseteq> L")
    case p: True
    have "y_caps (raised g P l s) p = y_caps (raised g Q l t) p"
      using same[OF p] ylow_dom[OF low p] by (auto simp: raised_def fun_eq_iff)
    then show ?thesis using ylow_domD[OF low, of p] same[OF p] ylow_dom[OF low p] p
      by (simp add: ydom_view_def)
  next
    case False
    moreover have "\<not> y_taint t p \<subseteq> L" using False ylow_high[OF low] by blast
    ultimately show ?thesis by (auto simp: ydom_view_def)
  qed
  then show low': "ylow g L (raised g P l s) (raised g Q l t)"
    using low by (simp add: ylow_def fun_eq_iff)
  show "g_kind g x = Some Tool" if "m \<in> set (y_queue (raised g P l s) x) \<union> set (y_calls (raised g P l s) x)" for x m
    using tools_only[OF ok(1)] that by simp
  show "(\<exists>q. holds (raised g P l s) q x b Call) \<longleftrightarrow> (\<exists>q. holds (raised g Q l t) q x b Call)"
    if p: "y_taint (raised g P l s) p \<subseteq> L" and m: "(b, p, d) \<in> set (y_calls (raised g P l s) x)" for x b p d
  proof -
    have p': "y_taint s p \<subseteq> L" "y_taint t p \<subseteq> L"
      using p ylow_high[OF low, of p] by (auto split: if_split_asm)
    have s: "(b, p, d) \<in> set (y_calls s x)" using m by simp
    then have t: "(b, p, d) \<in> set (y_calls t x)" using ylow_calls_iff[OF low p'(1)] by blast
    note s = backs_ownD[OF own(1) s p'(1)] and t = backs_ownD[OF own(2) t p'(2)]
    show ?thesis
    proof (cases "p \<in> P")
      case True
      then have "p \<in> Q" using same[OF p'(1)] by blast
      then have "holds (raised g P l s) q x b Call \<Longrightarrow> q = p" "holds (raised g Q l t) q x b Call \<Longrightarrow> q = p" for q
        using shrinks_holds[OF raised_shrinks] s(2) t(2) True by blast+
      then show ?thesis using ylow_holds[OF low' p] by metis
    next
      case False
      then have "p \<notin> Q" using same[OF p'(1)] by blast
      then have "holds (raised g P l s) p x b Call" "holds (raised g Q l t) p x b Call"
        using False s(1) t(1) by (simp_all add: holds_def)
      then show ?thesis by blast
    qed
  qed
qed auto

lemma raise_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "tight_config g" "backs_own L {p} s" "backs_own L {p} t"
  shows "ylow g L (raise g p l s) (raise g p l t)"
proof (cases "p = monitor_pd")
  case True
  then show ?thesis using assms(1) by (simp add: raise_def)
next
  case False
  show ?thesis unfolding raise_eq[OF assms(2) False] raise_eq[OF assms(3) False]
    by (rule raised_consistent[OF assms]) simp
qed

lemma taint_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (STaint p l) s) (sup_step g (STaint p l) t)"
  using raise_consistent[OF assms(1-3,6) sole_backs_own[OF assms(2,4)] sole_backs_own[OF assms(3,5)]] by simp

lemma high_taint_invisible:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (sup_step g (STaint p l) s)"
  using high_raise_ok[OF assms] by simp

section \<open>Answers\<close>

lemma tell_same: "ylow g L s t \<Longrightarrow> ylow g L (tell P a s) (tell P a t)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def tell_def fun_eq_iff split: if_splits)

lemma tell_high: "(\<And>p. p \<in> P \<Longrightarrow> \<not> y_taint s p \<subseteq> L) \<Longrightarrow> ylow g L s (tell P a s)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def tell_def fun_eq_iff)

lemma settle_tell: "settle g (tell P a s) (tell P a t) = tell P a (settle g s t)"
proof -
  have same: "holds (tell P a u) = holds u" "client g (tell P a u) = client g u" for u
    by (simp_all add: holds_def client_def tell_def fun_eq_iff)
  have fields: "y_caps (tell P a u) = y_caps u" "y_next (tell P a u) = y_next u" "y_mem (tell P a u) = y_mem u"
    "y_recv (tell P a u) = y_recv u" "y_resp (tell P a u) = y_resp u" "y_badges (tell P a u) = y_badges u"
    "y_queue (tell P a u) = y_queue u" "y_calls (tell P a u) = y_calls u"
    "y_seen (tell P a u) p = (if p \<in> P then y_seen u p @ [a] else y_seen u p)" for u p
    by (simp_all add: tell_def)
  show ?thesis
    by (intro sys.equality ext) (auto simp: settle_mem settle_queue settle_calls same fields)
qed

lemma raise_tell: "raise g p l (tell P a s) = tell P a (raise g p l s)"
proof (cases "p = monitor_pd \<or> l \<subseteq> y_taint s p")
  case False
  have "(tell P a s)\<lparr>y_taint := T, y_caps := C\<rparr> = tell P a (s\<lparr>y_taint := T, y_caps := C\<rparr>)" for T C
    by (intro sys.equality) (simp_all add: tell_def fun_eq_iff)
  moreover have "y_caps (tell P a s) = y_caps s" by (simp add: tell_def)
  ultimately show ?thesis using False by (simp add: raise_def settle_tell)
qed (auto simp: raise_def)

lemma raises_tell: "fold (\<lambda>p. raise g p l) ps (tell P a s) = tell P a (fold (\<lambda>p. raise g p l) ps s)"
  by (induction ps arbitrary: s) (simp_all add: raise_tell)

text \<open>
  Whoever is told something with label l is raised by l. If l is within L, both runs
  say the same. If not, the domains that were told are above L afterwards.
\<close>

lemma answer_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and tight: "tight_config g"
    and own: "backs_own L (set ps) s" "backs_own L (set qs) t"
    and same: "\<And>p. y_taint s p \<subseteq> L \<Longrightarrow> p \<in> set ps \<longleftrightarrow> p \<in> set qs"
    and told: "l \<subseteq> L \<Longrightarrow> ps = qs \<and> a = b" and pd: "monitor_pd \<notin> set ps" "monitor_pd \<notin> set qs"
  shows "ylow g L (fold (\<lambda>p. raise g p l) ps (tell (set ps) a s)) (fold (\<lambda>p. raise g p l) qs (tell (set qs) b t))"
proof -
  let ?s = "settle g s (raised g (set ps) l s)" and ?t = "settle g t (raised g (set qs) l t)"
  have after: "ylow g L ?s ?t" by (rule raised_consistent[OF low ok tight own same])
  have "ylow g L (tell (set ps) a ?s) (tell (set qs) b ?t)"
  proof (cases "l \<subseteq> L")
    case True
    then show ?thesis using told tell_same[OF after] by simp
  next
    case False
    then have "ylow g L ?s (tell (set ps) a ?s)" "ylow g L ?t (tell (set qs) b ?t)"
      by (auto intro!: tell_high)
    then show ?thesis using after by (blast intro: ylow_sym ylow_trans)
  qed
  then show ?thesis unfolding raises_tell raise_fold[OF ok(1) pd(1)] raise_fold[OF ok(2) pd(2)] .
qed

section \<open>Tools\<close>

lemma serve_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SServe x) s) (sup_step g (SServe x) t)"
  using assms(1) by (auto simp: ylow_def ydom_view_def yobj_view_def fun_eq_iff split: if_splits)

lemma reply_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SReply x) s) (sup_step g (SReply x) t)"
proof -
  define heard where "heard \<equiv> \<lambda>u :: sys. y_recv u x @ map (snd \<circ> snd) (y_calls u x)"
  define rest where "rest \<equiv> \<lambda>u :: sys. u\<lparr>y_recv := (y_recv u)(x := heard u), y_calls := (y_calls u)(x := [])\<rparr>"
  define callers where "callers \<equiv> \<lambda>u :: sys. map (fst \<circ> snd) (y_calls u x)"
  define answer where "answer \<equiv> \<lambda>u :: sys. Data (g_answer g x (y_resp u x) (heard u))"
  have step: "sup_step g (SReply x) u =
      fold (\<lambda>p. raise g p (g_label g x)) (callers u) (tell (set (callers u)) (answer u) (rest u))" for u
    by (simp add: Let_def heard_def rest_def callers_def answer_def)
  have rest: "sys_ok g (rest u)" "sole_caller (rest u)" "monitor_pd \<notin> set (callers u)"
    if "sys_ok g u" "sole_caller u" for u
  proof -
    show "sys_ok g (rest u)" unfolding rest_def by (rule sys_ok_cong[OF that(1)]) (auto split: if_split_asm)
    show "sole_caller (rest u)" using that(2) by (auto simp: sole_caller_def rest_def holds_def)
    show "monitor_pd \<notin> set (callers u)"
      using sys_okD(2)[OF that(1)] unfolding callers_def messages_ok_def by fastforce
  qed
  have same: "y_recv t x = y_recv s x" "y_resp t x = y_resp s x" "y_calls t x = y_calls s x" if "g_label g x \<subseteq> L"
    using ylow_objD[OF assms(1), of x] that by (simp_all add: yobj_view_def)
  have low: "ylow g L (rest s) (rest t)"
  proof -
    have "ydom_view L (rest s) p = ydom_view L (rest t) p" for p
      using ylow_domD[OF assms(1), of p] by (auto simp: ydom_view_def rest_def fun_eq_iff split: if_splits)
    moreover have "yobj_view g L (rest s) y = yobj_view g L (rest t) y" for y
      using ylow_objD[OF assms(1), of y] same by (auto simp: yobj_view_def rest_def heard_def split: if_splits)
    ultimately show ?thesis using assms(1) by (simp add: ylow_def rest_def fun_eq_iff)
  qed
  have callers: "p \<in> set (callers s) \<longleftrightarrow> p \<in> set (callers t)" if "y_taint (rest s) p \<subseteq> L" for p
  proof -
    have "y_taint s p \<subseteq> L" using that by (simp add: rest_def)
    from ylow_calls_iff[OF assms(1) this] show ?thesis unfolding callers_def by force
  qed
  note s = rest[OF assms(2,4)] and t = rest[OF assms(3,5)]
  show ?thesis unfolding step
    by (rule answer_consistent[OF low s(1) t(1) assms(6) sole_backs_own[OF s(1,2)] sole_backs_own[OF t(1,2)] callers _ s(3) t(3)])
      (use same in \<open>simp_all add: callers_def answer_def heard_def\<close>)
qed

section \<open>Issuing\<close>

lemma add_same: "ylow g L s t \<Longrightarrow> ylow g L (add_kcap p c s) (add_kcap p c t)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def add_kcap_def fun_eq_iff split: if_splits)

lemma badge_same: "ylow g L s t \<Longrightarrow> ylow g L (use_kbadge x b s) (use_kbadge x b t)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def use_kbadge_def fun_eq_iff split: if_splits)

lemma add_keeps_cap:
  assumes "sys_ok g s" "y_caps s q k = Some c"
  shows "y_caps (add_kcap p d s) q k = Some c"
  using sys_ok_cap(3)[OF assms] assms(2) by (auto simp: add_kcap_def)

lemma add_backs_own:
  assumes ok: "sys_ok g s" and sole: "sole_caller s"
  shows "backs_own L {p} (add_kcap p c s)"
  unfolding backs_own_def add_kcap_fields
proof (intro allI impI, elim conjE, intro conjI impI allI)
  fix x b r d
  assume m: "(b, r, d) \<in> set (y_calls s x)" and r: "y_taint s r \<subseteq> L"
  have "holds s r x b Call" using backs_ownD(1)[OF sole_backs_own[OF ok sole] m r] .
  then show "holds (add_kcap p c s) r x b Call" unfolding holds_def using add_keeps_cap[OF ok] by blast
  show "q = r" if "r \<in> {p}" "holds (add_kcap p c s) q x b Call" for q
  proof (cases "q = p")
    case False
    then have "holds s q x b Call" using that(2) by (simp add: holds_def add_kcap_def)
    then show ?thesis using sole m unfolding sole_caller_def by blast
  qed (use that(1) in simp)
qed

lemma issue_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
    and "sys_ok g (add_kcap p c s)" "sys_ok g (add_kcap p c t)"
  shows "ylow g L (issue_kcap g p c s) (issue_kcap g p c t)" and "ylow g L (mint_kcap g p c s) (mint_kcap g p c t)"
  using add_same[OF assms(1)] raise_consistent[OF add_same[OF assms(1)] assms(7,8,6)
      add_backs_own[OF assms(2,4)] add_backs_own[OF assms(3,5)]]
  by (simp_all add: issue_kcap_def mint_kcap_def)

text \<open>Unlike high_issue, this allows a domain within L to pass on what it calls with.\<close>

lemma issue_invisible:
  assumes ok: "sys_ok g s" "sys_ok g (add_kcap p c s)" and sole: "sole_caller s" and tight: "tight_config g"
    and p: "p \<noteq> monitor_pd" and high: "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (issue_kcap g p c s)" and "ylow g L s (mint_kcap g p c s)"
proof -
  let ?u = "add_kcap p c s"
  have own: "backs_own L {p} ?u" by (rule add_backs_own[OF ok(1) sole])
  then have "backs_own L {} ?u" unfolding backs_own_def by blast
  from raised_consistent[OF ylow_refl ok(2,2) tight this own]
  have "ylow g L ?u (raise g p l ?u)" for l
    using high raise_eq[OF ok(2) p] settle_idle[OF ok(2)] by (auto simp: raised_none)
  then show "ylow g L s (issue_kcap g p c s)" "ylow g L s (mint_kcap g p c s)"
    using high_add[OF high] by (auto simp: issue_kcap_def mint_kcap_def intro: ylow_trans)
qed

lemma mint_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SMint p x R b) s) (sup_step g (SMint p x R b) t)"
proof -
  let ?c = "\<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = Some b, k_line = []\<rparr>"
  have badges: "y_badges t = y_badges s" using assms(1) by (simp add: ylow_def)
  note used = badge_same[OF assms(1), of x b]
  let ?go = "\<lambda>u. p \<noteq> monitor_pd \<and> g_kind g x = Some Tool \<and> \<not> unsafe g u p x R"
  have "sole_caller (use_kbadge x b u) = sole_caller u" for u
    by (simp add: sole_caller_def holds_def use_kbadge_def)
  then have sole: "sole_caller (use_kbadge x b s)" "sole_caller (use_kbadge x b t)" using assms(4,5) by simp_all
  have add: "sys_ok g (add_kcap p ?c (use_kbadge x b u))" if "?go u" "sys_ok g u" for u
    by (rule sys_ok_add) (use that in \<open>simp_all add: unsafe_def\<close>)
  show ?thesis
  proof (cases "y_taint s p \<subseteq> L")
    case True
    then have "unsafe g t p x R = unsafe g s p x R" using ylow_dom(1)[OF assms(1)] by (simp add: unsafe_def)
    moreover have "ylow g L (mint_kcap g p ?c (use_kbadge x b s)) (mint_kcap g p ?c (use_kbadge x b t))"
      if "?go s" "?go t"
      using issue_consistent(2)[OF used _ _ sole assms(6) add add] assms(2,3) that by simp
    ultimately show ?thesis using assms(1) used badges by simp
  next
    case False
    then have t: "\<not> y_taint t p \<subseteq> L" using ylow_high[OF assms(1)] by blast
    have "ylow g L (use_kbadge x b s) (mint_kcap g p ?c (use_kbadge x b s))" if "?go s"
      using issue_invisible(2)[OF _ add sole(1) assms(6)] assms(2) that False by simp
    moreover have "ylow g L (use_kbadge x b t) (mint_kcap g p ?c (use_kbadge x b t))" if "?go t"
      using issue_invisible(2)[OF _ add sole(2) assms(6)] assms(3) that t by simp
    ultimately have "ylow g L u v"
      if "u = use_kbadge x b s \<or> ?go s \<and> u = mint_kcap g p ?c (use_kbadge x b s)"
        "v = use_kbadge x b t \<or> ?go t \<and> v = mint_kcap g p ?c (use_kbadge x b t)" for u v
      using that used by (blast intro: ylow_sym ylow_trans)
    then show ?thesis using assms(1) badges by simp
  qed
qed

lemma declassify_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SDeclassify p x b) s) (sup_step g (SDeclassify p x b) t)"
proof -
  have "y_badges t = y_badges s" using assms(1) by (simp add: ylow_def)
  then show ?thesis using assms(1) add_same[OF badge_same[OF assms(1)]] by simp
qed

lemma take_back_same:
  assumes "ylow g L s t"
  shows "ylow g L (take_back g x p s) (take_back g x p t)"
proof -
  have "ydom_view L (take_back g x p s) q = ydom_view L (take_back g x p t) q" for q
    using ylow_domD[OF assms, of q] by (auto simp: ydom_view_def take_back_def split: if_splits)
  moreover have "yobj_view g L (take_back g x p s) y = yobj_view g L (take_back g x p t) y" for y
    using ylow_objD[OF assms, of y] by (auto simp: yobj_view_def take_back_def split: if_splits)
  ultimately show ?thesis using assms by (simp add: ylow_def fun_eq_iff)
qed

lemma sole_take_back: "sole_caller s \<Longrightarrow> sole_caller (take_back g x p s)"
  using shrinks_holds[OF take_back_shrinks[of s g x p]] unfolding sole_caller_def take_back_fields by blast

lemma sys_ok_grant:
  assumes "sys_ok g s" "p \<noteq> monitor_pd" "\<not> unsafe g (grant_from g x p R s) p x R"
  shows "sys_ok g (add_kcap p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None, k_line = []\<rparr>
    (grant_from g x p R s))"
proof (rule sys_ok_add[OF sys_ok_grant_from[OF assms(1)] assms(2)])
  let ?c = "\<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None, k_line = []\<rparr>"
  show "clears (g_clear g (k_obj ?c)) (y_taint (grant_from g x p R s) p)" if "outbound (k_rights ?c)"
    using that assms(3) by (simp add: unsafe_def)
  show "q = p" if "g_kind g (k_obj ?c) = Some Buffer" "k_rights ?c \<inter> {Read, Write} \<noteq> {}"
    "g_server g (k_obj ?c) \<noteq> Some p" "client g (grant_from g x p R s) (k_obj ?c) q" for q
    using that take_back_client[of g x p s q] by (simp add: grant_from_def)
qed simp

lemma grant_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g (SGrant p x R) s) (sup_step g (SGrant p x R) t)"
proof -
  let ?c = "\<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None, k_line = []\<rparr>"
  let ?s = "grant_from g x p R s" and ?t = "grant_from g x p R t"
  have step: "sup_step g (SGrant p x R) u = (if p = monitor_pd \<or> R = {} \<or> Call \<in> R \<or> \<not> is_mem g x then u
      else if unsafe g (grant_from g x p R u) p x R then grant_from g x p R u
      else issue_kcap g p ?c (grant_from g x p R u))" for u
    unfolding sup_step.simps Let_def grant_from_def[symmetric] ..
  have low: "ylow g L ?s ?t" using assms(1) take_back_same[OF assms(1)] by (auto simp: grant_from_def)
  have ok: "sys_ok g ?s" "sys_ok g ?t" using assms(2,3) by (simp_all add: sys_ok_grant_from)
  have sole: "sole_caller ?s" "sole_caller ?t" using assms(4,5) sole_take_back by (simp_all add: grant_from_def)
  show ?thesis
  proof (cases "p = monitor_pd \<or> R = {} \<or> Call \<in> R \<or> \<not> is_mem g x")
    case True
    then show ?thesis unfolding step using assms(1) by simp
  next
    case go: False
    then have p: "p \<noteq> monitor_pd" by blast
    show ?thesis
    proof (cases "y_taint ?s p \<subseteq> L")
      case True
      then have "unsafe g ?t p x R = unsafe g ?s p x R" using ylow_dom(1)[OF low] by (simp add: unsafe_def)
      then show ?thesis unfolding step
        using go low issue_consistent[OF low ok sole assms(6) sys_ok_grant[OF assms(2) p] sys_ok_grant[OF assms(3) p]]
        by simp
    next
      case False
      then have t: "\<not> y_taint ?t p \<subseteq> L" using ylow_high[OF low] by blast
      have "ylow g L ?s (sup_step g (SGrant p x R) s)" unfolding step
        using go ylow_refl issue_invisible[OF ok(1) sys_ok_grant[OF assms(2) p] sole(1) assms(6) p False] by simp
      moreover have "ylow g L ?t (sup_step g (SGrant p x R) t)" unfolding step
        using go ylow_refl issue_invisible[OF ok(2) sys_ok_grant[OF assms(3) p] sole(2) assms(6) p t] by simp
      ultimately show ?thesis using low by (blast intro: ylow_sym ylow_trans)
    qed
  qed
qed

section \<open>A domain within L acts the same way in both runs\<close>

lemma sole_put: "sole_caller (put x d s) = sole_caller s"
proof -
  have "holds (put x d s) = holds s" "y_calls (put x d s) = y_calls s"
    by (simp_all add: holds_def put_def fun_eq_iff)
  then show ?thesis unfolding sole_caller_def by (simp only:)
qed

lemma low_answer:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and sole: "sole_caller s" "sole_caller t"
    and tight: "tight_config g" and p: "p \<noteq> monitor_pd" and told: "l \<subseteq> L \<Longrightarrow> a = b"
  shows "ylow g L (raise g p l (tell {p} a s)) (raise g p l (tell {p} b t))"
  using answer_consistent[OF low ok tight sole_backs_own[OF ok(1) sole(1)] sole_backs_own[OF ok(2) sole(2)],
      of "[p]" "[p]" l a b] p told by simp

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

lemma give_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and sole: "sole_caller s" "sole_caller t"
    and tight: "tight_config g" and p: "y_taint s p \<subseteq> L" and q: "q \<noteq> monitor_pd" and c: "y_caps s p k = Some c"
  defines "after \<equiv> \<lambda>u. if refused_quietly g u p q c then u else issue_kcap g q (derive (p, k) c (k_rights c)) u"
  shows "ylow g L (after s) (after t)"
proof -
  have c': "y_caps t p k = Some c" using ylow_dom(2)[OF low p] c by simp
  show ?thesis
  proof (cases "y_taint s q \<subseteq> L")
    case True
    then have "refused_quietly g t p q c = refused_quietly g s p q c"
      using ylow_dom(1)[OF low p] ylow_dom(1)[OF low True] ylow_client[OF low True]
      by (simp add: refused_quietly_def unsafe_def)
    then show ?thesis unfolding after_def
      using low issue_consistent[OF low ok sole tight sys_ok_give[OF ok(1) c _ q] sys_ok_give[OF ok(2) c' _ q]] by simp
  next
    case False
    then have t: "\<not> y_taint t q \<subseteq> L" using ylow_high[OF low] by blast
    have "ylow g L s (after s)" "ylow g L t (after t)" unfolding after_def
      using ylow_refl issue_invisible[OF ok(1) sys_ok_give[OF ok(1) c _ q] sole(1) tight q False]
        issue_invisible[OF ok(2) sys_ok_give[OF ok(2) c' _ q] sole(2) tight q t] by simp_all
    then show ?thesis using low by (blast intro: ylow_sym ylow_trans)
  qed
qed

lemma low_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g" "y_taint s p \<subseteq> L"
  shows "ylow g L (dom_step g p a s) (dom_step g p a t)"
proof -
  note low = assms(1) and same = ylow_dom[OF assms(1,7)]
  have obj: "y_mem t x = y_mem s x" "y_recv t x = y_recv s x" "y_resp t x = y_resp s x" if "g_label g x \<subseteq> L" for x
    using ylow_objD[OF low, of x] that by (simp_all add: yobj_view_def)
  have tell: "ylow g L (tell {p} b s) (tell {p} b t)" for b by (rule tell_same[OF low])
  have pd: "p \<noteq> monitor_pd" if "y_caps s p k = Some c" for k c by (rule sys_ok_cap(1)[OF assms(2) that])
  show ?thesis
  proof (cases a)
    case (DRead k)
    have "ylow g L (raise g p (g_label g x) (tell {p} (Data [y_mem s x]) s))
        (raise g p (g_label g x) (tell {p} (Data [y_mem t x]) t))" if "y_caps s p k = Some c" for x c
      by (rule low_answer[OF assms(1-6) pd[OF that]]) (simp add: obj)
    then show ?thesis unfolding DRead using tell by (simp add: same Let_def split: option.split)
  next
    case (DWrite k d)
    have "ylow g L (s\<lparr>y_mem := (y_mem s)(x := d)\<rparr>) (t\<lparr>y_mem := (y_mem t)(x := d)\<rparr>)"
      "ylow g L (s\<lparr>y_queue := (y_queue s)(x := y_queue s x @ [m])\<rparr>) (t\<lparr>y_queue := (y_queue t)(x := y_queue t x @ [m])\<rparr>)"
      for x m
      using low by (auto simp: ylow_def ydom_view_def yobj_view_def fun_eq_iff split: if_splits)
    then show ?thesis unfolding DWrite using tell tell_same by (auto simp: same Let_def split: option.split)
  next
    case (DCall k d hold)
    have "ylow g L (s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [m])\<rparr>) (t\<lparr>y_calls := (y_calls t)(x := y_calls t x @ [m])\<rparr>)"
      for x m
      using low by (auto simp: ylow_def ydom_view_def yobj_view_def fun_eq_iff split: if_splits)
    moreover have "ylow g L (tell {p} b (put x d s)) (tell {p} b (put x d t))" for x b
      by (rule tell_same[OF ylow_put[OF low]])
    moreover have "ylow g L
        (raise g p (g_label g x) (tell {p} (Data (g_answer g x (y_resp s x) (y_recv s x @ [d]))) (put x d s)))
        (raise g p (g_label g x) (tell {p} (Data (g_answer g x (y_resp t x) (y_recv t x @ [d]))) (put x d t)))"
      if "y_caps s p k = Some c" for x c
    proof (rule low_answer[OF ylow_put[OF low] _ _ _ _ assms(6) pd[OF that]])
      show "sole_caller (put x d s)" "sole_caller (put x d t)"
        using assms(4,5) by (simp_all add: sole_put)
    qed (use assms(2,3) obj in simp_all)
    ultimately show ?thesis unfolding DCall using tell tell_same by (simp add: same Let_def split: option.split)
  next
    case (DCopy k R)
    then show ?thesis using tell tell_same[OF add_same[OF low]] by (simp add: same split: option.split)
  next
    case (DGive k via q)
    show ?thesis
    proof (cases "\<exists>c v. y_caps s p k = Some c \<and> y_caps s p via = Some v \<and> q \<noteq> monitor_pd \<and> k_rights c \<noteq> {} \<and>
        Grant \<in> k_rights v \<and> g_kind g (k_obj v) = Some Tool \<and> g_server g (k_obj v) = Some q \<and>
        clears (g_clear g (k_obj v)) (y_taint s p)")
      case True
      then obtain c v where c: "y_caps s p k = Some c" "y_caps s p via = Some v" "q \<noteq> monitor_pd" "k_rights c \<noteq> {}"
        "Grant \<in> k_rights v" "g_kind g (k_obj v) = Some Tool" "g_server g (k_obj v) = Some q"
        "clears (g_clear g (k_obj v)) (y_taint s p)" by blast
      show ?thesis unfolding DGive
        using tell_same[OF give_consistent[OF assms c(3,1)]] by (simp add: same c split del: if_split)
    next
      case False
      then have "dom_step g p a s = tell {p} Refused s" "dom_step g p a t = tell {p} Refused t"
        unfolding DGive by (auto simp: same split: option.split)
      then show ?thesis using tell by simp
    qed
  qed (simp add: low)
qed

section \<open>THM-10, THM-13 and THM-14\<close>

text \<open>
  Clean-up goes by badge, so all three theorems need each call in flight to be backed by
  its caller alone (sole_caller). If another domain holds a copy of the capability, that
  domain decides whether the call outlives the caller's own, and the caller then
  learns, by being tainted or not, something that the other domain knew.

  THM-10: a revocation or narrowing shows an observer nothing about how two systems differ.
\<close>

theorem revocation_no_covert_channel:
  assumes "tight_config g" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "ylow g L s t"
  shows "ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t)"
    and "ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)"
  by (rule revoke_consistent[OF assms(6,2-5,1)] narrow_consistent[OF assms(6,2-5,1)])+

text \<open>
  THM-13: when a domain above L loses a capability, the observer cannot tell that anything
  happened, so cannot tell whether the victim held it or had a message queued. The
  exception is a capability that an observable domain holds and that was derived from the
  revoked one, because its holder sees it go.
\<close>

theorem high_revocation_invisible:
  assumes "tight_config g" "sys_ok g s" "sole_caller s" "\<not> y_taint s (fst k) \<subseteq> L"
    and "\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> fst ` set (k_line c)"
  shows "ylow g L s (sup_step g (SRevoke k) s)"
    and "ylow g L s (sup_step g (SNarrow k R) s)"
proof -
  have k: "k \<notin> fst ` set (k_line c)" if "y_taint s p \<subseteq> L" "y_caps s p i = Some c" for p i c
    using assms(5) that by blast
  show "ylow g L s (sup_step g (SRevoke k) s)" "ylow g L s (sup_step g (SNarrow k R) s)"
    by (rule high_revoke_invisible[OF assms(2,3,1,4) k]; assumption)+
qed

text \<open>THM-14: nor can it tell when such a domain loses access because its taint rose.\<close>

theorem high_taint_rise_invisible:
  assumes "tight_config g" "sys_ok g s" "sole_caller s" "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (sup_step g (STaint p l) s)"
  by (rule high_taint_invisible[OF assms(2,3,1,4)])

section \<open>One step\<close>

lemma sup_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
  shows "ylow g L (sup_step g r s) (sup_step g r t)"
proof (cases r)
  case (SGrant p x R)
  show ?thesis unfolding SGrant by (rule grant_consistent[OF assms])
next
  case (SNarrow k R)
  show ?thesis unfolding SNarrow by (rule narrow_consistent[OF assms])
next
  case (SRevoke k)
  show ?thesis unfolding SRevoke by (rule revoke_consistent[OF assms])
next
  case (STaint p l)
  show ?thesis unfolding STaint by (rule taint_consistent[OF assms])
next
  case (SMint p x R b)
  show ?thesis unfolding SMint by (rule mint_consistent[OF assms])
next
  case (SDeclassify p x b)
  show ?thesis unfolding SDeclassify by (rule declassify_consistent[OF assms])
next
  case (SServe x)
  show ?thesis unfolding SServe by (rule serve_consistent[OF assms])
next
  case (SReply x)
  show ?thesis unfolding SReply by (rule reply_consistent[OF assms])
qed

lemma ystep_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and sole: "sole_caller s" "sole_caller t" and tight: "tight_config g"
    and same: "visible g L (release g prog e s) = visible g L (release g prog e t)"
  shows "ylow g L (ystep g prog e s) (ystep g prog e t)"
proof (cases e)
  case (Ask r)
  then show ?thesis using sup_consistent[OF low ok sole tight] by simp
next
  case (Go p)
  show ?thesis
  proof (cases "y_taint s p \<subseteq> L")
    case True
    then show ?thesis
      using Go low_consistent[OF low ok sole tight True] ylow_dom[OF low True] by simp
  next
    case False
    then show ?thesis using Go high_step_consistent[OF low tight ok sole False] same by simp
  qed
qed

section \<open>THM-09\<close>

text \<open>
  Two systems that look the same to an observer at L still look the same after any
  sequence of grants, narrowings, revocations, taints and arbitrary agent behaviour,
  provided the sanitisers released the same visible messages, and provided no call in
  flight was ever backed by a capability that another domain held as well.
\<close>

theorem dynamic_confidentiality:
  assumes "tight_config g" "sys_ok g s" "sys_ok g t" "ylow g L s t"
    and "calls_unshared g prog es s" "calls_unshared g prog es t"
    and "releases g L prog es s = releases g L prog es t"
  shows "ylow g L (yrun g prog es s) (yrun g prog es t)"
  using assms(2-)
proof (induction es arbitrary: s t)
  case Nil
  then show ?case by (simp add: yrun_def)
next
  case (Cons e es)
  note s = calls_unshared_Cons[OF Cons.prems(4)] and t = calls_unshared_Cons[OF Cons.prems(5)]
  have san: "open_sanitisers g" using assms(1) by (simp add: tight_config_def)
  have rel: "visible g L (release g prog e s) = visible g L (release g prog e t)"
    "releases g L prog es (ystep g prog e s) = releases g L prog es (ystep g prog e t)"
    using Cons.prems(6) by simp_all
  have "ylow g L (ystep g prog e s) (ystep g prog e t)"
    by (rule ystep_consistent[OF Cons.prems(3,1,2) s(1) t(1) assms(1) rel(1)])
  from Cons.IH[OF sys_ok_step[OF san Cons.prems(1)] sys_ok_step[OF san Cons.prems(2)] this s(2) t(2) rel(2)]
  show ?case by (simp add: yrun_def)
qed

text \<open>The condition holds by itself if capabilities to tools are never passed on.\<close>

lemma no_passing_unshared: "no_passing es \<Longrightarrow> calls_unshared g prog es (yboot d r)"
  unfolding calls_unshared_def using no_passing_sole private_boot by blast

text \<open>From boot: an external service learns no more about the secrets than was released.\<close>

corollary external_service_learns_only_releases:
  assumes "tight_config g" "\<And>x. g_label g x \<subseteq> L \<Longrightarrow> d x = d' x \<and> r x = r' x" "g_label g snk \<subseteq> L"
    and "calls_unshared g prog es (yboot d r)" "calls_unshared g prog es (yboot d' r')"
    and "releases g L prog es (yboot d r) = releases g L prog es (yboot d' r')"
  shows "y_recv (yrun g prog es (yboot d r)) snk = y_recv (yrun g prog es (yboot d' r')) snk"
proof -
  have "ylow g L (yrun g prog es (yboot d r)) (yrun g prog es (yboot d' r'))"
    by (rule dynamic_confidentiality[OF assms(1) sys_ok_boot sys_ok_boot ylow_boot assms(4-6)])
      (rule assms(2))
  from ylow_objD[OF this, of snk] assms(3) show ?thesis by (simp add: yobj_view_def)
qed

section \<open>Non-vacuity witnesses\<close>

text \<open>
  The hypotheses hold for two different secrets, the agent is tainted, loses the network,
  and something is released.
\<close>

lemma dynamic_confidentiality_nonvacuous:
  fixes s t
  defines "s \<equiv> yboot (x_data ''0'') (\<lambda>_. '''')" and "t \<equiv> yboot (x_data ''1'') (\<lambda>_. '''')"
    and "es \<equiv> x_before @ [Go ''agent'']"
  shows "tight_config x_config \<and> sys_ok x_config s \<and> sys_ok x_config t \<and> ylow x_config {} s t \<and> s \<noteq> t"
    and "calls_unshared x_config x_agent es s \<and> calls_unshared x_config x_agent es t"
    and "releases x_config {} x_agent es s = releases x_config {} x_agent es t"
    and "y_recv (yrun x_config x_agent es s) ''net'' = [''hello'', ''report'']"
    and "\<not> holds (yrun x_config x_agent es s) ''agent'' ''net'' 7 Call"
proof -
  have "ylow x_config {} s t"
    unfolding s_def t_def by (rule ylow_boot) (simp add: x_config_def x_data_def split: if_splits)
  moreover have "y_mem s ''vault'' \<noteq> y_mem t ''vault''"
    by (simp add: s_def t_def yboot_def x_data_def)
  ultimately show "tight_config x_config \<and> sys_ok x_config s \<and> sys_ok x_config t \<and>
      ylow x_config {} s t \<and> s \<noteq> t"
    using x_tight sys_ok_boot by (auto simp: s_def t_def)
  have "no_passing es" by (simp add: es_def no_passing_def x_before_def)
  then show "calls_unshared x_config x_agent es s \<and> calls_unshared x_config x_agent es t"
    unfolding s_def t_def using no_passing_unshared by blast
  have final: "yrun x_config x_agent es (yboot (x_data v) (\<lambda>_. '''')) =
      x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered'']]
        [''hello'', ''report''] {7} {9}" for v
    using x_run[of v] by (simp only: es_def yrun_def fold_append fold_simps o_apply x7)
  have "releases x_config {} x_agent es (yboot (x_data v) (\<lambda>_. '''')) =
      [None, None, None, None, None, None, Some (''net'', ''report'')]" for v
    unfolding es_def x_before_def append.simps releases.simps x0 x1 x2 x3 x4 x5 x6 x_last
    by (simp add: release_def visible_def x_step_defs)
  then show "releases x_config {} x_agent es s = releases x_config {} x_agent es t"
    unfolding s_def t_def by simp
  show "y_recv (yrun x_config x_agent es s) ''net'' = [''hello'', ''report'']"
    unfolding s_def final by (simp add: x_state_def)
  show "\<not> holds (yrun x_config x_agent es s) ''agent'' ''net'' 7 Call"
    unfolding s_def final by (simp add: holds_def x_state_def x_lost_def x_vault_def x_san_def)
qed

text \<open>A victim above L that does hold a capability, next to one that does not.\<close>

lemma revocation_no_covert_channel_nonvacuous:
  "\<exists>s t. sys_ok x_config s \<and> sys_ok x_config t \<and> sole_caller s \<and> sole_caller t \<and>
     tight_config x_config \<and> ylow x_config {} s t \<and> \<not> y_taint s ''agent'' \<subseteq> {} \<and>
     kcap_at s (''agent'', 1) \<noteq> None \<and> kcap_at t (''agent'', 1) = None \<and>
     (\<forall>p i c. y_taint s p \<subseteq> {} \<and> y_caps s p i = Some c \<longrightarrow> (''agent'', 1) \<notin> fst ` set (k_line c))"
proof -
  let ?with = "\<lambda>caps. (yboot (\<lambda>_. '''') (\<lambda>_. ''''))\<lparr>y_taint := (\<lambda>_. {})(''agent'' := {''cred''}),
    y_caps := (\<lambda>_ _. None)(''agent'' := caps), y_next := \<lambda>_. 2\<rparr>"
  let ?s = "?with [1 \<mapsto> x_vault]" and ?t = "?with (\<lambda>_. None)"
  have "sys_ok x_config ?s" "sys_ok x_config ?t"
    by (auto simp: sys_ok_def caps_ok_def messages_ok_def lines_ok_def one_client_def client_def
        yboot_def outbound_def x_vault_def x_config_def monitor_pd_def)
  moreover have "ylow x_config {} ?s ?t"
    by (auto simp: ylow_def ydom_view_def yobj_view_def yboot_def fun_eq_iff)
  moreover have "sole_caller ?s" "sole_caller ?t" by (simp_all add: sole_caller_def yboot_def)
  ultimately show ?thesis
    using x_tight by (intro exI[of _ ?s] exI[of _ ?t]) (auto simp: kcap_at_def yboot_def split: if_split_asm)
qed

end
