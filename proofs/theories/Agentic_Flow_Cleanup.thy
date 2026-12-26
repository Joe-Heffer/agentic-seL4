(*
 * What an observer learns from the monitor's clean-up: nothing. Used by the
 * confidentiality theorems (THM-08 to THM-10, THM-13 and THM-14).
 *)

theory Agentic_Flow_Cleanup
  imports Agentic_Flow_System
begin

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

lemma tools_only:
  "sys_ok g s \<Longrightarrow> m \<in> set (y_queue s x) \<union> set (y_calls s x) \<Longrightarrow> g_kind g x = Some Tool"
  using sys_okD(2)[of g s] unfolding messages_ok_def by (cases m) blast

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

lemma tell_put_same [simp]:
  "sole_caller (tell P a s) = sole_caller s" "sole_caller (put x d s) = sole_caller s"
  "y_taint (tell P a s) = y_taint s" "y_taint (put x d s) = y_taint s"
  by (simp_all add: sole_caller_def holds_def tell_def put_def)

lemma add_backs_own:
  assumes ok: "sys_ok g s" and sole: "sole_caller s"
  shows "backs_own L {p} (add_kcap p c s)"
  unfolding backs_own_def add_kcap_fields
proof (intro allI impI, elim conjE, intro conjI impI allI)
  fix x b r d
  assume m: "(b, r, d) \<in> set (y_calls s x)" and r: "y_taint s r \<subseteq> L"
  have "holds s r x b Call" using backs_ownD(1)[OF sole_backs_own[OF ok sole] m r] .
  then show "holds (add_kcap p c s) r x b Call" by (rule add_keeps_holds[OF ok])
  show "q = r" if "r \<in> {p}" "holds (add_kcap p c s) q x b Call" for q
  proof (cases "q = p")
    case False
    then have "holds s q x b Call" using that(2) by (simp add: holds_def add_kcap_def)
    then show ?thesis using sole m unfolding sole_caller_def by blast
  qed (use that(1) in simp)
qed

section \<open>Losing a server's endpoints with its buffer\<close>

text \<open>
  Every step ends in leave, which takes the endpoints of a server away from a domain
  that lost a buffer there. A domain within L loses the same endpoints in both runs,
  because the observer sees its capabilities. A domain above L holds none that the
  observer sees. Calls in flight need backs_own for the domains that lost a server.
\<close>

definition leavers :: "config \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> pd_id set" where
  "leavers g s t \<equiv> {p. \<exists>S. lost_server g s t p S}"

lemma strip_stays: "p \<notin> leavers g s t \<Longrightarrow> y_caps (strip g s t) p = y_caps t p"
  by (simp add: strip_def unserved_def leavers_def option.map_ident fun_eq_iff)

lemma leavers_same:
  assumes "y_caps t = y_caps s"
  shows "leavers g s t = {}"
proof -
  have "client g t = client g s" using assms by (simp add: client_def fun_eq_iff)
  then show ?thesis by (simp add: leavers_def lost_server_def)
qed

lemma leave_consistent:
  assumes low: "ylow g L s t" "ylow g L s' t'" and ok: "sys_ok g s'" "sys_ok g t'" and tight: "tight_config g"
    and up: "\<And>p. y_taint s p \<subseteq> y_taint s' p" "\<And>p. y_taint t p \<subseteq> y_taint t' p"
    and own: "backs_own L (leavers g s s') s'" "backs_own L (leavers g t t') t'"
  shows "ylow g L (leave g s s') (leave g t t')"
  unfolding leave_def
proof (rule settle_consistent[OF low(2) _ tight ok sys_ok_leave[OF ok(1), unfolded leave_def]
      sys_ok_leave[OF ok(2), unfolded leave_def] strip_shrinks strip_shrinks])
  have lost: "lost_server g t t' p S = lost_server g s s' p S" if p: "y_taint s' p \<subseteq> L" for p S
  proof -
    have "y_taint s p \<subseteq> L" using p up(1) by blast
    then show ?thesis using ylow_client[OF low(1)] ylow_client[OF low(2) p] by (simp add: lost_server_def)
  qed
  have caps: "y_caps (strip g t t') p = y_caps (strip g s s') p" if p: "y_taint s' p \<subseteq> L" for p
    using ylow_dom(2)[OF low(2) p] lost[OF p] by (simp add: strip_def unserved_def)
  have "ydom_view L (strip g s s') p = ydom_view L (strip g t t') p" for p
  proof (cases "y_taint s' p \<subseteq> L")
    case p: True
    then show ?thesis using ylow_domD[OF low(2), of p] caps[OF p] ylow_dom(1)[OF low(2) p]
      by (simp add: ydom_view_def)
  next
    case False
    then show ?thesis using ylow_high[OF low(2), of p] by (simp add: ydom_view_def)
  qed
  moreover have "yobj_view g L (strip g a b) = yobj_view g L b" for a b by (simp add: yobj_view_def fun_eq_iff)
  ultimately show low': "ylow g L (strip g s s') (strip g t t')" using low(2) by (simp add: ylow_def fun_eq_iff)
  show "g_kind g x = Some Tool" if "m \<in> set (y_queue (strip g s s') x) \<union> set (y_calls (strip g s s') x)" for x m
    using tools_only[OF ok(1)] that by simp
  show "(\<exists>q. holds (strip g s s') q x b Call) \<longleftrightarrow> (\<exists>q. holds (strip g t t') q x b Call)"
    if p: "y_taint (strip g s s') p \<subseteq> L" and m: "(b, p, d) \<in> set (y_calls (strip g s s') x)" for x b p d
  proof -
    have p': "y_taint s' p \<subseteq> L" "y_taint t' p \<subseteq> L" using p ylow_high[OF low(2), of p] by simp_all
    have s: "(b, p, d) \<in> set (y_calls s' x)" using m by simp
    then have t: "(b, p, d) \<in> set (y_calls t' x)" using ylow_calls_iff[OF low(2) p'(1)] by blast
    note s = backs_ownD[OF own(1) s p'(1)] and t = backs_ownD[OF own(2) t p'(2)]
    have "lost_server g t t' p = lost_server g s s' p" using lost[OF p'(1)] by (simp add: fun_eq_iff)
    then have same: "p \<in> leavers g t t' \<longleftrightarrow> p \<in> leavers g s s'" by (simp add: leavers_def)
    show ?thesis
    proof (cases "p \<in> leavers g s s'")
      case True
      then have "holds (strip g s s') q x b Call \<Longrightarrow> q = p" "holds (strip g t t') q x b Call \<Longrightarrow> q = p" for q
        using shrinks_holds[OF strip_shrinks] s(2) t(2) same by blast+
      then show ?thesis using ylow_holds[OF low' p] by metis
    next
      case False
      then have "holds (strip g s s') p x b Call" "holds (strip g t t') p x b Call"
        using s(1) t(1) same strip_stays by (simp_all add: holds_def)
      then show ?thesis by blast
    qed
  qed
qed simp_all

section \<open>What a step leaves for the clean-up\<close>

text \<open>Taints only grow, and backs_own holds for the domains that lose a server.\<close>

definition ready :: "config \<Rightarrow> label \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> bool" where
  "ready g L s t \<equiv> (\<forall>p. y_taint s p \<subseteq> y_taint t p) \<and> backs_own L (leavers g s t) t"

lemma ready_sole:
  "sys_ok g t \<Longrightarrow> sole_caller t \<Longrightarrow> (\<And>p. y_taint s p \<subseteq> y_taint t p) \<Longrightarrow> ready g L s t"
  using sole_backs_own by (simp add: ready_def)

lemma sole_less:
  assumes "sole_caller s" "\<And>q x b. holds t q x b Call \<Longrightarrow> holds s q x b Call"
    and "\<And>x. set (y_calls t x) \<subseteq> set (y_calls s x)"
  shows "sole_caller t"
  using assms unfolding sole_caller_def by blast

lemma sole_settle: "sole_caller t \<Longrightarrow> sole_caller (settle g s t)"
  by (erule sole_less) (auto simp: settle_calls)

lemma sole_shrinks: "sole_caller s \<Longrightarrow> shrinks s t \<Longrightarrow> y_calls t = y_calls s \<Longrightarrow> sole_caller t"
  by (erule sole_less) (auto intro: shrinks_holds)

lemma sole_raise: "sole_caller s \<Longrightarrow> sole_caller (raise g p l s)"
  using sole_settle[OF sole_shrinks[OF _ raised_shrinks]] by (simp add: raise_raised)

lemma sole_raises: "sole_caller s \<Longrightarrow> sole_caller (fold (\<lambda>p. raise g p l) ps s)"
  by (induction ps arbitrary: s) (simp_all add: sole_raise)

lemma raise_up: "y_taint s p \<subseteq> y_taint (raise g q l s) p"
  by (simp add: raise_raised)

lemma raises_up: "y_taint s p \<subseteq> y_taint (fold (\<lambda>p. raise g p l) ps s) p"
proof (induction ps arbitrary: s)
  case (Cons q ps)
  then show ?case using raise_up[of s p g q l] by fastforce
qed simp

lemma sole_take_back: "sole_caller s \<Longrightarrow> sole_caller (take_back g x p s)"
  using shrinks_holds[OF take_back_shrinks[of s g x p]] unfolding sole_caller_def take_back_fields by blast

text \<open>Issuing a capability with a badge, and then raising its holder.\<close>

lemma ready_add:
  fixes s
  assumes ok: "sys_ok g s" "sys_ok g (add_kcap p c s)" and sole: "sole_caller s"
    and t: "t = add_kcap p c s \<or> t = raise g p l (add_kcap p c s)"
    and caps: "y_caps s0 = y_caps s" and taint: "y_taint s0 = y_taint s"
  shows "ready g L s0 t"
proof -
  let ?u = "add_kcap p c s"
  have own: "backs_own L {p} ?u" by (rule add_backs_own[OF ok(1) sole])
  have up: "y_taint s0 q \<subseteq> y_taint t q" for q using t raise_up[of ?u q g p l] taint by auto
  have others: "y_caps t q = y_caps s0 q" if "q \<noteq> p" for q
    using t that caps by (auto simp: raise_raised add_kcap_def)
  have "client g t x q = client g s0 x q" if "q \<noteq> p" for x q using others[OF that] by (simp add: client_def)
  then have leave: "leavers g s0 t \<subseteq> {p}" unfolding leavers_def lost_server_def by blast
  have "backs_own L {p} t"
    using t
  proof
    assume r: "t = raise g p l ?u"
    have less: "holds t q x b Call \<Longrightarrow> holds ?u q x b Call" for q x b
      unfolding r raise_raised using shrinks_holds[OF raised_shrinks] by (auto split: if_split_asm)
    have calls: "set (y_calls t x) \<subseteq> set (y_calls ?u x)" for x
      unfolding r raise_raised by (auto simp: settle_calls split: if_split_asm)
    have okt: "sys_ok g t" unfolding r by (rule sys_ok_raise[OF ok(2)])
    show ?thesis
      unfolding backs_own_def
    proof (intro allI impI, elim conjE, intro conjI impI allI)
      fix x b r' d assume m: "(b, r', d) \<in> set (y_calls t x)" and low: "y_taint t r' \<subseteq> L"
      have m': "(b, r', d) \<in> set (y_calls ?u x)" using m calls by blast
      have low': "y_taint ?u r' \<subseteq> L" using low raise_up[of ?u r' g p l] unfolding r by blast
      note u = backs_ownD[OF own m' low']
      show "q = r'" if "r' \<in> {p}" "holds t q x b Call" for q using u(2)[OF that(1)] less that(2) by blast
      show "holds t r' x b Call"
      proof (cases "r' = p")
        case True
        obtain q where q: "holds t q x b Call" using sys_okD(2)[OF okt] m unfolding messages_ok_def by blast
        then have "q = r'" using u(2) less True by blast
        then show ?thesis using q by simp
      next
        case False
        then have "y_caps t r' = y_caps ?u r'" unfolding r by (simp add: raise_raised)
        then show ?thesis using u(1) by (simp add: holds_def)
      qed
    qed
  qed (simp add: own)
  then show ?thesis using leave up unfolding ready_def backs_own_def by blast
qed

lemma ready_same:
  assumes "sys_ok g s" "sole_caller s" "y_caps t = y_caps s" "y_taint t = y_taint s"
    and "\<And>x b p d. (b, p, d) \<in> set (y_calls t x) \<Longrightarrow> (b, p, d) \<in> set (y_calls s x) \<or> holds s p x b Call"
  shows "ready g L s t"
proof -
  have "holds t = holds s" using assms(3) by (simp add: holds_def fun_eq_iff)
  moreover have "holds s p x b Call" if m: "(b, p, d) \<in> set (y_calls t x)" and p: "y_taint s p \<subseteq> L" for x b p d
    using assms(5)[OF m] backs_ownD(1)[OF sole_backs_own[OF assms(1,2)] _ p] by blast
  ultimately show ?thesis
    using assms(4) unfolding ready_def leavers_same[OF assms(3)] backs_own_def by simp blast
qed

lemma ready_sup:
  assumes ok: "sys_ok g s" and sole: "sole_caller s" and san: "open_sanitisers g"
  shows "ready g L s (sup_raw g r s)"
proof (cases r)
  case (SGrant p x R)
  let ?c = "\<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None, k_line = []\<rparr>"
  let ?t = "grant_from g x p R s"
  have t: "sole_caller ?t" using sole sole_take_back by (simp add: grant_from_def)
  have "sole_caller (add_kcap p ?c ?t)"
    by (rule sole_less[OF t]) (auto simp: holds_def add_kcap_at split: if_split_asm)
  then have "sole_caller (issue_kcap g p ?c ?t)" by (simp add: issue_kcap_def sole_raise)
  then have "sole_caller (sup_raw g r s)" unfolding SGrant sup_raw_grant using sole t by simp
  moreover have "y_taint s q \<subseteq> y_taint (sup_raw g r s) q" for q
  proof -
    have "y_taint ?t = y_taint s" by (simp add: grant_from_def)
    then show ?thesis unfolding SGrant sup_raw_grant issue_kcap_def
      using raise_up[of "add_kcap p ?c ?t" q g p "g_label g x"] by simp
  qed
  ultimately show ?thesis by (rule ready_sole[OF sys_ok_sup_raw[OF ok san]])
next
  case (SMint p x R b)
  let ?c = "\<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = Some b, k_line = []\<rparr>" and ?u = "use_kbadge x b s"
  have u: "sole_caller ?u" "y_caps ?u = y_caps s" "sys_ok g ?u"
    using sole ok by (simp_all only: sys_ok_use_badge) (simp_all add: sole_caller_def holds_def use_kbadge_def)
  have "ready g L s s" "ready g L s ?u"
    using ready_sole[OF ok sole] ready_sole[OF u(3,1)] by simp_all
  moreover have "ready g L s (mint_kcap g p ?c ?u)" if "\<not> unsafe g s p x R" "g_kind g x = Some Tool" "p \<noteq> monitor_pd"
  proof (rule ready_add[OF u(3) _ u(1), where l = "g_label g x" and c = ?c and p = p])
    show "sys_ok g (add_kcap p ?c ?u)" by (rule sys_ok_add[OF u(3)]) (use that in \<open>simp_all add: unsafe_def\<close>)
  qed (simp_all add: mint_kcap_def u(2))
  ultimately show ?thesis unfolding SMint by simp
next
  case (SDeclassify p x b)
  let ?c = "\<lparr>k_obj = x, k_rights = {Call}, k_issued = {Call}, k_badge = Some b, k_line = []\<rparr>" and ?u = "use_kbadge x b s"
  have u: "sole_caller ?u" "y_caps ?u = y_caps s" "sys_ok g ?u"
    using sole ok by (simp_all only: sys_ok_use_badge) (simp_all add: sole_caller_def holds_def use_kbadge_def)
  have "ready g L s (add_kcap p ?c ?u)" if "g_kind g x = Some Sanitiser" "p \<noteq> monitor_pd"
  proof (rule ready_add[OF u(3) _ u(1), where c = ?c and p = p])
    show "sys_ok g (add_kcap p ?c ?u)"
      by (rule sys_ok_add[OF u(3)]) (use san that in \<open>simp_all add: open_sanitisers_def clears_def\<close>)
  qed (simp_all add: u(2))
  then show ?thesis unfolding SDeclassify using ready_sole[OF ok sole] by simp
next
  case (SNarrow k R)
  have "sole_caller (settle g s (without k e s))" if "weakened s k e" for e
    by (rule sole_settle, rule sole_shrinks[OF sole without_shrinks[OF that]]) simp
  then have "sole_caller (sup_raw g r s)" unfolding SNarrow using sole
    by (auto split: option.split simp: without_def[symmetric] kfewer_def)
  moreover have "y_taint (sup_raw g r s) = y_taint s" unfolding SNarrow
    by (simp add: without_def[symmetric] split: option.split)
  ultimately show ?thesis by (intro ready_sole[OF sys_ok_sup_raw[OF ok san]]) simp_all
next
  case (SRevoke k)
  have "sole_caller (settle g s (without k None s))"
    by (rule sole_settle, rule sole_shrinks[OF sole without_shrinks]) simp_all
  then have "sole_caller (sup_raw g r s)" unfolding SRevoke using sole
    by (simp split: option.split add: without_def[symmetric])
  moreover have "y_taint (sup_raw g r s) = y_taint s" unfolding SRevoke
    by (simp add: without_def[symmetric] split: option.split)
  ultimately show ?thesis by (intro ready_sole[OF sys_ok_sup_raw[OF ok san]]) simp_all
next
  case (STaint p l)
  have "sole_caller (sup_raw g r s)" unfolding STaint using sole_raise[OF sole] by simp
  then show ?thesis by (rule ready_sole[OF sys_ok_sup_raw[OF ok san]]) (simp add: STaint raise_up)
next
  case (SServe x)
  show ?thesis unfolding SServe by (rule ready_same[OF ok sole]) simp_all
next
  case (SReply x)
  have rest: "sole_caller (s\<lparr>y_recv := (y_recv s)(x := d), y_calls := (y_calls s)(x := [])\<rparr>)" for d
    by (rule sole_less[OF sole]) (auto simp: holds_def)
  have "sole_caller (sup_raw g r s)" unfolding SReply by (simp add: Let_def sole_raises rest)
  moreover have "y_taint s q \<subseteq> y_taint (sup_raw g r s) q" for q
  proof -
    let ?ps = "map (fst \<circ> snd) (y_calls s x)" and ?d = "y_recv s x @ map (snd \<circ> snd) (y_calls s x)"
    let ?u = "tell (set ?ps) (Data (g_answer g x (y_resp s x) ?d))
        (s\<lparr>y_recv := (y_recv s)(x := ?d), y_calls := (y_calls s)(x := [])\<rparr>)"
    have "y_taint ?u q \<subseteq> y_taint (fold (\<lambda>p. raise g p (g_label g x)) ?ps ?u) q" by (rule raises_up)
    moreover have "sup_raw g r s = fold (\<lambda>p. raise g p (g_label g x)) ?ps ?u" by (simp only: SReply sup_raw.simps Let_def)
    ultimately show ?thesis by simp
  qed
  ultimately show ?thesis by (rule ready_sole[OF sys_ok_sup_raw[OF ok san]])
qed

lemma ready_dom:
  assumes ok: "sys_ok g s" and sole: "sole_caller s"
  shows "ready g L s (dom_raw g p a s)"
proof -
  have idle: "ready g L s t" if "y_caps t = y_caps s" "y_taint t = y_taint s" "y_calls t = y_calls s" for t
    by (rule ready_same[OF ok sole that(1,2)]) (simp add: that(3))
  have tells: "ready g L s (tell P b t) = ready g L s t" for P b t
    by (simp add: ready_def tell_def leavers_def lost_server_def client_def backs_own_def holds_def)
  have raised: "ready g L s (raise g p l t)"
    if "sys_ok g t" "sole_caller t" "y_taint t = y_taint s" for t l
    by (rule ready_sole[OF sys_ok_raise[OF that(1)] sole_raise[OF that(2)]]) (metis raise_up that(3))
  have refused: "ready g L s (tell P b s)" for P b unfolding tells by (rule idle) simp_all
  show ?thesis
  proof (cases a)
    case (DRead k)
    then show ?thesis using refused raised[of "tell {p} b s" for b] ok sole
      by (auto simp: Let_def split: option.split)
  next
    case (DWrite k d)
    have "ready g L s (s\<lparr>y_mem := m\<rparr>)" "ready g L s (s\<lparr>y_queue := q\<rparr>)" for m q by (rule idle; simp)+
    then show ?thesis unfolding DWrite using refused by (auto simp: Let_def tells split: option.split)
  next
    case (DCall k d hold)
    have put: "ready g L s (put x d s)" for x by (rule idle) (simp_all add: put_def)
    have held: "ready g L s (s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [(b, p, d)])\<rparr>)"
      if "y_caps s p k = Some c" "k_obj c = x" "k_badge c = Some b" "Call \<in> k_rights c" for c x b
      by (rule ready_same[OF ok sole]) (use that in \<open>auto simp: holds_def split: if_split_asm\<close>)
    have "ready g L s (raise g p l (tell {p} b (put x d s)))" for l b x
      by (rule raised) (use ok sole in simp_all)
    then show ?thesis unfolding DCall using refused put held by (auto simp: Let_def tells split: option.split)
  next
    case (DCopy k R)
    have "ready g L s (add_kcap p (derive (p, k) c R) s)"
      if c: "y_caps s p k = Some c" "R \<subseteq> k_rights c" "R \<noteq> {}" for c
    proof (rule ready_sole)
      have "sys_ok g (dom_raw g p a s)" by (rule sys_ok_dom_raw[OF ok])
      then show "sys_ok g (add_kcap p (derive (p, k) c R) s)" using c DCopy by simp
      show "sole_caller (add_kcap p (derive (p, k) c R) s)"
      proof (rule sole_less[OF sole])
        fix q x b assume h: "holds (add_kcap p (derive (p, k) c R) s) q x b Call"
        then obtain i e where e: "y_caps (add_kcap p (derive (p, k) c R) s) q i = Some e" "k_obj e = x"
          "k_badge e = Some b" "Call \<in> k_rights e" unfolding holds_def by blast
        show "holds s q x b Call"
        proof (cases "q = p \<and> i = y_next s p")
          case True
          then have "e = derive (p, k) c R" using e(1) by (simp add: add_kcap_at)
          then show ?thesis using True e(2-4) c(1,2) unfolding holds_def by auto
        next
          case False
          then have "y_caps s q i = Some e" using e(1) unfolding add_kcap_at by (simp only: if_False)
          then show ?thesis using e(2-4) unfolding holds_def by blast
        qed
      qed simp
    qed simp
    then show ?thesis unfolding DCopy using refused by (auto simp: tells split: option.split)
  next
    case (DGive k via q)
    have "ready g L s (issue_kcap g q (derive (p, k) c (k_rights c)) s)"
      if c: "y_caps s p k = Some c" "\<not> refused_quietly g s p q c" "q \<noteq> monitor_pd" for c
      by (rule ready_add[OF ok sys_ok_give[OF ok c] sole, where l = "g_label g (k_obj c)"])
        (simp_all add: issue_kcap_def)
    moreover have "ready g L s s" by (rule idle) simp_all
    ultimately show ?thesis unfolding DGive using refused by (auto simp: tells split: option.split)
  next
    case DIdle
    then show ?thesis using idle by simp
  qed
qed

lemma ready_consistent:
  assumes "ylow g L s t" "ylow g L s' t'" "sys_ok g s'" "sys_ok g t'" "tight_config g" "ready g L s s'" "ready g L t t'"
  shows "ylow g L (leave g s s') (leave g t t')"
  using leave_consistent[OF assms(1-5)] assms(6,7) unfolding ready_def by blast

lemma leave_invisible:
  assumes "ylow g L s s'" "sys_ok g s" "sys_ok g s'" "sole_caller s" "tight_config g" "ready g L s s'"
  shows "ylow g L s (leave g s s')"
proof -
  have "ylow g L (leave g s s) (leave g s s')"
    by (rule ready_consistent[OF ylow_refl assms(1-3,5) _ assms(6)]) (rule ready_sole[OF assms(2,4)], simp)
  then show ?thesis using leave_idle[OF assms(2) refl] by simp
qed

lemma tight_open: "tight_config g \<Longrightarrow> open_sanitisers g"
  by (simp add: tight_config_def)

lemma sup_leave_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
    and "ylow g L (sup_raw g r s) (sup_raw g r t)"
  shows "ylow g L (sup_step g r s) (sup_step g r t)"
proof -
  note san = tight_open[OF assms(6)]
  show ?thesis unfolding sup_step_def
    by (rule ready_consistent[OF assms(1,7) sys_ok_sup_raw[OF assms(2) san] sys_ok_sup_raw[OF assms(3) san] assms(6)
          ready_sup[OF assms(2,4) san] ready_sup[OF assms(3,5) san]])
qed

lemma sup_leave_invisible:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "ylow g L s (sup_raw g r s)"
  shows "ylow g L s (sup_step g r s)"
proof -
  note san = tight_open[OF assms(3)]
  show ?thesis unfolding sup_step_def
    by (rule leave_invisible[OF assms(4,1) sys_ok_sup_raw[OF assms(1) san] assms(2,3) ready_sup[OF assms(1,2) san]])
qed

lemma dom_leave_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "sole_caller s" "sole_caller t" "tight_config g"
    and "ylow g L (dom_raw g p a s) (dom_raw g p a t)"
  shows "ylow g L (dom_step g p a s) (dom_step g p a t)"
  unfolding dom_step_def
  by (rule ready_consistent[OF assms(1,7) sys_ok_dom_raw[OF assms(2)] sys_ok_dom_raw[OF assms(3)] assms(6)
        ready_dom[OF assms(2,4)] ready_dom[OF assms(3,5)]])

lemma dom_leave_invisible:
  assumes "sys_ok g s" "sole_caller s" "tight_config g" "ylow g L s (dom_raw g p a s)"
  shows "ylow g L s (dom_step g p a s)"
  unfolding dom_step_def
  by (rule leave_invisible[OF assms(4,1) sys_ok_dom_raw[OF assms(1)] assms(2,3) ready_dom[OF assms(1,2)]])

end
