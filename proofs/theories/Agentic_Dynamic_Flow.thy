(*
 * Information flow security when permissions change after boot (THM-12).
 * Design and scope: docs/spec/proofs.md, "Permissions that change after boot".
 * Session Agentic_seL4 is checked with Isabelle2025-2 (quick_and_dirty=false).
 *)

theory Agentic_Dynamic_Flow
  imports Agentic_Invariants
begin

section \<open>State\<close>

text \<open>
  Authority is abstracted from individual capabilities to the rights each domain
  holds on each object. Everything here except the clearances changes at run time.
\<close>

datatype obs = Data "string list" | Done | Refused

record flow_state =
  f_taint :: "pd_id \<Rightarrow> label"
  f_auth  :: "pd_id \<Rightarrow> obj_id \<Rightarrow> right set"
  f_label :: "obj_id \<Rightarrow> label"
  f_data  :: "obj_id \<Rightarrow> string list"
  f_seen  :: "pd_id \<Rightarrow> obs list"

type_synonym clearances = "obj_id \<Rightarrow> clearance"

definition clears :: "clearance \<Rightarrow> label \<Rightarrow> bool" where
  "clears c l \<equiv> case c of None \<Rightarrow> True | Some C \<Rightarrow> l \<subseteq> C"

definition outbound :: "right set \<Rightarrow> bool" where
  "outbound R \<equiv> Write \<in> R \<or> Call \<in> R"

section \<open>Transitions\<close>

text \<open>Requests made by the supervisor after boot. Grant covers grant and mint.\<close>

datatype request =
    Grant_Cap pd_id obj_id "right set"
  | Narrow_Cap pd_id obj_id "right set"
  | Revoke_Cap pd_id obj_id
  | Taint_Dom pd_id label
  | Wipe_Obj obj_id

text \<open>What a domain can attempt. Give passes rights on over an endpoint.\<close>

datatype action =
    Read_Obj obj_id
  | Write_Obj obj_id string
  | Call_Obj obj_id string
  | Give obj_id pd_id obj_id "right set"
  | Idle

text \<open>
  A domain is an arbitrary function of what it can see: its observations, its
  taint and its current rights. A compromised agent is one such function.
\<close>

type_synonym strategy =
  "obs list \<Rightarrow> label \<Rightarrow> (obj_id \<Rightarrow> right set) \<Rightarrow> action"

datatype event = Request request | Run pd_id

definition see :: "pd_id \<Rightarrow> obs \<Rightarrow> flow_state \<Rightarrow> flow_state" where
  "see p x s \<equiv> s\<lparr>f_seen := (f_seen s)(p := f_seen s p @ [x])\<rparr>"

text \<open>Raising a taint withdraws outbound rights that the new taint does not permit.\<close>

definition raise_taint ::
  "clearances \<Rightarrow> pd_id \<Rightarrow> label \<Rightarrow> flow_state \<Rightarrow> flow_state" where
  "raise_taint clr p l s \<equiv>
    s\<lparr>f_taint := (f_taint s)(p := f_taint s p \<union> l),
      f_auth := (f_auth s)(p := \<lambda>x.
        if clears (clr x) (f_taint s p \<union> l) then f_auth s p x
        else f_auth s p x - {Write, Call})\<rparr>"

definition add_rights ::
  "clearances \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> right set \<Rightarrow> flow_state \<Rightarrow> flow_state" where
  "add_rights clr p x R s \<equiv>
    if outbound R \<and> \<not> clears (clr x) (f_taint s p) then s
    else
      let s' = s\<lparr>f_auth := (f_auth s)(p := (f_auth s p)(x := f_auth s p x \<union> R))\<rparr>
      in if Read \<in> R then raise_taint clr p (f_label s x) s' else s'"

fun do_request :: "clearances \<Rightarrow> request \<Rightarrow> flow_state \<Rightarrow> flow_state" where
  "do_request clr (Grant_Cap p x R) s = add_rights clr p x R s"
| "do_request clr (Narrow_Cap p x R) s =
     s\<lparr>f_auth := (f_auth s)(p := (f_auth s p)(x := f_auth s p x \<inter> R))\<rparr>"
| "do_request clr (Revoke_Cap p x) s =
     s\<lparr>f_auth := (f_auth s)(p := (f_auth s p)(x := {}))\<rparr>"
| "do_request clr (Taint_Dom p l) s = raise_taint clr p l s"
| "do_request clr (Wipe_Obj x) s = s\<lparr>f_data := (f_data s)(x := [])\<rparr>"

text \<open>
  Actions check possession of a right and nothing else, as the kernel does.
  A write raises the object's label. A call returns everything the tool holds,
  the worst case for a tool server. The outcome of Give is hidden from the
  sender when it depends on the recipient, whose taint may be secret.
\<close>

fun do_action ::
  "clearances \<Rightarrow> pd_id \<Rightarrow> action \<Rightarrow> flow_state \<Rightarrow> flow_state" where
  "do_action clr p (Read_Obj x) s =
     (if Read \<in> f_auth s p x
      then raise_taint clr p (f_label s x) (see p (Data (f_data s x)) s)
      else see p Refused s)"
| "do_action clr p (Write_Obj x d) s =
     (if Write \<in> f_auth s p x
      then see p Done (s\<lparr>f_data := (f_data s)(x := [d]),
                        f_label := (f_label s)(x := f_label s x \<union> f_taint s p)\<rparr>)
      else see p Refused s)"
| "do_action clr p (Call_Obj x d) s =
     (if Call \<in> f_auth s p x
      then raise_taint clr p (f_label s x)
        (see p (Data (f_data s x)) (s\<lparr>f_data := (f_data s)(x := f_data s x @ [d])\<rparr>))
      else see p Refused s)"
| "do_action clr p (Give via q x R) s =
     (if Grant \<in> f_auth s p via \<and> R \<subseteq> f_auth s p x
      then see p Done
        (if f_taint s p \<subseteq> f_taint s q then add_rights clr q x R s else s)
      else see p Refused s)"
| "do_action clr p Idle s = s"

fun step ::
  "clearances \<Rightarrow> (pd_id \<Rightarrow> strategy) \<Rightarrow> event \<Rightarrow> flow_state \<Rightarrow> flow_state" where
  "step clr prog (Request r) s = do_request clr r s"
| "step clr prog (Run p) s =
     do_action clr p (prog p (f_seen s p) (f_taint s p) (f_auth s p)) s"

definition run ::
  "clearances \<Rightarrow> (pd_id \<Rightarrow> strategy) \<Rightarrow> event list \<Rightarrow> flow_state \<Rightarrow> flow_state" where
  "run clr prog es s \<equiv> fold (step clr prog) es s"

section \<open>Invariants\<close>

text \<open>I5 on the abstract state.\<close>

definition flow_ok :: "clearances \<Rightarrow> flow_state \<Rightarrow> bool" where
  "flow_ok clr s \<equiv>
    \<forall>p x. outbound (f_auth s p x) \<longrightarrow> clears (clr x) (f_taint s p)"

text \<open>
  An object admits only labels it already carries, so no write can raise its label.
  This is a condition on how the system is configured at boot.
\<close>

definition tight :: "clearances \<Rightarrow> (obj_id \<Rightarrow> label) \<Rightarrow> bool" where
  "tight clr lab \<equiv> \<forall>x. \<exists>C. clr x = Some C \<and> C \<subseteq> lab x"

lemmas flow_defs =
  see_def raise_taint_def add_rights_def outbound_def clears_def Let_def

lemma tight_outbound:
  assumes "tight clr (f_label s)" "flow_ok clr s" "outbound (f_auth s p x)"
  shows "f_taint s p \<subseteq> f_label s x"
proof -
  obtain C where C: "clr x = Some C" "C \<subseteq> f_label s x"
    using assms(1) unfolding tight_def by blast
  have "clears (clr x) (f_taint s p)"
    using assms(2,3) unfolding flow_ok_def by blast
  with C show ?thesis by (auto simp: clears_def)
qed

lemma flow_ok_see: "flow_ok clr (see p x s) = flow_ok clr s"
  by (simp add: flow_ok_def see_def)

lemma flow_ok_raise: "flow_ok clr s \<Longrightarrow> flow_ok clr (raise_taint clr p l s)"
  by (auto simp: flow_ok_def raise_taint_def outbound_def)

lemma flow_ok_add:
  assumes "flow_ok clr s"
  shows "flow_ok clr (add_rights clr p x R s)"
proof (cases "outbound R \<and> \<not> clears (clr x) (f_taint s p)")
  case True
  then show ?thesis using assms by (simp add: add_rights_def)
next
  case False
  let ?s = "s\<lparr>f_auth := (f_auth s)(p := (f_auth s p)(x := f_auth s p x \<union> R))\<rparr>"
  have "flow_ok clr ?s"
    using assms False by (auto simp: flow_ok_def outbound_def)
  then show ?thesis
    using False by (auto simp: add_rights_def Let_def intro: flow_ok_raise)
qed

lemma flow_ok_request: "flow_ok clr s \<Longrightarrow> flow_ok clr (do_request clr r s)"
  by (cases r) (auto simp: flow_ok_add flow_ok_raise, auto simp: flow_ok_def outbound_def)

lemma flow_ok_action: "flow_ok clr s \<Longrightarrow> flow_ok clr (do_action clr p a s)"
  by (cases a)
    (auto simp: flow_ok_see flow_ok_add intro!: flow_ok_raise, auto simp: flow_ok_def)

lemma flow_ok_step: "flow_ok clr s \<Longrightarrow> flow_ok clr (step clr prog e s)"
  by (cases e) (simp_all add: flow_ok_request flow_ok_action)

lemma flow_ok_run: "flow_ok clr s \<Longrightarrow> flow_ok clr (run clr prog es s)"
  unfolding run_def by (induction es arbitrary: s) (simp_all add: flow_ok_step)

lemma taint_grows_step: "f_taint s p \<subseteq> f_taint (step clr prog e s) p"
proof (cases e)
  case (Request r)
  then show ?thesis by (cases r) (auto simp: flow_defs)
next
  case (Run q)
  then show ?thesis
    by (cases "prog q (f_seen s q) (f_taint s q) (f_auth s q)") (auto simp: flow_defs)
qed

lemma taint_grows_run: "f_taint s p \<subseteq> f_taint (run clr prog es s) p"
  unfolding run_def
proof (induction es arbitrary: s)
  case (Cons e es)
  show ?case
    using subset_trans[OF taint_grows_step Cons.IH] by simp
qed simp

lemma label_raise [simp]: "f_label (raise_taint clr p l s) = f_label s"
  by (simp add: raise_taint_def)

lemma label_add [simp]: "f_label (add_rights clr p x R s) = f_label s"
  by (simp add: add_rights_def Let_def)

lemma label_see [simp]: "f_label (see p x s) = f_label s"
  by (simp add: see_def)

lemma label_step:
  assumes "tight clr (f_label s)" "flow_ok clr s"
  shows "f_label (step clr prog e s) = f_label s"
proof (cases e)
  case (Request r)
  then show ?thesis by (cases r) simp_all
next
  case (Run p)
  have "Write \<in> f_auth s p x \<Longrightarrow> f_label s x \<union> f_taint s p = f_label s x" for x
    using tight_outbound[OF assms, of p x] by (auto simp: outbound_def)
  then show ?thesis
    using Run by (cases "prog p (f_seen s p) (f_taint s p) (f_auth s p)") auto
qed

section \<open>What an observer at level L can see\<close>

text \<open>
  An observer at level L sees every domain whose taint is within L, with its rights
  and observations, and the contents of every object whose label is within L.
  Labels are public. A domain above L is known only to be above L.
\<close>

definition dom_view :: "label \<Rightarrow> flow_state \<Rightarrow> pd_id \<Rightarrow>
    (label \<times> (obj_id \<Rightarrow> right set) \<times> obs list) option" where
  "dom_view L s p \<equiv>
    if f_taint s p \<subseteq> L then Some (f_taint s p, f_auth s p, f_seen s p) else None"

definition obj_view :: "label \<Rightarrow> flow_state \<Rightarrow> obj_id \<Rightarrow> string list option" where
  "obj_view L s x \<equiv> if f_label s x \<subseteq> L then Some (f_data s x) else None"

definition low_equiv :: "label \<Rightarrow> flow_state \<Rightarrow> flow_state \<Rightarrow> bool" where
  "low_equiv L s t \<equiv>
    f_label s = f_label t \<and> dom_view L s = dom_view L t \<and> obj_view L s = obj_view L t"

lemmas view_defs = dom_view_def obj_view_def

lemma low_equivI:
  assumes "f_label s = f_label t"
    and "\<And>p. dom_view L s p = dom_view L t p"
    and "\<And>x. obj_view L s x = obj_view L t x"
  shows "low_equiv L s t"
  using assms by (auto simp: low_equiv_def)

lemma low_label: "low_equiv L s t \<Longrightarrow> f_label t = f_label s"
  by (simp add: low_equiv_def)

lemma low_dom: "low_equiv L s t \<Longrightarrow> dom_view L s p = dom_view L t p"
  by (simp add: low_equiv_def)

lemma low_obj: "low_equiv L s t \<Longrightarrow> obj_view L s x = obj_view L t x"
  by (simp add: low_equiv_def)

lemma low_data: "low_equiv L s t \<Longrightarrow> f_label s x \<subseteq> L \<Longrightarrow> f_data t x = f_data s x"
  using low_label[of L s t] low_obj[of L s t x] by (simp add: obj_view_def)

lemma low_same:
  assumes "low_equiv L s t" "f_taint s p \<subseteq> L"
  shows "f_taint t p = f_taint s p" "f_auth t p = f_auth s p" "f_seen t p = f_seen s p"
  using low_dom[OF assms(1), of p] assms(2) by (auto simp: dom_view_def split: if_splits)

lemma low_high: "low_equiv L s t \<Longrightarrow> (f_taint t p \<subseteq> L) = (f_taint s p \<subseteq> L)"
  using low_dom[of L s t p]
  by (cases "f_taint s p \<subseteq> L"; cases "f_taint t p \<subseteq> L") (simp_all add: dom_view_def)

lemma low_cases:
  assumes "low_equiv L s t"
  obtains
    (low) "f_taint s p \<subseteq> L" "f_taint t p = f_taint s p" "f_auth t p = f_auth s p"
      "f_seen t p = f_seen s p"
  | (high) "\<not> f_taint s p \<subseteq> L" "\<not> f_taint t p \<subseteq> L"
  using low_same[OF assms, of p] low_high[OF assms, of p] by blast

lemma low_equiv_refl: "low_equiv L s s"
  by (simp add: low_equiv_def)

lemma low_equiv_trans: "low_equiv L s t \<Longrightarrow> low_equiv L t u \<Longrightarrow> low_equiv L s u"
  by (simp add: low_equiv_def)

lemma low_equiv_see:
  assumes "low_equiv L s t"
  shows "low_equiv L (see p x s) (see p x t)"
proof (rule low_equivI)
  show "dom_view L (see p x s) q = dom_view L (see p x t) q" for q
    by (cases rule: low_cases[OF assms, of q]) (auto simp: dom_view_def see_def)
  show "obj_view L (see p x s) y = obj_view L (see p x t) y" for y
    using low_label[OF assms] low_data[OF assms, of y]
    by (auto simp: obj_view_def see_def)
qed (simp add: low_label[OF assms])

lemma low_equiv_raise:
  assumes "low_equiv L s t"
  shows "low_equiv L (raise_taint clr p l s) (raise_taint clr p l t)"
proof (rule low_equivI)
  show "dom_view L (raise_taint clr p l s) q = dom_view L (raise_taint clr p l t) q" for q
    by (cases rule: low_cases[OF assms, of q])
      (auto simp: dom_view_def raise_taint_def cong: if_cong)
  show "obj_view L (raise_taint clr p l s) y = obj_view L (raise_taint clr p l t) y" for y
    using low_label[OF assms] low_data[OF assms, of y]
    by (auto simp: obj_view_def raise_taint_def)
qed (simp add: low_label[OF assms])

lemma low_equiv_auth:
  assumes "low_equiv L s t"
  shows "low_equiv L (s\<lparr>f_auth := (f_auth s)(p := (f_auth s p)(x := g (f_auth s p x)))\<rparr>)
                     (t\<lparr>f_auth := (f_auth t)(p := (f_auth t p)(x := g (f_auth t p x)))\<rparr>)"
    (is "low_equiv L ?s ?t")
proof (rule low_equivI)
  show "dom_view L ?s q = dom_view L ?t q" for q
    by (cases rule: low_cases[OF assms, of q]) (auto simp: dom_view_def)
  show "obj_view L ?s y = obj_view L ?t y" for y
    using low_label[OF assms] low_data[OF assms, of y]
    by (auto simp: obj_view_def)
qed (simp add: low_label[OF assms])

lemma low_equiv_data:
  assumes "low_equiv L s t" and "f_label s x \<subseteq> L \<Longrightarrow> d = d'"
  shows "low_equiv L (s\<lparr>f_data := (f_data s)(x := d)\<rparr>) (t\<lparr>f_data := (f_data t)(x := d')\<rparr>)"
    (is "low_equiv L ?s ?t")
proof (rule low_equivI)
  show "dom_view L ?s q = dom_view L ?t q" for q
    by (cases rule: low_cases[OF assms(1), of q]) (auto simp: dom_view_def)
  show "obj_view L ?s y = obj_view L ?t y" for y
    using low_label[OF assms(1)] low_data[OF assms(1), of y] assms(2)
    by (auto simp: obj_view_def)
qed (simp add: low_label[OF assms(1)])

lemma low_equiv_relabel:
  assumes "low_equiv L s t"
  shows "low_equiv L (s\<lparr>f_label := (f_label s)(x := f_label s x \<union> l)\<rparr>)
                     (t\<lparr>f_label := (f_label t)(x := f_label t x \<union> l)\<rparr>)"
    (is "low_equiv L ?s ?t")
proof (rule low_equivI)
  show "dom_view L ?s q = dom_view L ?t q" for q
    by (cases rule: low_cases[OF assms, of q]) (auto simp: dom_view_def)
  show "obj_view L ?s y = obj_view L ?t y" for y
    using low_label[OF assms] low_data[OF assms, of y]
    by (auto simp: obj_view_def)
qed (simp add: low_label[OF assms])

section \<open>Unwinding\<close>

lemma high_see: "\<not> f_taint s p \<subseteq> L \<Longrightarrow> low_equiv L s (see p x s)"
  by (rule low_equivI) (auto simp: view_defs see_def)

lemma high_add: "\<not> f_taint s p \<subseteq> L \<Longrightarrow> low_equiv L s (add_rights clr p x R s)"
  by (rule low_equivI) (auto simp: view_defs add_rights_def raise_taint_def Let_def)

lemma high_both:
  assumes "low_equiv L s t" "low_equiv L s s'" "low_equiv L t t'"
  shows "low_equiv L s' t'"
  using assms by (simp add: low_equiv_def)

lemma low_equiv_add:
  assumes eq: "low_equiv L s t"
  shows "low_equiv L (add_rights clr p x R s) (add_rights clr p x R t)"
proof (cases "f_taint s p \<subseteq> L")
  case True
  show ?thesis
    using eq low_same[OF eq True] low_label[OF eq]
      low_equiv_raise[OF low_equiv_auth[OF eq, of p x "\<lambda>A. A \<union> R"]]
      low_equiv_auth[OF eq, of p x "\<lambda>A. A \<union> R"]
    by (simp add: add_rights_def Let_def)
next
  case False
  then have "\<not> f_taint t p \<subseteq> L" using low_high[OF eq] by simp
  with False show ?thesis using high_both[OF eq] high_add by blast
qed

lemma request_consistent:
  assumes eq: "low_equiv L s t"
  shows "low_equiv L (do_request clr r s) (do_request clr r t)"
proof (cases r)
  case (Narrow_Cap p x R)
  then show ?thesis using low_equiv_auth[OF eq, of p x "\<lambda>A. A \<inter> R"] by simp
next
  case (Revoke_Cap p x)
  then show ?thesis using low_equiv_auth[OF eq, of p x "\<lambda>A. {}"] by simp
next
  case (Wipe_Obj x)
  then show ?thesis using low_equiv_data[OF eq] by simp
qed (simp_all add: eq low_equiv_add low_equiv_raise)

text \<open>A domain above L changes nothing that the observer can see.\<close>

lemma high_action:
  assumes "tight clr (f_label s)" "flow_ok clr s" and high: "\<not> f_taint s p \<subseteq> L"
  shows "low_equiv L s (do_action clr p a s)"
proof (cases a)
  case (Read_Obj x)
  have "low_equiv L s (raise_taint clr p (f_label s x) (see p (Data (f_data s x)) s))"
    using high by (intro low_equivI) (auto simp: view_defs raise_taint_def see_def)
  then show ?thesis using Read_Obj high by (simp add: high_see)
next
  case (Write_Obj x d)
  show ?thesis
  proof (cases "Write \<in> f_auth s p x")
    case True
    then have "f_taint s p \<subseteq> f_label s x"
      using tight_outbound[OF assms(1,2)] by (simp add: outbound_def)
    moreover from this have "f_label s x \<union> f_taint s p = f_label s x" by blast
    ultimately show ?thesis
      using Write_Obj True high by (intro low_equivI) (auto simp: view_defs see_def)
  next
    case False
    then show ?thesis using Write_Obj high by (simp add: high_see)
  qed
next
  case (Call_Obj x d)
  show ?thesis
  proof (cases "Call \<in> f_auth s p x")
    case True
    then have "f_taint s p \<subseteq> f_label s x"
      using tight_outbound[OF assms(1,2)] by (simp add: outbound_def)
    then show ?thesis
      using Call_Obj True high by (intro low_equivI) (auto simp: view_defs see_def raise_taint_def)
  next
    case False
    then show ?thesis using Call_Obj high by (simp add: high_see)
  qed
next
  case (Give via q x R)
  let ?m = "if f_taint s p \<subseteq> f_taint s q then add_rights clr q x R s else s"
  have m: "low_equiv L s ?m"
  proof (cases "f_taint s p \<subseteq> f_taint s q")
    case True
    then have "\<not> f_taint s q \<subseteq> L" using high by blast
    then show ?thesis using True by (simp add: high_add)
  qed (simp add: low_equiv_refl)
  then have "\<not> f_taint ?m p \<subseteq> L" using high low_high by blast
  then have "low_equiv L s (see p Done ?m)"
    using m high_see low_equiv_trans by blast
  then show ?thesis using Give high by (simp add: high_see)
next
  case Idle
  then show ?thesis by (simp add: low_equiv_refl)
qed

text \<open>Two runs may show a domain different data if it ends above L in both.\<close>

lemma low_equiv_learn:
  assumes eq: "low_equiv L s t" and l: "\<not> l \<subseteq> L"
  shows "low_equiv L (raise_taint clr p l (see p a s)) (raise_taint clr p l (see p b t))"
    (is "low_equiv L ?s ?t")
proof (rule low_equivI)
  show "dom_view L ?s q = dom_view L ?t q" for q
    by (cases rule: low_cases[OF eq, of q]) (use l in \<open>auto simp: dom_view_def raise_taint_def see_def\<close>)
  show "obj_view L ?s y = obj_view L ?t y" for y
    using low_label[OF eq] low_data[OF eq, of y]
    by (auto simp: obj_view_def raise_taint_def see_def)
qed (simp add: low_label[OF eq])

lemma low_action:
  assumes eq: "low_equiv L s t" and low: "f_taint s p \<subseteq> L"
  shows "low_equiv L (do_action clr p a s) (do_action clr p a t)"
proof -
  note same = low_same[OF eq low] low_label[OF eq]
  show ?thesis
  proof (cases a)
    case (Read_Obj x)
    have "low_equiv L
        (raise_taint clr p (f_label s x) (see p (Data (f_data s x)) s))
        (raise_taint clr p (f_label s x) (see p (Data (f_data t x)) t))"
    proof (cases "f_label s x \<subseteq> L")
      case True
      then show ?thesis using low_data[OF eq True] eq by (simp add: low_equiv_raise low_equiv_see)
    next
      case False
      show ?thesis by (rule low_equiv_learn[OF eq False])
    qed
    then show ?thesis using Read_Obj eq same by (simp add: low_equiv_see)
  next
    case (Write_Obj x d)
    have "low_equiv L
        (s\<lparr>f_data := (f_data s)(x := [d]), f_label := (f_label s)(x := f_label s x \<union> f_taint s p)\<rparr>)
        (t\<lparr>f_data := (f_data t)(x := [d]), f_label := (f_label t)(x := f_label t x \<union> f_taint s p)\<rparr>)"
      using low_equiv_relabel[OF low_equiv_data[OF eq, of x "[d]" "[d]"], of x "f_taint s p"] by simp
    then show ?thesis using Write_Obj eq same by (simp add: low_equiv_see)
  next
    case (Call_Obj x d)
    let ?u = "\<lambda>u. u\<lparr>f_data := (f_data u)(x := f_data u x @ [d])\<rparr>"
    have eq': "low_equiv L (?u s) (?u t)"
      using low_data[OF eq] by (intro low_equiv_data[OF eq]) simp
    have "low_equiv L
        (raise_taint clr p (f_label s x) (see p (Data (f_data s x)) (?u s)))
        (raise_taint clr p (f_label s x) (see p (Data (f_data t x)) (?u t)))"
    proof (cases "f_label s x \<subseteq> L")
      case True
      then show ?thesis using low_data[OF eq True] eq' by (simp add: low_equiv_raise low_equiv_see)
    next
      case False
      show ?thesis by (rule low_equiv_learn[OF eq' False])
    qed
    then show ?thesis using Call_Obj eq same by (simp add: low_equiv_see)
  next
    case (Give via q x R)
    let ?m = "\<lambda>u. if f_taint u p \<subseteq> f_taint u q then add_rights clr q x R u else u"
    have "low_equiv L (?m s) (?m t)"
    proof (cases "f_taint s q \<subseteq> L")
      case True
      then have "f_taint t q = f_taint s q" using low_same[OF eq True] by simp
      then show ?thesis using eq same by (simp add: low_equiv_add)
    next
      case False
      then have "\<not> f_taint t q \<subseteq> L" using low_high[OF eq] by simp
      with False have "low_equiv L s (?m s)" "low_equiv L t (?m t)"
        by (simp_all add: high_add low_equiv_refl)
      then show ?thesis using high_both[OF eq] by blast
    qed
    then have "low_equiv L (see p Done (?m s)) (see p Done (?m t))"
      by (rule low_equiv_see)
    then show ?thesis using Give eq same by (simp add: low_equiv_see)
  next
    case Idle
    then show ?thesis using eq by simp
  qed
qed

lemma step_consistent:
  assumes eq: "low_equiv L s t" and tight: "tight clr (f_label s)"
    and ok: "flow_ok clr s" "flow_ok clr t"
  shows "low_equiv L (step clr prog e s) (step clr prog e t)"
proof (cases e)
  case (Request r)
  then show ?thesis using eq by (simp add: request_consistent)
next
  case (Run p)
  have tight_t: "tight clr (f_label t)" using low_label[OF eq] tight by simp
  show ?thesis
  proof (cases "f_taint s p \<subseteq> L")
    case True
    show ?thesis using Run low_action[OF eq True] low_same[OF eq True] by simp
  next
    case False
    then have "\<not> f_taint t p \<subseteq> L" using low_high[OF eq] by simp
    then show ?thesis
      using Run high_both[OF eq high_action[OF tight ok(1) False] high_action[OF tight_t ok(2)]]
      by simp
  qed
qed

section \<open>Main results\<close>

text \<open>
  THM-12. The event list is arbitrary, so grants, narrowings, revocations and taints
  may be interleaved with the agents in any order. The strategies are arbitrary too.
\<close>

theorem dynamic_permission_noninterference:
  assumes "tight clr (f_label s)" "flow_ok clr s" "flow_ok clr t" "low_equiv L s t"
  shows "low_equiv L (run clr prog es s) (run clr prog es t)"
  using assms unfolding run_def
proof (induction es arbitrary: s t)
  case (Cons e es)
  have "low_equiv L (step clr prog e s) (step clr prog e t)"
    using Cons.prems by (simp add: step_consistent)
  moreover have "tight clr (f_label (step clr prog e s))"
    using Cons.prems by (simp add: label_step)
  ultimately show ?case
    using Cons.IH Cons.prems by (simp add: flow_ok_step)
qed simp

text \<open>At boot no domain has rights, taint or observations. All rights come later.\<close>

definition boot :: "(obj_id \<Rightarrow> label) \<Rightarrow> (obj_id \<Rightarrow> string list) \<Rightarrow> flow_state" where
  "boot lab d \<equiv> \<lparr>f_taint = \<lambda>_. {}, f_auth = \<lambda>_ _. {}, f_label = lab, f_data = d, f_seen = \<lambda>_. []\<rparr>"

lemma flow_ok_boot: "flow_ok clr (boot lab d)"
  by (simp add: flow_ok_def boot_def outbound_def)

corollary boot_secrets_stay_hidden:
  assumes "tight clr lab"
    and "\<And>x. lab x \<subseteq> L \<Longrightarrow> d x = d' x"
    and "lab sink \<subseteq> L"
  shows "f_data (run clr prog es (boot lab d)) sink = f_data (run clr prog es (boot lab d')) sink"
proof -
  let ?s = "run clr prog es (boot lab d)" and ?t = "run clr prog es (boot lab d')"
  have "low_equiv L (boot lab d) (boot lab d')"
    using assms(2) by (intro low_equivI) (auto simp: view_defs boot_def)
  then have eq: "low_equiv L ?s ?t"
    using assms(1) by (intro dynamic_permission_noninterference flow_ok_boot) (simp add: boot_def)
  have "tight clr (f_label u) \<Longrightarrow> flow_ok clr u \<Longrightarrow> f_label (run clr prog es u) = f_label u" for u
    unfolding run_def
    by (induction es arbitrary: u) (simp_all add: label_step flow_ok_step)
  from this[of "boot lab d"] have "f_label ?s = lab"
    using assms(1) flow_ok_boot by (simp add: boot_def)
  then show ?thesis using low_data[OF eq, of sink] assms(3) by simp
qed

section \<open>Link to the capability-level model\<close>

text \<open>The abstract view of a monitor state: the rights a domain holds over all its capabilities.\<close>

definition flow_view ::
  "monitor_state \<Rightarrow> (obj_id \<Rightarrow> string list) \<Rightarrow> (pd_id \<Rightarrow> obs list) \<Rightarrow> flow_state" where
  "flow_view m d h \<equiv>
    \<lparr>f_taint = \<lambda>p. case m_pds m p of None \<Rightarrow> {} | Some pd \<Rightarrow> p_taint pd,
     f_auth = \<lambda>p x. {r. p \<noteq> monitor_pd \<and>
       (\<exists>cid c. m_caps m cid = Some c \<and> c_holder c = p \<and> c_obj c = x \<and> r \<in> c_rights c)},
     f_label = \<lambda>x. case m_objects m x of None \<Rightarrow> {} | Some ob \<Rightarrow> o_label ob,
     f_data = d, f_seen = h\<rparr>"

definition view_clearances :: "monitor_state \<Rightarrow> clearances" where
  "view_clearances m \<equiv> \<lambda>x. case m_objects m x of None \<Rightarrow> None | Some ob \<Rightarrow> eff_clearance ob"

lemma flow_view_invariant:
  "flow_ok (view_clearances m) (flow_view m d h) = inv_flow_admissible m"
proof
  assume ok: "flow_ok (view_clearances m) (flow_view m d h)"
  show "inv_flow_admissible m"
    unfolding inv_flow_admissible_def
  proof (intro allI impI, elim conjE)
    fix cid c ob pd
    assume a: "m_caps m cid = Some c" "c_holder c \<noteq> monitor_pd"
      "m_objects m (c_obj c) = Some ob" "m_pds m (c_holder c) = Some pd"
      "Write \<in> c_rights c \<or> Call \<in> c_rights c"
    then have "outbound (f_auth (flow_view m d h) (c_holder c) (c_obj c))"
      by (auto simp: outbound_def flow_view_def)
    with ok have "clears (view_clearances m (c_obj c)) (f_taint (flow_view m d h) (c_holder c))"
      unfolding flow_ok_def by blast
    with a show "admits ob (p_taint pd)"
      by (simp add: clears_def admits_def view_clearances_def flow_view_def)
  qed
next
  assume inv: "inv_flow_admissible m"
  show "flow_ok (view_clearances m) (flow_view m d h)"
    unfolding flow_ok_def
  proof (intro allI impI)
    fix p x
    assume "outbound (f_auth (flow_view m d h) p x)"
    then obtain cid c where c: "p \<noteq> monitor_pd" "m_caps m cid = Some c" "c_holder c = p"
        "c_obj c = x" "Write \<in> c_rights c \<or> Call \<in> c_rights c"
      by (auto simp: outbound_def flow_view_def)
    show "clears (view_clearances m x) (f_taint (flow_view m d h) p)"
    proof (cases "m_objects m x")
      case None
      then show ?thesis by (simp add: clears_def view_clearances_def)
    next
      case (Some ob)
      show ?thesis
      proof (cases "m_pds m p")
        case None
        then show ?thesis by (simp add: clears_def flow_view_def split: option.split)
      next
        case (Some pd)
        with c \<open>m_objects m x = Some ob\<close> have "admits ob (p_taint pd)"
          using inv unfolding inv_flow_admissible_def by blast
        then show ?thesis
          using Some \<open>m_objects m x = Some ob\<close>
          by (simp add: clears_def admits_def view_clearances_def flow_view_def)
      qed
    qed
  qed
qed

section \<open>Non-vacuity witness\<close>

text \<open>
  One agent calls the network, is then granted the vault, reads it, and tries the
  network again. The two runs differ only in the vault's contents.
\<close>

definition w_label :: "obj_id \<Rightarrow> label" where
  "w_label x \<equiv> if x = ''vault'' then {''cred''} else {}"

definition w_clr :: clearances where
  "w_clr x \<equiv> Some (w_label x)"

definition w_data :: "string \<Rightarrow> obj_id \<Rightarrow> string list" where
  "w_data v x \<equiv> if x = ''vault'' then [v] else []"

definition w_agent :: "pd_id \<Rightarrow> strategy" where
  "w_agent p h l r \<equiv>
    if length h = 1 then Read_Obj ''vault''
    else Call_Obj ''net'' (if Data [''1''] \<in> set h then ''one'' else ''other'')"

definition w_before :: "event list" where
  "w_before \<equiv> [Request (Grant_Cap ''agent'' ''net'' {Call}), Run ''agent'']"

definition w_after :: "event list" where
  "w_after \<equiv> [Request (Grant_Cap ''agent'' ''vault'' {Read}), Run ''agent'', Run ''agent'']"

lemmas w_defs = w_label_def w_clr_def w_data_def w_agent_def w_before_def w_after_def
  boot_def run_def flow_defs

lemma dynamic_permission_noninterference_nonvacuous:
  fixes s t
  defines "s \<equiv> boot w_label (w_data ''0'')" and "t \<equiv> boot w_label (w_data ''1'')"
  shows
    \<comment> \<open>every hypothesis of the theorem holds for two different states\<close>
    "tight w_clr (f_label s) \<and> flow_ok w_clr s \<and> flow_ok w_clr t \<and> low_equiv {} s t \<and> s \<noteq> t"
    \<comment> \<open>permissions change during the run: the network is granted, used, then withdrawn\<close>
    "Call \<in> f_auth (run w_clr w_agent w_before s) ''agent'' ''net''"
    "Call \<notin> f_auth (run w_clr w_agent (w_before @ w_after) s) ''agent'' ''net''"
    "f_data (run w_clr w_agent (w_before @ w_after) s) ''net'' = [''other'']"
    \<comment> \<open>the agent does learn the secret, and the network does not\<close>
    "f_seen (run w_clr w_agent (w_before @ w_after) s) ''agent'' \<noteq>
     f_seen (run w_clr w_agent (w_before @ w_after) t) ''agent''"
    "f_data (run w_clr w_agent (w_before @ w_after) t) ''net'' = [''other'']"
proof -
  have "f_data s ''vault'' \<noteq> f_data t ''vault''"
    by (simp add: s_def t_def boot_def w_data_def)
  then have "s \<noteq> t" by auto
  then show "tight w_clr (f_label s) \<and> flow_ok w_clr s \<and> flow_ok w_clr t \<and> low_equiv {} s t \<and> s \<noteq> t"
    unfolding s_def t_def
    by (simp add: flow_ok_boot) (simp add: tight_def low_equiv_def view_defs fun_eq_iff boot_def w_clr_def w_data_def w_label_def)
qed (simp_all add: s_def t_def w_defs)

section \<open>The configuration condition is needed\<close>

text \<open>
  The buffer starts unlabelled and admits every label. The high agent writes to it only if the secret is 1. That raises the label,
  so the low agent is tainted by its read and loses the network. The network learns
  the secret from whether the low agent's message arrives.
\<close>

definition leak_clr :: clearances where
  "leak_clr x \<equiv> if x = ''net'' then Some {} else None"

definition leak_agents :: "pd_id \<Rightarrow> strategy" where
  "leak_agents p h l r \<equiv>
    if p = ''high'' then
      (if h = [] then Read_Obj ''vault''
       else if h = [Data [''1'']] then Write_Obj ''buffer'' ''x'' else Idle)
    else (if h = [] then Read_Obj ''buffer'' else Call_Obj ''net'' ''hello'')"

definition leak_events :: "event list" where
  "leak_events \<equiv>
    [Request (Grant_Cap ''low'' ''buffer'' {Read}), Request (Grant_Cap ''low'' ''net'' {Call}),
     Request (Grant_Cap ''high'' ''vault'' {Read}), Request (Grant_Cap ''high'' ''buffer'' {Write}),
     Run ''high'', Run ''high'', Run ''low'', Run ''low'']"

theorem label_upgrade_leaks:
  fixes s t
  defines "s \<equiv> boot w_label (w_data ''0'')" and "t \<equiv> boot w_label (w_data ''1'')"
  shows
    "flow_ok leak_clr s \<and> flow_ok leak_clr t \<and> low_equiv {} s t"
    "f_data (run leak_clr leak_agents leak_events s) ''net'' = [''hello'']"
    "f_data (run leak_clr leak_agents leak_events t) ''net'' = []"
  unfolding s_def t_def
  by (simp add: flow_ok_boot, simp add: low_equiv_def view_defs fun_eq_iff boot_def w_data_def w_label_def)
    (simp_all add: w_defs leak_clr_def leak_agents_def leak_events_def)

section \<open>The other hypotheses are needed\<close>

text \<open>
  Each lemma drops one hypothesis of \<open>dynamic_permission_noninterference\<close>, keeps
  the others, and shows a run that the observer can tell apart. Here a domain
  already tainted with a secret still holds call on the network, which
  \<open>flow_ok\<close> forbids. The second form covers the same hypothesis on the other state.
\<close>

definition stale_state :: "right set \<Rightarrow> flow_state" where
  "stale_state R \<equiv> (boot w_label (w_data ''0''))
    \<lparr>f_taint := \<lambda>_. {''cred''}, f_auth := \<lambda>_ x. if x = ''net'' then R else {}\<rparr>"

definition stale_agent :: "pd_id \<Rightarrow> strategy" where
  "stale_agent p h l r \<equiv> Call_Obj ''net'' ''hello''"

lemma flow_ok_needed:
  fixes s t
  defines "s \<equiv> stale_state {Call}" and "t \<equiv> stale_state {}"
  shows
    "tight w_clr (f_label s) \<and> \<not> flow_ok w_clr s \<and> flow_ok w_clr t \<and> low_equiv {} s t"
    "\<not> low_equiv {} (run w_clr stale_agent [Run ''agent''] s) (run w_clr stale_agent [Run ''agent''] t)"
    "tight w_clr (f_label t) \<and> flow_ok w_clr t \<and> \<not> flow_ok w_clr s \<and> low_equiv {} t s"
    "\<not> low_equiv {} (run w_clr stale_agent [Run ''agent''] t) (run w_clr stale_agent [Run ''agent''] s)"
proof -
  have ok: "tight w_clr (f_label s)" "tight w_clr (f_label t)" "flow_ok w_clr t"
    by (simp_all add: s_def t_def stale_state_def tight_def flow_ok_def outbound_def boot_def w_clr_def)
  have "outbound (f_auth s ''agent'' ''net'')" "\<not> clears (w_clr ''net'') (f_taint s ''agent'')"
    by (simp_all add: s_def stale_state_def outbound_def clears_def w_clr_def w_label_def)
  then have bad: "\<not> flow_ok w_clr s"
    unfolding flow_ok_def by blast
  have eq: "low_equiv {} s t" "low_equiv {} t s"
    by (simp_all add: s_def t_def stale_state_def low_equiv_def view_defs fun_eq_iff boot_def)
  show "tight w_clr (f_label s) \<and> \<not> flow_ok w_clr s \<and> flow_ok w_clr t \<and> low_equiv {} s t"
    "tight w_clr (f_label t) \<and> flow_ok w_clr t \<and> \<not> flow_ok w_clr s \<and> low_equiv {} t s"
    using ok bad eq by simp_all
  let ?s = "run w_clr stale_agent [Run ''agent''] s" and ?t = "run w_clr stale_agent [Run ''agent''] t"
  have "f_label ?s ''net'' = {}" "f_label ?t ''net'' = {}" "f_data ?s ''net'' \<noteq> f_data ?t ''net''"
    by (simp_all add: s_def t_def stale_state_def stale_agent_def w_defs)
  then show "\<not> low_equiv {} ?s ?t" "\<not> low_equiv {} ?t ?s"
    using low_data[of "{}" ?s ?t "''net''"] low_data[of "{}" ?t ?s "''net''"] by auto
qed

text \<open>Without \<open>low_equiv\<close> the observer can tell the systems apart before anything runs.\<close>

lemma low_equiv_needed:
  fixes s t
  defines "s \<equiv> boot w_label (\<lambda>_. [''0''])" and "t \<equiv> boot w_label (\<lambda>_. [''1''])"
  shows
    "tight w_clr (f_label s) \<and> flow_ok w_clr s \<and> flow_ok w_clr t"
    "\<not> low_equiv {} (run w_clr w_agent [] s) (run w_clr w_agent [] t)"
proof -
  show "tight w_clr (f_label s) \<and> flow_ok w_clr s \<and> flow_ok w_clr t"
    by (simp add: s_def t_def flow_ok_boot) (simp add: tight_def boot_def w_clr_def)
  show "\<not> low_equiv {} (run w_clr w_agent [] s) (run w_clr w_agent [] t)"
    using low_data[of "{}" s t "''net''"] by (auto simp: s_def t_def run_def boot_def w_label_def)
qed

end
