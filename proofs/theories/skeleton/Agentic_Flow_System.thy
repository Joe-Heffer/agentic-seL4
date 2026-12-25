(*
 * SKELETON. The abstract system for the confidentiality theorems. It extends
 * the model of THM-12 with individual capabilities and their derivation,
 * tool queues, calls in flight and sanitisers.
 *
 * It is not yet connected to Agentic_Semantics. docs/spec/proofs.md, "Proof
 * skeleton", lists where the two differ and why.
 *)

theory Agentic_Flow_System
  imports Agentic_seL4.Agentic_Dynamic_Flow
begin

section \<open>State\<close>

text \<open>
  Each domain numbers its own capabilities, as slots in a CSpace are numbered, so
  a number says nothing about other domains. A capability records its whole
  derivation, so what a revocation removes does not depend on who else holds what.
\<close>

type_synonym slot = "pd_id \<times> nat"

record kcap =
  k_obj    :: obj_id
  k_rights :: "right set"
  k_line   :: "slot list"

record sys =
  y_taint :: "pd_id \<Rightarrow> label"
  y_caps  :: "pd_id \<Rightarrow> nat \<Rightarrow> kcap option"
  y_next  :: "pd_id \<Rightarrow> nat"
  y_seen  :: "pd_id \<Rightarrow> obs list"
  y_data  :: "obj_id \<Rightarrow> string list"
  y_queue :: "obj_id \<Rightarrow> (slot \<times> string) list"
  y_calls :: "obj_id \<Rightarrow> (slot \<times> string) list"

text \<open>
  Fixed at boot. A sanitiser has a sink and a filter. The filter is trusted: the
  theorems say that nothing else is released, not that the filter is wise (C4).
\<close>

record config =
  g_label :: "obj_id \<Rightarrow> label"
  g_clear :: clearances
  g_mem   :: "obj_id \<Rightarrow> bool"
  g_san   :: "obj_id \<Rightarrow> (obj_id \<times> (string \<Rightarrow> bool)) option"

definition tight_config :: "config \<Rightarrow> bool" where
  "tight_config g \<equiv> \<forall>x. g_san g x = None \<longrightarrow> (\<exists>C. g_clear g x = Some C \<and> C \<subseteq> g_label g x)"

section \<open>Transitions\<close>

datatype sup_request =
    SGrant pd_id obj_id "right set"   \<comment> \<open>grant, mint and declassify\<close>
  | SNarrow slot "right set"
  | SRevoke slot
  | STaint pd_id label
  | SWipe obj_id
  | SServe obj_id                     \<comment> \<open>a tool handles its queue\<close>
  | SReply obj_id                     \<comment> \<open>a tool answers its calls in flight\<close>

datatype dom_action =
    DRead nat
  | DWrite nat string
  | DCall nat string bool             \<comment> \<open>True leaves the call in flight\<close>
  | DCopy nat "right set"
  | DGive nat nat pd_id               \<comment> \<open>which capability, over which endpoint, to whom\<close>
  | DIdle

type_synonym program = "obs list \<Rightarrow> label \<Rightarrow> (nat \<Rightarrow> kcap option) \<Rightarrow> dom_action"

datatype sys_event = Ask sup_request | Go pd_id

definition holds :: "sys \<Rightarrow> slot \<Rightarrow> obj_id \<Rightarrow> right \<Rightarrow> bool" where
  "holds s k x r \<equiv> \<exists>c. y_caps s (fst k) (snd k) = Some c \<and> k_obj c = x \<and> r \<in> k_rights c"

text \<open>Queued messages and calls in flight go when the capability that sent them goes.\<close>

definition clean :: "sys \<Rightarrow> sys" where
  "clean s \<equiv> s\<lparr>
    y_queue := \<lambda>x. filter (\<lambda>m. holds s (fst m) x Write) (y_queue s x),
    y_calls := \<lambda>x. filter (\<lambda>m. holds s (fst m) x Call) (y_calls s x)\<rparr>"

definition cut_cap :: "config \<Rightarrow> label \<Rightarrow> kcap \<Rightarrow> kcap" where
  "cut_cap g l c \<equiv>
    if clears (g_clear g (k_obj c)) l then c else c\<lparr>k_rights := k_rights c - {Write, Call}\<rparr>"

definition raise :: "config \<Rightarrow> pd_id set \<Rightarrow> label \<Rightarrow> sys \<Rightarrow> sys" where
  "raise g P l s \<equiv> clean (s\<lparr>
    y_taint := \<lambda>p. if p \<in> P then y_taint s p \<union> l else y_taint s p,
    y_caps := \<lambda>p k. if p \<in> P then map_option (cut_cap g (y_taint s p \<union> l)) (y_caps s p k)
                    else y_caps s p k\<rparr>)"

definition tell :: "pd_id set \<Rightarrow> obs \<Rightarrow> sys \<Rightarrow> sys" where
  "tell P a s \<equiv> s\<lparr>y_seen := \<lambda>p. if p \<in> P then y_seen s p @ [a] else y_seen s p\<rparr>"

text \<open>A new capability is refused if the holder's taint would make it an unsafe route out.\<close>

definition add_cap :: "config \<Rightarrow> pd_id \<Rightarrow> kcap \<Rightarrow> sys \<Rightarrow> sys" where
  "add_cap g p c s \<equiv>
    if outbound (k_rights c) \<and> \<not> clears (g_clear g (k_obj c)) (y_taint s p) then s
    else
      let s' = s\<lparr>y_caps := (y_caps s)(p := (y_caps s p)(y_next s p \<mapsto> c)),
                 y_next := (y_next s)(p := Suc (y_next s p))\<rparr>
      in if Read \<in> k_rights c then raise g {p} (g_label g (k_obj c)) s' else s'"

definition drop_below :: "slot \<Rightarrow> sys \<Rightarrow> sys" where
  "drop_below k s \<equiv> s\<lparr>y_caps := \<lambda>p i.
     case y_caps s p i of None \<Rightarrow> None | Some c \<Rightarrow> if k \<in> set (k_line c) then None else Some c\<rparr>"

definition set_cap :: "slot \<Rightarrow> kcap option \<Rightarrow> sys \<Rightarrow> sys" where
  "set_cap k c s \<equiv> s\<lparr>y_caps := (y_caps s)(fst k := (y_caps s (fst k))(snd k := c))\<rparr>"

fun sup_step :: "config \<Rightarrow> sup_request \<Rightarrow> sys \<Rightarrow> sys" where
  "sup_step g (SGrant p x R) s = add_cap g p \<lparr>k_obj = x, k_rights = R, k_line = []\<rparr> s"
| "sup_step g (SNarrow k R) s = clean (drop_below k (set_cap k
     (map_option (\<lambda>c. c\<lparr>k_rights := k_rights c \<inter> R\<rparr>) (y_caps s (fst k) (snd k))) s))"
| "sup_step g (SRevoke k) s = clean (drop_below k (set_cap k None s))"
| "sup_step g (STaint p l) s = raise g {p} l s"
| "sup_step g (SWipe x) s = s\<lparr>y_data := (y_data s)(x := [])\<rparr>"
| "sup_step g (SServe x) s =
     s\<lparr>y_data := (y_data s)(x := y_data s x @ map snd (y_queue s x)), y_queue := (y_queue s)(x := [])\<rparr>"
| "sup_step g (SReply x) s =
     (let P = (fst \<circ> fst) ` set (y_calls s x); d = y_data s x @ map snd (y_calls s x)
      in raise g P (g_label g x) (tell P (Data d)
           (s\<lparr>y_data := (y_data s)(x := d), y_calls := (y_calls s)(x := [])\<rparr>)))"

definition put :: "obj_id \<Rightarrow> string \<Rightarrow> sys \<Rightarrow> sys" where
  "put x d s \<equiv> s\<lparr>y_data := (y_data s)(x := y_data s x @ [d])\<rparr>"

text \<open>
  A sync call returns everything the tool holds, the worst case for a tool server.
  The outcome of DGive is hidden from the sender when it depends on the recipient.
\<close>

fun dom_step :: "config \<Rightarrow> pd_id \<Rightarrow> dom_action \<Rightarrow> sys \<Rightarrow> sys" where
  "dom_step g p (DRead k) s = (case y_caps s p k of
     Some c \<Rightarrow> let x = k_obj c in
       if Read \<in> k_rights c \<and> g_mem g x \<and> g_san g x = None
       then raise g {p} (g_label g x) (tell {p} (Data (y_data s x)) s) else tell {p} Refused s
   | None \<Rightarrow> tell {p} Refused s)"
| "dom_step g p (DWrite k d) s = (case y_caps s p k of
     Some c \<Rightarrow> let x = k_obj c in
       if Write \<in> k_rights c \<and> g_san g x = None
       then tell {p} Done
         (if g_mem g x then s\<lparr>y_data := (y_data s)(x := [d])\<rparr>
          else s\<lparr>y_queue := (y_queue s)(x := y_queue s x @ [((p, k), d)])\<rparr>)
       else tell {p} Refused s
   | None \<Rightarrow> tell {p} Refused s)"
| "dom_step g p (DCall k d hold) s = (case y_caps s p k of
     Some c \<Rightarrow> let x = k_obj c in
       (case g_san g x of
          Some (snk, ok) \<Rightarrow>
            if Call \<in> k_rights c \<and> ok d then tell {p} Done (put snk d s) else tell {p} Refused s
        | None \<Rightarrow>
            if Call \<in> k_rights c \<and> \<not> g_mem g x then
              if hold then tell {p} Done (s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [((p, k), d)])\<rparr>)
              else raise g {p} (g_label g x) (tell {p} (Data (y_data s x)) (put x d s))
            else tell {p} Refused s)
   | None \<Rightarrow> tell {p} Refused s)"
| "dom_step g p (DCopy k R) s = (case y_caps s p k of
     Some c \<Rightarrow>
       if R \<subseteq> k_rights c
       then tell {p} Done (add_cap g p (c\<lparr>k_rights := R, k_line := (p, k) # k_line c\<rparr>) s)
       else tell {p} Refused s
   | None \<Rightarrow> tell {p} Refused s)"
| "dom_step g p (DGive k via q) s = (case (y_caps s p k, y_caps s p via) of
     (Some c, Some v) \<Rightarrow>
       if Grant \<in> k_rights v
       then tell {p} Done (if y_taint s p \<subseteq> y_taint s q
         then add_cap g q (c\<lparr>k_line := (p, k) # k_line c\<rparr>) s else s)
       else tell {p} Refused s
   | _ \<Rightarrow> tell {p} Refused s)"
| "dom_step g p DIdle s = s"

fun ystep :: "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> sys \<Rightarrow> sys" where
  "ystep g prog (Ask r) s = sup_step g r s"
| "ystep g prog (Go p) s = dom_step g p (prog p (y_seen s p) (y_taint s p) (y_caps s p)) s"

definition yrun :: "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> sys \<Rightarrow> sys" where
  "yrun g prog es s \<equiv> fold (ystep g prog) es s"

definition yboot :: "(obj_id \<Rightarrow> string list) \<Rightarrow> sys" where
  "yboot d \<equiv> \<lparr>y_taint = \<lambda>_. {}, y_caps = \<lambda>_ _. None, y_next = \<lambda>_. 0, y_seen = \<lambda>_. [],
    y_data = d, y_queue = \<lambda>_. [], y_calls = \<lambda>_. []\<rparr>"

section \<open>Invariant\<close>

text \<open>I5, no message without a live capability behind it, and unused slots are empty.\<close>

definition sys_ok :: "config \<Rightarrow> sys \<Rightarrow> bool" where
  "sys_ok g s \<equiv>
    (\<forall>p k c. y_caps s p k = Some c \<longrightarrow>
       k < y_next s p \<and> (outbound (k_rights c) \<longrightarrow> clears (g_clear g (k_obj c)) (y_taint s p))) \<and>
    (\<forall>x m. m \<in> set (y_queue s x) \<longrightarrow> g_san g x = None \<and> holds s (fst m) x Write) \<and>
    (\<forall>x m. m \<in> set (y_calls s x) \<longrightarrow> g_san g x = None \<and> holds s (fst m) x Call)"

lemma sys_ok_boot: "sys_ok g (yboot d)"
  by (simp add: sys_ok_def yboot_def)

lemma sys_ok_sup: "sys_ok g s \<Longrightarrow> sys_ok g (sup_step g r s)"
  sorry

lemma sys_ok_dom: "sys_ok g s \<Longrightarrow> sys_ok g (dom_step g p a s)"
  sorry

lemma sys_ok_step: "sys_ok g s \<Longrightarrow> sys_ok g (ystep g prog e s)"
  by (cases e) (simp_all add: sys_ok_sup sys_ok_dom)

lemma sys_ok_run: "sys_ok g s \<Longrightarrow> sys_ok g (yrun g prog es s)"
  unfolding yrun_def by (induction es arbitrary: s) (simp_all add: sys_ok_step)

section \<open>What an observer at level L can see\<close>

text \<open>
  Every domain whose taint is within L, with its capabilities, observations and calls
  in flight, and the contents, queue and calls of every object whose label is within L.
\<close>

definition ydom_view :: "label \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow>
    (label \<times> (nat \<Rightarrow> kcap option) \<times> nat \<times> obs list \<times> (obj_id \<Rightarrow> (slot \<times> string) list)) option" where
  "ydom_view L s p \<equiv> if y_taint s p \<subseteq> L
    then Some (y_taint s p, y_caps s p, y_next s p, y_seen s p,
               \<lambda>x. filter (\<lambda>m. fst (fst m) = p) (y_calls s x))
    else None"

definition yobj_view :: "config \<Rightarrow> label \<Rightarrow> sys \<Rightarrow> obj_id \<Rightarrow>
    (string list \<times> (slot \<times> string) list \<times> (slot \<times> string) list) option" where
  "yobj_view g L s x \<equiv>
    if g_label g x \<subseteq> L then Some (y_data s x, y_queue s x, y_calls s x) else None"

definition ylow :: "config \<Rightarrow> label \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> bool" where
  "ylow g L s t \<equiv> ydom_view L s = ydom_view L t \<and> yobj_view g L s = yobj_view g L t"

lemma ylow_refl: "ylow g L s s"
  by (simp add: ylow_def)

lemma ylow_sym: "ylow g L s t \<Longrightarrow> ylow g L t s"
  by (simp add: ylow_def)

lemma ylow_trans: "ylow g L s t \<Longrightarrow> ylow g L t u \<Longrightarrow> ylow g L s u"
  by (simp add: ylow_def)

lemma ylow_domD: "ylow g L s t \<Longrightarrow> ydom_view L s p = ydom_view L t p"
  by (simp add: ylow_def)

lemma ylow_objD: "ylow g L s t \<Longrightarrow> yobj_view g L s x = yobj_view g L t x"
  by (simp add: ylow_def)

lemma ylow_dom:
  assumes "ylow g L s t" "y_taint s p \<subseteq> L"
  shows "y_taint t p = y_taint s p" "y_caps t p = y_caps s p" "y_seen t p = y_seen s p"
  using ylow_domD[OF assms(1), of p] assms(2)
  by (simp_all add: ydom_view_def split: if_splits)

lemma ylow_high: "ylow g L s t \<Longrightarrow> y_taint t p \<subseteq> L \<longleftrightarrow> y_taint s p \<subseteq> L"
  using ylow_domD[of g L s t p] by (simp add: ydom_view_def split: if_splits)

lemma ylow_put: "ylow g L s t \<Longrightarrow> ylow g L (put x d s) (put x d t)"
  by (auto simp: ylow_def ydom_view_def yobj_view_def put_def fun_eq_iff split: if_splits)

lemma ylow_boot:
  "(\<And>x. g_label g x \<subseteq> L \<Longrightarrow> d x = d' x) \<Longrightarrow> ylow g L (yboot d) (yboot d')"
  by (auto simp: ylow_def ydom_view_def yobj_view_def yboot_def fun_eq_iff)

end
