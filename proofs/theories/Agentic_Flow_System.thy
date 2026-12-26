(*
 * The view of the monitor that the confidentiality theorems (THM-08 to THM-10,
 * THM-13 and THM-14) use.
 * It follows the same rules as Agentic_Semantics, in a form that suits comparing two
 * runs: domains are programs, capabilities are named as their holders see them, and
 * each domain's observations are recorded.
 *
 * This is not a second design. Agentic_Flow_Bridge.thy proves that every run of the
 * reference semantics is a run of this system.
 *)

theory Agentic_Flow_System
  imports Agentic_Dynamic_Flow
begin

section \<open>State\<close>

text \<open>
  Each domain numbers its own capabilities, as slots in a CSpace are numbered, so
  a number says nothing about other domains. A capability records what it was derived
  from, nearest first, with the rights that each ancestor was issued with.
\<close>

type_synonym slot = "pd_id \<times> nat"
type_synonym message = "badge \<times> pd_id \<times> string"

record kcap =
  k_obj    :: obj_id
  k_rights :: "right set"
  k_issued :: "right set"
  k_badge  :: "badge option"
  k_line   :: "(slot \<times> right set) list"

record sys =
  y_taint  :: "pd_id \<Rightarrow> label"
  y_caps   :: "pd_id \<Rightarrow> nat \<Rightarrow> kcap option"
  y_next   :: "pd_id \<Rightarrow> nat"
  y_seen   :: "pd_id \<Rightarrow> obs list"
  y_mem    :: "obj_id \<Rightarrow> string"          \<comment> \<open>contents of a buffer or store\<close>
  y_recv   :: "obj_id \<Rightarrow> string list"     \<comment> \<open>what a tool has acted on\<close>
  y_resp   :: "obj_id \<Rightarrow> string"          \<comment> \<open>what a tool holds from the start\<close>
  y_badges :: "obj_id \<Rightarrow> badge set"       \<comment> \<open>every badge requested so far\<close>
  y_queue  :: "obj_id \<Rightarrow> message list"
  y_calls  :: "obj_id \<Rightarrow> message list"

text \<open>
  Fixed at boot. A sanitiser has a sink and a filter. The filter is trusted: the
  theorems say that nothing else is released, not that the filter is wise (C4).
  g_answer is what a tool replies, given what it held from the start and all it has
  received. It may repeat everything, which is the worst case for a tool server.
\<close>

record config =
  g_kind   :: "obj_id \<Rightarrow> obj_kind option"
  g_label  :: "obj_id \<Rightarrow> label"
  g_clear  :: clearances
  g_server :: "obj_id \<Rightarrow> pd_id option"
  g_san    :: "obj_id \<Rightarrow> (obj_id \<times> (string \<Rightarrow> bool)) option"
  g_answer :: "obj_id \<Rightarrow> string \<Rightarrow> string list \<Rightarrow> string list"

text \<open>A sanitiser accepts any taint, because its filter decides what goes through.\<close>

definition open_sanitisers :: "config \<Rightarrow> bool" where
  "open_sanitisers g \<equiv> \<forall>x. g_kind g x = Some Sanitiser \<longrightarrow> g_clear g x = None"

definition tight_config :: "config \<Rightarrow> bool" where
  "tight_config g \<equiv> open_sanitisers g \<and>
    (\<forall>x. g_kind g x \<noteq> Some Sanitiser \<longrightarrow> (\<exists>C. g_clear g x = Some C \<and> C \<subseteq> g_label g x))"

definition is_mem :: "config \<Rightarrow> obj_id \<Rightarrow> bool" where
  "is_mem g x \<equiv> g_kind g x = Some Buffer \<or> g_kind g x = Some Store"

section \<open>Clean-up\<close>

definition holds :: "sys \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> badge \<Rightarrow> right \<Rightarrow> bool" where
  "holds s p x b r \<equiv>
    \<exists>k c. y_caps s p k = Some c \<and> k_obj c = x \<and> k_badge c = Some b \<and> r \<in> k_rights c"

definition client :: "config \<Rightarrow> sys \<Rightarrow> obj_id \<Rightarrow> pd_id \<Rightarrow> bool" where
  "client g s x p \<equiv> g_kind g x = Some Buffer \<and> g_server g x \<noteq> Some p \<and>
    (\<exists>k c. y_caps s p k = Some c \<and> k_obj c = x \<and> k_rights c \<inter> {Read, Write} \<noteq> {})"

text \<open>
  What the monitor does once rights are gone, where s is the state before and t the
  state after they went. A queued message or a call in flight is dropped when no
  capability with its badge keeps the right that sent it. A buffer is wiped when its
  client has gone, unless the client's taint is above the buffer's label. The next
  grant then wipes it.
\<close>

definition settle :: "config \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> sys" where
  "settle g s t \<equiv> t\<lparr>
    y_queue := \<lambda>x. filter (\<lambda>(b, _, _). \<exists>q. holds t q x b Write) (y_queue t x),
    y_calls := \<lambda>x. filter (\<lambda>(b, _, _). \<exists>q. holds t q x b Call) (y_calls t x),
    y_mem := \<lambda>x. if (\<exists>p. client g s x p \<and> y_taint t p \<subseteq> g_label g x) \<and> (\<forall>p. \<not> client g t x p)
                 then '''' else y_mem t x\<rparr>"

lemma settle_mem: "y_mem (settle g s t) x =
    (if (\<exists>p. client g s x p \<and> y_taint t p \<subseteq> g_label g x) \<and> (\<forall>p. \<not> client g t x p) then '''' else y_mem t x)"
  and settle_queue: "y_queue (settle g s t) x = filter (\<lambda>(b, _, _). \<exists>q. holds t q x b Write) (y_queue t x)"
  and settle_calls: "y_calls (settle g s t) x = filter (\<lambda>(b, _, _). \<exists>q. holds t q x b Call) (y_calls t x)"
  and settle_same [simp]: "y_taint (settle g s t) = y_taint t" "y_caps (settle g s t) = y_caps t"
    "y_next (settle g s t) = y_next t" "y_seen (settle g s t) = y_seen t" "y_recv (settle g s t) = y_recv t"
    "y_resp (settle g s t) = y_resp t" "y_badges (settle g s t) = y_badges t"
  by (simp_all add: settle_def)

definition cut_kcap :: "config \<Rightarrow> label \<Rightarrow> kcap \<Rightarrow> kcap" where
  "cut_kcap g l c \<equiv>
    if clears (g_clear g (k_obj c)) l then c else c\<lparr>k_rights := k_rights c - {Write, Call}\<rparr>"

definition raise :: "config \<Rightarrow> pd_id \<Rightarrow> label \<Rightarrow> sys \<Rightarrow> sys" where
  "raise g p l s \<equiv>
    if p = monitor_pd \<or> l \<subseteq> y_taint s p then s
    else settle g s (s\<lparr>
      y_taint := (y_taint s)(p := y_taint s p \<union> l),
      y_caps := (y_caps s)(p := \<lambda>k. map_option (cut_kcap g (y_taint s p \<union> l)) (y_caps s p k))\<rparr>)"

section \<open>Transitions\<close>

datatype sup_request =
    SGrant pd_id obj_id "right set"
  | SMint pd_id obj_id "right set" badge
  | SDeclassify pd_id obj_id badge
  | SNarrow slot "right set"
  | SRevoke slot
  | STaint pd_id label
  | SServe obj_id                     \<comment> \<open>a tool handles its queue\<close>
  | SReply obj_id                     \<comment> \<open>a tool answers its calls in flight\<close>

datatype dom_action =
    DRead nat
  | DWrite nat string                 \<comment> \<open>to memory, or as a message to a tool\<close>
  | DCall nat string bool             \<comment> \<open>True leaves the call in flight\<close>
  | DCopy nat "right set"
  | DGive nat nat pd_id               \<comment> \<open>which capability, over which endpoint, to whom\<close>
  | DIdle

type_synonym program = "obs list \<Rightarrow> label \<Rightarrow> (nat \<Rightarrow> kcap option) \<Rightarrow> dom_action"

datatype sys_event = Ask sup_request | Go pd_id

definition tell :: "pd_id set \<Rightarrow> obs \<Rightarrow> sys \<Rightarrow> sys" where
  "tell P a s \<equiv> s\<lparr>y_seen := \<lambda>p. if p \<in> P then y_seen s p @ [a] else y_seen s p\<rparr>"

definition add_kcap :: "pd_id \<Rightarrow> kcap \<Rightarrow> sys \<Rightarrow> sys" where
  "add_kcap p c s \<equiv> s\<lparr>y_caps := (y_caps s)(p := (y_caps s p)(y_next s p \<mapsto> c)),
                      y_next := (y_next s)(p := Suc (y_next s p))\<rparr>"

text \<open>Issue a capability. Read access taints the holder at once.\<close>

definition issue_kcap :: "config \<Rightarrow> pd_id \<Rightarrow> kcap \<Rightarrow> sys \<Rightarrow> sys" where
  "issue_kcap g p c s \<equiv>
    if Read \<in> k_rights c then raise g p (g_label g (k_obj c)) (add_kcap p c s) else add_kcap p c s"

text \<open>Issue a capability to a tool. The right to call taints the holder with the tool's label at once.\<close>

definition mint_kcap :: "config \<Rightarrow> pd_id \<Rightarrow> kcap \<Rightarrow> sys \<Rightarrow> sys" where
  "mint_kcap g p c s \<equiv>
    if Call \<in> k_rights c then raise g p (g_label g (k_obj c)) (add_kcap p c s) else add_kcap p c s"

text \<open>A right that would be an unsafe route out is not issued.\<close>

definition unsafe :: "config \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> right set \<Rightarrow> bool" where
  "unsafe g s p x R \<equiv> outbound R \<and> \<not> clears (g_clear g x) (y_taint s p)"

text \<open>A grant takes a buffer from its client before and wipes it, even if it is then refused.\<close>

definition take_back :: "config \<Rightarrow> obj_id \<Rightarrow> pd_id \<Rightarrow> sys \<Rightarrow> sys" where
  "take_back g x p s \<equiv> s\<lparr>
    y_caps := \<lambda>q k. map_option
      (\<lambda>c. if k_obj c = x \<and> q \<noteq> p \<and> g_server g x \<noteq> Some q then c\<lparr>k_rights := {}\<rparr> else c) (y_caps s q k),
    y_mem := (y_mem s)(x := '''')\<rparr>"

definition use_kbadge :: "obj_id \<Rightarrow> badge \<Rightarrow> sys \<Rightarrow> sys" where
  "use_kbadge x b s \<equiv> s\<lparr>y_badges := (y_badges s)(x := insert b (y_badges s x))\<rparr>"

text \<open>Remove everything derived from a capability.\<close>

definition drop_below :: "slot \<Rightarrow> sys \<Rightarrow> sys" where
  "drop_below k s \<equiv> s\<lparr>y_caps := \<lambda>p i.
     case y_caps s p i of None \<Rightarrow> None
     | Some c \<Rightarrow> if k \<in> fst ` set (k_line c) then None else Some c\<rparr>"

definition set_kcap :: "slot \<Rightarrow> kcap option \<Rightarrow> sys \<Rightarrow> sys" where
  "set_kcap k c s \<equiv> s\<lparr>y_caps := (y_caps s)(fst k := (y_caps s (fst k))(snd k := c))\<rparr>"

definition kcap_at :: "sys \<Rightarrow> slot \<Rightarrow> kcap option" where
  "kcap_at s k \<equiv> y_caps s (fst k) (snd k)"

text \<open>What a request does by itself. Every step then ends in leave.\<close>

fun sup_raw :: "config \<Rightarrow> sup_request \<Rightarrow> sys \<Rightarrow> sys" where
  "sup_raw g (SGrant p x R) s =
    (if p = monitor_pd \<or> R = {} \<or> Call \<in> R \<or> \<not> is_mem g x then s
     else let t = (if g_kind g x = Some Buffer \<and> R \<inter> {Read, Write} \<noteq> {} \<and> g_server g x \<noteq> Some p
                   then take_back g x p s else s)
       in if unsafe g t p x R then t
          else issue_kcap g p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None, k_line = []\<rparr> t)"
| "sup_raw g (SMint p x R b) s =
    (if p = monitor_pd \<or> R = {} \<or> b = 0 \<or> g_kind g x \<noteq> Some Tool \<or> b \<in> y_badges s x then s
     else if unsafe g s p x R then use_kbadge x b s
     else mint_kcap g p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = Some b, k_line = []\<rparr>
       (use_kbadge x b s))"
| "sup_raw g (SDeclassify p x b) s =
    (if p = monitor_pd \<or> b = 0 \<or> g_kind g x \<noteq> Some Sanitiser \<or> b \<in> y_badges s x then s
     else add_kcap p \<lparr>k_obj = x, k_rights = {Call}, k_issued = {Call}, k_badge = Some b, k_line = []\<rparr>
       (use_kbadge x b s))"
| "sup_raw g (SNarrow k R) s = (case kcap_at s k of
     Some c \<Rightarrow> if R \<subseteq> k_issued c
       then settle g s (drop_below k (set_kcap k (Some (c\<lparr>k_rights := k_rights c \<inter> R, k_issued := R\<rparr>)) s))
       else s
   | None \<Rightarrow> s)"
| "sup_raw g (SRevoke k) s = (case kcap_at s k of
     Some c \<Rightarrow> settle g s (drop_below k (set_kcap k None s))
   | None \<Rightarrow> s)"
| "sup_raw g (STaint p l) s = raise g p l s"
| "sup_raw g (SServe x) s =
     s\<lparr>y_recv := (y_recv s)(x := y_recv s x @ map (snd \<circ> snd) (y_queue s x)),
       y_queue := (y_queue s)(x := [])\<rparr>"
| "sup_raw g (SReply x) s =
     (let d = y_recv s x @ map (snd \<circ> snd) (y_calls s x); ps = map (fst \<circ> snd) (y_calls s x)
      in fold (\<lambda>p. raise g p (g_label g x)) ps
           (tell (set ps) (Data (g_answer g x (y_resp s x) d))
             (s\<lparr>y_recv := (y_recv s)(x := d), y_calls := (y_calls s)(x := [])\<rparr>)))"

definition put :: "obj_id \<Rightarrow> string \<Rightarrow> sys \<Rightarrow> sys" where
  "put x d s \<equiv> s\<lparr>y_recv := (y_recv s)(x := y_recv s x @ [d])\<rparr>"

text \<open>
  The outcome of DGive is hidden from the sender when it depends on the recipient.
  Only a grant gives a buffer to a new client.
\<close>

definition refused_quietly :: "config \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> pd_id \<Rightarrow> kcap \<Rightarrow> bool" where
  "refused_quietly g s p q c \<equiv>
    \<not> y_taint s p \<subseteq> y_taint s q \<or> unsafe g s q (k_obj c) (k_rights c) \<or>
    g_kind g (k_obj c) = Some Buffer \<and> k_rights c \<inter> {Read, Write} \<noteq> {} \<and>
      g_server g (k_obj c) \<noteq> Some q \<and> \<not> client g s (k_obj c) q"

definition derive :: "slot \<Rightarrow> kcap \<Rightarrow> right set \<Rightarrow> kcap" where
  "derive k c R \<equiv> c\<lparr>k_rights := R, k_issued := R, k_line := (k, k_issued c) # k_line c\<rparr>"

fun dom_raw :: "config \<Rightarrow> pd_id \<Rightarrow> dom_action \<Rightarrow> sys \<Rightarrow> sys" where
  "dom_raw g p (DRead k) s = (case y_caps s p k of
     Some c \<Rightarrow> let x = k_obj c in
       if Read \<in> k_rights c \<and> is_mem g x
       then raise g p (g_label g x) (tell {p} (Data [y_mem s x]) s) else tell {p} Refused s
   | None \<Rightarrow> tell {p} Refused s)"
| "dom_raw g p (DWrite k d) s = (case y_caps s p k of
     Some c \<Rightarrow> let x = k_obj c in
       if Write \<in> k_rights c \<and> is_mem g x then tell {p} Done (s\<lparr>y_mem := (y_mem s)(x := d)\<rparr>)
       else (case k_badge c of
         Some b \<Rightarrow>
           if Write \<in> k_rights c \<and> g_kind g x = Some Tool
           then tell {p} Done (s\<lparr>y_queue := (y_queue s)(x := y_queue s x @ [(b, p, d)])\<rparr>)
           else tell {p} Refused s
       | None \<Rightarrow> tell {p} Refused s)
   | None \<Rightarrow> tell {p} Refused s)"
| "dom_raw g p (DCall k d hold) s = (case y_caps s p k of
     Some c \<Rightarrow> let x = k_obj c in
       if Call \<notin> k_rights c then tell {p} Refused s
       else if g_kind g x = Some Sanitiser then
         (case g_san g x of
            Some (snk, ok) \<Rightarrow> if ok d then tell {p} (Data [''delivered'']) (put snk d s) else tell {p} Refused s
          | None \<Rightarrow> tell {p} Refused s)
       else (case k_badge c of
         Some b \<Rightarrow>
           if g_kind g x \<noteq> Some Tool then tell {p} Refused s
           else if hold then tell {p} Done (s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [(b, p, d)])\<rparr>)
           else raise g p (g_label g x)
             (tell {p} (Data (g_answer g x (y_resp s x) (y_recv s x @ [d]))) (put x d s))
       | None \<Rightarrow> tell {p} Refused s)
   | None \<Rightarrow> tell {p} Refused s)"
| "dom_raw g p (DCopy k R) s = (case y_caps s p k of
     Some c \<Rightarrow>
       if R \<noteq> {} \<and> R \<subseteq> k_rights c then tell {p} Done (add_kcap p (derive (p, k) c R) s)
       else tell {p} Refused s
   | None \<Rightarrow> tell {p} Refused s)"
| "dom_raw g p (DGive k via q) s = (case (y_caps s p k, y_caps s p via) of
     (Some c, Some v) \<Rightarrow>
       if q \<noteq> monitor_pd \<and> k_rights c \<noteq> {} \<and> Grant \<in> k_rights v \<and> g_kind g (k_obj v) = Some Tool \<and>
          g_server g (k_obj v) = Some q \<and> clears (g_clear g (k_obj v)) (y_taint s p)
       then tell {p} Done (if refused_quietly g s p q c then s
         else issue_kcap g q (derive (p, k) c (k_rights c)) s)
       else tell {p} Refused s
   | _ \<Rightarrow> tell {p} Refused s)"
| "dom_raw g p DIdle s = s"

text \<open>
  A tool server finds a client's buffer from the badge of the request. A domain that
  loses a buffer therefore loses Write and Call on every endpoint of the buffer's server.
  Here s is the state before the step and t the state that the step itself leads to.
\<close>

definition lost_server :: "config \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> pd_id \<Rightarrow> bool" where
  "lost_server g s t p S \<equiv> \<exists>x. g_server g x = Some S \<and> client g s x p \<and> \<not> client g t x p"

definition unserved :: "config \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> kcap \<Rightarrow> bool" where
  "unserved g s t p c \<equiv> (g_kind g (k_obj c) = Some Tool \<or> g_kind g (k_obj c) = Some Sanitiser) \<and>
    (\<exists>S. g_server g (k_obj c) = Some S \<and> lost_server g s t p S)"

definition strip :: "config \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> sys" where
  "strip g s t \<equiv> t\<lparr>y_caps := \<lambda>p k. map_option
     (\<lambda>c. if unserved g s t p c then c\<lparr>k_rights := k_rights c - {Write, Call}\<rparr> else c) (y_caps t p k)\<rparr>"

definition leave :: "config \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> sys" where
  "leave g s t \<equiv> settle g t (strip g s t)"

definition sup_step :: "config \<Rightarrow> sup_request \<Rightarrow> sys \<Rightarrow> sys" where
  "sup_step g r s \<equiv> leave g s (sup_raw g r s)"

definition dom_step :: "config \<Rightarrow> pd_id \<Rightarrow> dom_action \<Rightarrow> sys \<Rightarrow> sys" where
  "dom_step g p a s \<equiv> leave g s (dom_raw g p a s)"

lemmas leave_defs = sup_step_def dom_step_def leave_def strip_def unserved_def lost_server_def

fun ystep :: "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> sys \<Rightarrow> sys" where
  "ystep g prog (Ask r) s = sup_step g r s"
| "ystep g prog (Go p) s = dom_step g p (prog p (y_seen s p) (y_taint s p) (y_caps s p)) s"

definition yrun :: "config \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> sys \<Rightarrow> sys" where
  "yrun g prog es s \<equiv> fold (ystep g prog) es s"

text \<open>Secrets are the contents of memory and what tools hold when the system boots.\<close>

definition yboot :: "(obj_id \<Rightarrow> string) \<Rightarrow> (obj_id \<Rightarrow> string) \<Rightarrow> sys" where
  "yboot d r \<equiv> \<lparr>y_taint = \<lambda>_. {}, y_caps = \<lambda>_ _. None, y_next = \<lambda>_. 1, y_seen = \<lambda>_. [],
    y_mem = d, y_recv = \<lambda>_. [], y_resp = r, y_badges = \<lambda>_. {}, y_queue = \<lambda>_. [], y_calls = \<lambda>_. []\<rparr>"

section \<open>Invariant\<close>

text \<open>
  Slots are numbered from 1 and unused slots are empty, and an outbound right is one that
  the holder's taint permits (I5). The monitor's own capabilities are not part of the
  picture. A message has a live capability with its badge behind it, and whoever made a
  call was once given a capability. Ancestors are live, with the rights that their
  descendants record. A buffer has one client.
\<close>

definition caps_ok :: "config \<Rightarrow> sys \<Rightarrow> bool" where
  "caps_ok g s \<equiv> (\<forall>p. 0 < y_next s p) \<and> (\<forall>p k c. y_caps s p k = Some c \<longrightarrow>
     p \<noteq> monitor_pd \<and> 0 < k \<and> k < y_next s p \<and> (outbound (k_rights c) \<longrightarrow> clears (g_clear g (k_obj c)) (y_taint s p)))"

definition messages_ok :: "config \<Rightarrow> sys \<Rightarrow> bool" where
  "messages_ok g s \<equiv> \<forall>x b p d.
     ((b, p, d) \<in> set (y_queue s x) \<longrightarrow> g_kind g x = Some Tool \<and> (\<exists>q. holds s q x b Write)) \<and>
     ((b, p, d) \<in> set (y_calls s x) \<longrightarrow>
        g_kind g x = Some Tool \<and> (\<exists>q. holds s q x b Call) \<and> p \<noteq> monitor_pd \<and> 1 < y_next s p)"

definition lines_ok :: "sys \<Rightarrow> bool" where
  "lines_ok s \<equiv> \<forall>p i c k I. y_caps s p i = Some c \<and> (k, I) \<in> set (k_line c) \<longrightarrow>
     (\<exists>a. kcap_at s k = Some a \<and> k_issued a = I \<and> set (k_line a) \<subseteq> set (k_line c))"

definition one_client :: "config \<Rightarrow> sys \<Rightarrow> bool" where
  "one_client g s \<equiv> \<forall>x p q. client g s x p \<and> client g s x q \<longrightarrow> p = q"

definition sys_ok :: "config \<Rightarrow> sys \<Rightarrow> bool" where
  "sys_ok g s \<equiv> caps_ok g s \<and> messages_ok g s \<and> lines_ok s \<and> one_client g s"

lemmas sys_ok_defs = sys_ok_def caps_ok_def messages_ok_def lines_ok_def one_client_def

section \<open>Every transition keeps the invariant\<close>

lemma sys_ok_boot: "sys_ok g (yboot d r)"
  by (simp add: sys_ok_defs client_def yboot_def)

lemma sys_okD:
  assumes "sys_ok g s"
  shows "caps_ok g s" "messages_ok g s" "lines_ok s" "one_client g s"
  using assms by (simp_all add: sys_ok_def)

lemma sys_ok_next: "sys_ok g s \<Longrightarrow> 0 < y_next s p"
  by (simp add: sys_ok_def caps_ok_def)

lemma sys_ok_cap:
  assumes "sys_ok g s" "y_caps s p k = Some c"
  shows "p \<noteq> monitor_pd" "0 < k" "k < y_next s p" "outbound (k_rights c) \<Longrightarrow> clears (g_clear g (k_obj c)) (y_taint s p)"
  using assms unfolding sys_ok_def caps_ok_def by blast+

lemma caps_okI:
  assumes "\<And>p. 0 < y_next s p" "\<And>p k c. y_caps s p k = Some c \<Longrightarrow> p \<noteq> monitor_pd \<and> 0 < k \<and> k < y_next s p"
    "\<And>p k c. \<lbrakk> y_caps s p k = Some c; outbound (k_rights c) \<rbrakk> \<Longrightarrow> clears (g_clear g (k_obj c)) (y_taint s p)"
  shows "caps_ok g s"
  using assms unfolding caps_ok_def by blast

lemma outbound_mono: "outbound R \<Longrightarrow> R \<subseteq> R' \<Longrightarrow> outbound R'"
  by (auto simp: outbound_def)

definition kfewer :: "kcap \<Rightarrow> kcap \<Rightarrow> bool" where
  "kfewer c c' \<equiv> k_obj c' = k_obj c \<and> k_badge c' = k_badge c \<and> k_line c' = k_line c \<and> k_rights c' \<subseteq> k_rights c"

definition shrinks :: "sys \<Rightarrow> sys \<Rightarrow> bool" where
  "shrinks s t \<equiv> \<forall>p k c'. y_caps t p k = Some c' \<longrightarrow> (\<exists>c. y_caps s p k = Some c \<and> kfewer c c')"

lemma shrinksE:
  assumes "shrinks s t" "y_caps t p k = Some c'"
  obtains c where "y_caps s p k = Some c" "kfewer c c'"
  using assms unfolding shrinks_def by blast

lemma shrinks_client:
  assumes "shrinks s t" "client g t x p"
  shows "client g s x p"
proof -
  obtain k c where c: "g_kind g x = Some Buffer" "g_server g x \<noteq> Some p" "y_caps t p k = Some c" "k_obj c = x"
    "k_rights c \<inter> {Read, Write} \<noteq> {}"
    using assms(2) unfolding client_def by blast
  obtain d where d: "y_caps s p k = Some d" "kfewer d c" using shrinksE[OF assms(1) c(3)] .
  then have "k_obj d = x" "k_rights c \<subseteq> k_rights d" using c(4) unfolding kfewer_def by simp_all
  moreover have "k_rights d \<inter> {Read, Write} \<noteq> {}" using c(5) calculation(2) by blast
  ultimately show ?thesis using c(1,2) d(1) unfolding client_def by blast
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

lemma holds_settle [simp]: "holds (settle g s t) = holds t"
  by (simp add: holds_def fun_eq_iff)

lemma client_settle [simp]: "client g (settle g' s t) = client g t"
  by (simp add: client_def fun_eq_iff)

lemma lines_settle [simp]: "lines_ok (settle g s t) = lines_ok t"
  by (simp add: lines_ok_def kcap_at_def)

lemma sys_ok_settle:
  assumes ok: "sys_ok g s" and less: "shrinks s t" and lines: "lines_ok t"
    and flow: "\<And>p k c. y_caps t p k = Some c \<Longrightarrow> outbound (k_rights c) \<Longrightarrow> clears (g_clear g (k_obj c)) (y_taint t p)"
    and same: "y_next t = y_next s" "y_queue t = y_queue s" "y_calls t = y_calls s"
  shows "sys_ok g (settle g s t)"
proof -
  have "caps_ok g (settle g s t)"
  proof (rule caps_okI, unfold settle_same same)
    show "0 < y_next s p" for p by (rule sys_ok_next[OF ok])
    show "p \<noteq> monitor_pd \<and> 0 < k \<and> k < y_next s p" if c: "y_caps t p k = Some c" for p k c
      using shrinksE[OF less c] sys_ok_cap(1-3)[OF ok] by metis
  qed (rule flow)
  moreover have "messages_ok g (settle g s t)"
    using sys_okD(2)[OF ok] unfolding messages_ok_def settle_queue settle_calls settle_same same holds_settle by auto
  moreover have "one_client g (settle g s t)"
    using sys_okD(4)[OF ok] shrinks_client[OF less] unfolding one_client_def client_settle by blast
  ultimately show ?thesis using lines by (simp add: sys_ok_def)
qed

lemma cut_kcap_fields [simp]:
  "k_obj (cut_kcap g l c) = k_obj c" "k_badge (cut_kcap g l c) = k_badge c"
  "k_line (cut_kcap g l c) = k_line c" "k_issued (cut_kcap g l c) = k_issued c"
  by (simp_all add: cut_kcap_def)

lemma cut_kcap_rights: "k_rights (cut_kcap g l c) \<subseteq> k_rights c"
  "outbound (k_rights (cut_kcap g l c)) \<Longrightarrow> clears (g_clear g (k_obj c)) l"
  by (auto simp: cut_kcap_def outbound_def split: if_split_asm)

lemma lines_ok_same:
  assumes "lines_ok s"
    and "\<And>p k. rel_option (\<lambda>c c'. k_line c' = k_line c \<and> k_issued c' = k_issued c) (y_caps s p k) (y_caps t p k)"
  shows "lines_ok t"
  unfolding lines_ok_def
proof (intro allI impI, elim conjE)
  fix p i c k I assume c: "y_caps t p i = Some c" "(k, I) \<in> set (k_line c)"
  obtain c0 where c0: "y_caps s p i = Some c0" "k_line c = k_line c0"
    using assms(2)[of p i] c(1) by (auto simp: option_rel_Some2)
  then obtain a where a: "kcap_at s k = Some a" "k_issued a = I" "set (k_line a) \<subseteq> set (k_line c)"
    using assms(1) c(2) unfolding lines_ok_def by metis
  then obtain a' where "kcap_at t k = Some a'" "k_line a' = k_line a" "k_issued a' = k_issued a"
    using assms(2)[of "fst k" "snd k"] unfolding kcap_at_def by (auto simp: option_rel_Some1)
  then show "\<exists>a. kcap_at t k = Some a \<and> k_issued a = I \<and> set (k_line a) \<subseteq> set (k_line c)" using a by auto
qed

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

lemma raised_shrinks: "shrinks s (raised g P l s)"
  unfolding shrinks_def kfewer_def raised_def using cut_kcap_rights(1) by (auto split: if_split_asm)

lemma raise_raised:
  "raise g p l s =
    (if p = monitor_pd \<or> l \<subseteq> y_taint s p then s else settle g s (raised g {p} l s))"
proof -
  have "s\<lparr>y_taint := (y_taint s)(p := y_taint s p \<union> l),
      y_caps := (y_caps s)(p := \<lambda>k. map_option (cut_kcap g (y_taint s p \<union> l)) (y_caps s p k))\<rparr> =
    raised g {p} l s"
    by (intro sys.equality) (auto simp: raised_def fun_eq_iff)
  then show ?thesis unfolding raise_def by (simp only:)
qed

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

lemma sys_ok_raise: "sys_ok g s \<Longrightarrow> sys_ok g (raise g p l s)"
  by (simp add: raise_raised sys_ok_raised)

text \<open>
  Take a capability away, or replace it by a weaker one, and remove everything derived
  from it. Revoking and narrowing both do this and then settle.
\<close>

definition without :: "slot \<Rightarrow> kcap option \<Rightarrow> sys \<Rightarrow> sys" where
  "without k e s \<equiv> drop_below k (set_kcap k e s)"

lemma without_fields [simp]:
  "y_taint (without k e s) = y_taint s" "y_next (without k e s) = y_next s" "y_seen (without k e s) = y_seen s"
  "y_mem (without k e s) = y_mem s" "y_recv (without k e s) = y_recv s" "y_resp (without k e s) = y_resp s"
  "y_badges (without k e s) = y_badges s" "y_queue (without k e s) = y_queue s" "y_calls (without k e s) = y_calls s"
  by (simp_all add: without_def drop_below_def set_kcap_def)

abbreviation weakened :: "sys \<Rightarrow> slot \<Rightarrow> kcap option \<Rightarrow> bool" where
  "weakened s k e \<equiv> e = None \<or> (\<exists>c c'. kcap_at s k = Some c \<and> e = Some c' \<and> kfewer c c')"

lemma without_at: "y_caps (without k e s) p i =
    (case (if (p, i) = k then e else y_caps s p i) of None \<Rightarrow> None
      | Some c \<Rightarrow> if k \<in> fst ` set (k_line c) then None else Some c)"
  unfolding without_def drop_below_def set_kcap_def by (cases k) auto

lemma without_shrinks:
  assumes e: "weakened s k e"
  shows "shrinks s (without k e s)"
  unfolding shrinks_def
proof (intro allI impI)
  fix p i c' assume "y_caps (without k e s) p i = Some c'"
  then have "(if (p, i) = k then e else y_caps s p i) = Some c'"
    unfolding without_at by (auto split: option.splits if_split_asm)
  then show "\<exists>c. y_caps s p i = Some c \<and> kfewer c c'"
    using e by (cases "(p, i) = k") (auto simp: kcap_at_def kfewer_def)
qed

lemma sys_ok_without:
  assumes ok: "sys_ok g s" and e: "weakened s k e"
  shows "sys_ok g (settle g s (without k e s))"
proof -
  let ?t = "without k e s"
  note at = without_at[of k e s]
  have less: "shrinks s ?t" by (rule without_shrinks[OF e])
  moreover have "lines_ok ?t"
    unfolding lines_ok_def
  proof (intro allI impI, elim conjE)
    fix p i c' j I assume c': "y_caps ?t p i = Some c'" "(j, I) \<in> set (k_line c')"
    have k: "k \<notin> fst ` set (k_line c')" using c'(1) unfolding at by (auto split: option.splits if_split_asm)
    then have j: "j \<noteq> k" using c'(2) by force
    obtain c0 where c0: "y_caps s p i = Some c0" "kfewer c0 c'" using shrinksE[OF less c'(1)] .
    then obtain a where a: "kcap_at s j = Some a" "k_issued a = I" "set (k_line a) \<subseteq> set (k_line c')"
      using sys_okD(3)[OF ok] c'(2) unfolding lines_ok_def kfewer_def by metis
    then have "k \<notin> fst ` set (k_line a)" using k by blast
    then have "kcap_at ?t j = Some a" using a(1) j unfolding kcap_at_def at by simp
    then show "\<exists>a. kcap_at ?t j = Some a \<and> k_issued a = I \<and> set (k_line a) \<subseteq> set (k_line c')" using a by blast
  qed
  moreover have "clears (g_clear g (k_obj c')) (y_taint ?t q)"
    if c': "y_caps ?t q i = Some c'" "outbound (k_rights c')" for q i c'
  proof -
    obtain c0 where "y_caps s q i = Some c0" "kfewer c0 c'" using shrinksE[OF less c'(1)] .
    then show ?thesis using sys_ok_cap(4)[OF ok, of q i c0] outbound_mono[OF c'(2), of "k_rights c0"]
      by (simp add: kfewer_def)
  qed
  ultimately show ?thesis
    by (intro sys_ok_settle[OF ok]) simp_all
qed

lemma add_kcap_fields [simp]:
  "y_taint (add_kcap p c s) = y_taint s" "y_seen (add_kcap p c s) = y_seen s" "y_mem (add_kcap p c s) = y_mem s"
  "y_recv (add_kcap p c s) = y_recv s" "y_resp (add_kcap p c s) = y_resp s" "y_badges (add_kcap p c s) = y_badges s"
  "y_queue (add_kcap p c s) = y_queue s" "y_calls (add_kcap p c s) = y_calls s"
  by (simp_all add: add_kcap_def)

lemma add_kcap_at: "y_caps (add_kcap p c s) q k = (if q = p \<and> k = y_next s p then Some c else y_caps s q k)"
  by (simp add: add_kcap_def)

lemma add_keeps_cap:
  assumes "sys_ok g s" "y_caps s q k = Some e"
  shows "y_caps (add_kcap p c s) q k = Some e"
  using sys_ok_cap(3)[OF assms] assms(2) by (auto simp: add_kcap_at)

lemma add_keeps_holds: "sys_ok g s \<Longrightarrow> holds s q x b r \<Longrightarrow> holds (add_kcap p c s) q x b r"
  unfolding holds_def using add_keeps_cap by blast

lemma messages_ok_add:
  assumes "sys_ok g s"
  shows "messages_ok g (add_kcap p c s)"
proof -
  have "y_next s q \<le> y_next (add_kcap p c s) q" for q by (simp add: add_kcap_def)
  then show ?thesis
    using sys_okD(2)[OF assms] add_keeps_holds[OF assms] unfolding messages_ok_def add_kcap_fields
    by (blast intro: less_le_trans)
qed

lemma sys_ok_add:
  assumes ok: "sys_ok g s" and p: "p \<noteq> monitor_pd"
    and flow: "outbound (k_rights c) \<Longrightarrow> clears (g_clear g (k_obj c)) (y_taint s p)"
    and line: "\<And>k I. (k, I) \<in> set (k_line c) \<Longrightarrow>
      \<exists>a. kcap_at s k = Some a \<and> k_issued a = I \<and> set (k_line a) \<subseteq> set (k_line c)"
    and single: "\<And>q. \<lbrakk> g_kind g (k_obj c) = Some Buffer; k_rights c \<inter> {Read, Write} \<noteq> {};
      g_server g (k_obj c) \<noteq> Some p; client g s (k_obj c) q \<rbrakk> \<Longrightarrow> q = p"
  shows "sys_ok g (add_kcap p c s)"
proof -
  let ?t = "add_kcap p c s"
  note caps = add_kcap_at[of p c s]
  have nxt: "y_next ?t q = (if q = p then Suc (y_next s p) else y_next s q)" for q by (simp add: add_kcap_def)
  have cl: "client g ?t x q \<Longrightarrow> client g s x q \<or> q = p \<and> x = k_obj c \<and> g_kind g x = Some Buffer \<and>
      k_rights c \<inter> {Read, Write} \<noteq> {} \<and> g_server g x \<noteq> Some p" for x q
    unfolding client_def caps by (auto split: if_split_asm)
  have "caps_ok g ?t"
  proof (rule caps_okI)
    show "0 < y_next ?t q" for q using sys_ok_next[OF ok] nxt by simp
    show "q \<noteq> monitor_pd \<and> 0 < k \<and> k < y_next ?t q" if "y_caps ?t q k = Some e" for q k e
      using that sys_ok_cap(1-3)[OF ok, of q k e] sys_ok_next[OF ok, of p] p unfolding caps nxt
      by (auto split: if_split_asm)
    show "clears (g_clear g (k_obj e)) (y_taint ?t q)" if "y_caps ?t q k = Some e" "outbound (k_rights e)" for q k e
      using that sys_ok_cap(4)[OF ok, of q k e] flow unfolding caps by (auto split: if_split_asm)
  qed
  moreover have "messages_ok g ?t" by (rule messages_ok_add[OF ok])
  moreover have "lines_ok ?t"
    unfolding lines_ok_def
  proof (intro allI impI, elim conjE)
    fix q i e k I assume e: "y_caps ?t q i = Some e" "(k, I) \<in> set (k_line e)"
    have "\<exists>a. kcap_at s k = Some a \<and> k_issued a = I \<and> set (k_line a) \<subseteq> set (k_line e)"
    proof (cases "q = p \<and> i = y_next s p")
      case True then show ?thesis using e line unfolding caps by simp
    next
      case False
      then have "y_caps s q i = Some e" using e(1) unfolding caps by (simp only: if_False)
      then show ?thesis using e(2) sys_okD(3)[OF ok] unfolding lines_ok_def by blast
    qed
    then show "\<exists>a. kcap_at ?t k = Some a \<and> k_issued a = I \<and> set (k_line a) \<subseteq> set (k_line e)"
      unfolding kcap_at_def using add_keeps_cap[OF ok] by blast
  qed
  moreover have "one_client g ?t"
    unfolding one_client_def
  proof (intro allI impI, elim conjE)
    fix x q q' assume "client g ?t x q" "client g ?t x q'"
    then show "q = q'" using cl single sys_okD(4)[OF ok] unfolding one_client_def by metis
  qed
  ultimately show ?thesis by (simp add: sys_ok_def)
qed

lemma sys_ok_issue: "sys_ok g (add_kcap p c s) \<Longrightarrow> sys_ok g (issue_kcap g p c s)"
  by (simp add: issue_kcap_def sys_ok_raise)

lemma take_back_fields [simp]:
  "y_taint (take_back g x p s) = y_taint s" "y_next (take_back g x p s) = y_next s"
  "y_queue (take_back g x p s) = y_queue s" "y_calls (take_back g x p s) = y_calls s"
  "y_seen (take_back g x p s) = y_seen s" "y_recv (take_back g x p s) = y_recv s"
  "y_resp (take_back g x p s) = y_resp s" "y_badges (take_back g x p s) = y_badges s"
  by (simp_all add: take_back_def)

lemma take_back_shrinks: "shrinks s (take_back g x p s)"
  unfolding shrinks_def
proof (intro allI impI)
  fix q k c' assume "y_caps (take_back g x p s) q k = Some c'"
  then obtain c where c: "y_caps s q k = Some c"
    "c' = (if k_obj c = x \<and> q \<noteq> p \<and> g_server g x \<noteq> Some q then c\<lparr>k_rights := {}\<rparr> else c)"
    by (auto simp: take_back_def)
  then have "kfewer c c'" by (simp add: kfewer_def)
  then show "\<exists>c. y_caps s q k = Some c \<and> kfewer c c'" using c(1) by blast
qed

lemma take_back_client:
  assumes "client g (take_back g x p s) x q"
  shows "q = p"
proof (rule ccontr)
  assume q: "q \<noteq> p"
  obtain k c where c: "g_server g x \<noteq> Some q" "y_caps (take_back g x p s) q k = Some c" "k_obj c = x"
    "k_rights c \<inter> {Read, Write} \<noteq> {}"
    using assms unfolding client_def by blast
  obtain e where "c = (if k_obj e = x \<and> q \<noteq> p \<and> g_server g x \<noteq> Some q then e\<lparr>k_rights := {}\<rparr> else e)"
    using c(2) by (auto simp: take_back_def)
  then show False using c(1,3,4) q by (cases "k_obj e = x") simp_all
qed

lemma sys_ok_take_back:
  assumes ok: "sys_ok g s" and x: "g_kind g x = Some Buffer"
  shows "sys_ok g (take_back g x p s)"
proof -
  let ?t = "take_back g x p s"
  note less = take_back_shrinks[of s g x p]
  have "caps_ok g ?t"
  proof (rule caps_okI, unfold take_back_fields)
    show "0 < y_next s q" for q by (rule sys_ok_next[OF ok])
    show "q \<noteq> monitor_pd \<and> 0 < k \<and> k < y_next s q" if c: "y_caps ?t q k = Some c" for q k c
      using shrinksE[OF less c] sys_ok_cap(1-3)[OF ok] by metis
    show "clears (g_clear g (k_obj c)) (y_taint s q)" if c: "y_caps ?t q k = Some c" "outbound (k_rights c)" for q k c
    proof -
      obtain c0 where "y_caps s q k = Some c0" "kfewer c0 c" using shrinksE[OF less c(1)] .
      then show ?thesis using sys_ok_cap(4)[OF ok, of q k c0] outbound_mono[OF c(2), of "k_rights c0"]
        by (simp add: kfewer_def)
    qed
  qed
  moreover have "holds ?t q y b r" if h: "holds s q y b r" "y \<noteq> x" for q y b r
    using h unfolding holds_def take_back_def by auto
  then have "messages_ok g ?t"
    using sys_okD(2)[OF ok] x unfolding messages_ok_def take_back_fields
    by (metis obj_kind.distinct(3) option.inject)
  moreover have "lines_ok ?t"
    by (rule lines_ok_same[OF sys_okD(3)[OF ok]]) (simp add: take_back_def option.rel_map option.rel_refl)
  moreover have "one_client g ?t"
    using sys_okD(4)[OF ok] shrinks_client[OF less] unfolding one_client_def by blast
  ultimately show ?thesis by (simp add: sys_ok_def)
qed

text \<open>Changes that leave capabilities alone.\<close>

lemma sys_ok_cong:
  assumes "sys_ok g s" "y_caps t = y_caps s" "y_taint t = y_taint s" "y_next t = y_next s"
    and "\<And>x b p d. (b, p, d) \<in> set (y_queue t x) \<Longrightarrow> (b, p, d) \<in> set (y_queue s x) \<or>
      g_kind g x = Some Tool \<and> (\<exists>q. holds s q x b Write)"
    and "\<And>x b p d. (b, p, d) \<in> set (y_calls t x) \<Longrightarrow> (b, p, d) \<in> set (y_calls s x) \<or>
      g_kind g x = Some Tool \<and> (\<exists>q. holds s q x b Call) \<and> p \<noteq> monitor_pd \<and> 1 < y_next s p"
  shows "sys_ok g t"
proof -
  have h: "holds t = holds s" "client g t = client g s" "kcap_at t = kcap_at s"
    using assms(2) by (simp_all add: holds_def client_def kcap_at_def fun_eq_iff)
  note s = sys_okD[OF assms(1)]
  have "messages_ok g t"
    unfolding messages_ok_def h assms(4)
  proof (intro allI)
    fix x b p d
    have "((b, p, d) \<in> set (y_queue s x) \<longrightarrow> g_kind g x = Some Tool \<and> (\<exists>q. holds s q x b Write)) \<and>
        ((b, p, d) \<in> set (y_calls s x) \<longrightarrow>
          g_kind g x = Some Tool \<and> (\<exists>q. holds s q x b Call) \<and> p \<noteq> monitor_pd \<and> 1 < y_next s p)"
      using s(2) unfolding messages_ok_def by (elim allE)
    then show "((b, p, d) \<in> set (y_queue t x) \<longrightarrow> g_kind g x = Some Tool \<and> (\<exists>q. holds s q x b Write)) \<and>
        ((b, p, d) \<in> set (y_calls t x) \<longrightarrow>
          g_kind g x = Some Tool \<and> (\<exists>q. holds s q x b Call) \<and> p \<noteq> monitor_pd \<and> 1 < y_next s p)"
      using assms(5)[of b p d x] assms(6)[of b p d x] by argo
  qed
  then show ?thesis using s(1,3,4) unfolding sys_ok_def caps_ok_def lines_ok_def one_client_def h assms(2-4) by simp
qed

lemma sys_ok_tell [simp]: "sys_ok g (tell P a s) = sys_ok g s"
  by (simp add: tell_def sys_ok_defs holds_def client_def kcap_at_def)

lemma settle_tell: "settle g (tell P a s) (tell P a t) = tell P a (settle g s t)"
  by (simp add: settle_def tell_def holds_def client_def cong: if_cong)

lemma raise_tell: "raise g p l (tell P a s) = tell P a (raise g p l s)"
proof -
  have "raised g {p} l (tell P a s) = tell P a (raised g {p} l s)" "y_taint (tell P a s) = y_taint s"
    by (simp_all add: raised_def tell_def cong: if_cong)
  then show ?thesis by (simp add: raise_raised settle_tell)
qed

lemma raises_tell: "fold (\<lambda>p. raise g p l) ps (tell P a s) = tell P a (fold (\<lambda>p. raise g p l) ps s)"
  by (induction ps arbitrary: s) (simp_all add: raise_tell)

lemma issue_tell: "issue_kcap g p c (tell P a s) = tell P a (issue_kcap g p c s)"
proof -
  have "add_kcap p c (tell P a s) = tell P a (add_kcap p c s)"
    by (simp add: add_kcap_def tell_def cong: if_cong)
  then show ?thesis by (simp add: issue_kcap_def raise_tell)
qed

lemma sys_ok_put [simp]: "sys_ok g (put x d s) = sys_ok g s"
  by (simp add: put_def sys_ok_defs holds_def client_def kcap_at_def)

lemma sys_ok_use_badge [simp]: "sys_ok g (use_kbadge x b s) = sys_ok g s"
  by (simp add: use_kbadge_def sys_ok_defs holds_def client_def kcap_at_def)

lemma use_kbadge_taint [simp]: "y_taint (use_kbadge x b s) = y_taint s"
  by (simp add: use_kbadge_def)

lemma sys_ok_raises: "sys_ok g s \<Longrightarrow> sys_ok g (fold (\<lambda>p. raise g p l) ps s)"
  by (induction ps arbitrary: s) (simp_all add: sys_ok_raise)

text \<open>What a grant starts from: the buffer has already left its client before.\<close>

definition grant_from :: "config \<Rightarrow> obj_id \<Rightarrow> pd_id \<Rightarrow> right set \<Rightarrow> sys \<Rightarrow> sys" where
  "grant_from g x p R s \<equiv>
    if g_kind g x = Some Buffer \<and> R \<inter> {Read, Write} \<noteq> {} \<and> g_server g x \<noteq> Some p then take_back g x p s else s"

lemma sys_ok_grant_from: "sys_ok g s \<Longrightarrow> sys_ok g (grant_from g x p R s)"
  by (simp add: grant_from_def sys_ok_take_back)

lemma sup_raw_grant:
  "sup_raw g (SGrant p x R) s =
    (if p = monitor_pd \<or> R = {} \<or> Call \<in> R \<or> \<not> is_mem g x then s
     else if unsafe g (grant_from g x p R s) p x R then grant_from g x p R s
     else issue_kcap g p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None, k_line = []\<rparr>
       (grant_from g x p R s))"
  unfolding sup_raw.simps Let_def grant_from_def[symmetric] ..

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

lemma sys_ok_sup_raw:
  assumes ok: "sys_ok g s" and san: "open_sanitisers g"
  shows "sys_ok g (sup_raw g r s)"
proof (cases r)
  case (SGrant p x R)
  show ?thesis unfolding SGrant sup_raw_grant
    using ok sys_ok_grant_from[OF ok] sys_ok_issue[OF sys_ok_grant[OF ok]] by simp
next
  case (SMint p x R b)
  have "sys_ok g (add_kcap p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = Some b, k_line = []\<rparr> (use_kbadge x b s))"
    if "\<not> unsafe g s p x R" "g_kind g x = Some Tool" "p \<noteq> monitor_pd"
    by (rule sys_ok_add) (use ok that in \<open>simp_all add: unsafe_def\<close>)
  then show ?thesis unfolding SMint using ok by (simp add: mint_kcap_def sys_ok_raise)
next
  case (SDeclassify p x b)
  have "sys_ok g (add_kcap p \<lparr>k_obj = x, k_rights = {Call}, k_issued = {Call}, k_badge = Some b, k_line = []\<rparr>
      (use_kbadge x b s))" if "g_kind g x = Some Sanitiser" "p \<noteq> monitor_pd"
    by (rule sys_ok_add) (use ok san that in \<open>simp_all add: open_sanitisers_def clears_def\<close>)
  then show ?thesis unfolding SDeclassify using ok by simp
next
  case (SNarrow k R)
  then show ?thesis using ok
    by (auto split: option.split intro!: sys_ok_without[unfolded without_def] simp: kfewer_def)
next
  case (SRevoke k)
  then show ?thesis using ok by (auto split: option.split intro!: sys_ok_without[unfolded without_def])
next
  case (STaint p l)
  then show ?thesis using sys_ok_raise[OF ok] by simp
next
  case (SServe x)
  have "sys_ok g (sup_raw g (SServe x) s)" by (rule sys_ok_cong[OF ok]) (auto split: if_split_asm)
  then show ?thesis using SServe by simp
next
  case (SReply x)
  have "sys_ok g (s\<lparr>y_recv := (y_recv s)(x := d), y_calls := (y_calls s)(x := [])\<rparr>)" for d
    by (rule sys_ok_cong[OF ok]) (auto split: if_split_asm)
  then show ?thesis unfolding SReply by (simp add: Let_def sys_ok_raises)
qed

lemma line_derive:
  assumes ok: "sys_ok g s" and c: "y_caps s p k = Some c" and i: "(j, I) \<in> set (k_line (derive (p, k) c R))"
  shows "\<exists>a. kcap_at s j = Some a \<and> k_issued a = I \<and> set (k_line a) \<subseteq> set (k_line (derive (p, k) c R))"
proof (cases "(j, I) = ((p, k), k_issued c)")
  case True
  then show ?thesis using c by (auto simp: derive_def kcap_at_def)
next
  case False
  then have "(j, I) \<in> set (k_line c)" using i by (auto simp: derive_def)
  then obtain a where "kcap_at s j = Some a" "k_issued a = I" "set (k_line a) \<subseteq> set (k_line c)"
    using sys_okD(3)[OF ok] c unfolding lines_ok_def by metis
  then show ?thesis by (auto simp: derive_def)
qed

lemma derive_fields [simp]:
  "k_obj (derive k c R) = k_obj c" "k_rights (derive k c R) = R" "k_badge (derive k c R) = k_badge c"
  by (simp_all add: derive_def)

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

lemma sys_ok_dom_raw:
  assumes ok: "sys_ok g s"
  shows "sys_ok g (dom_raw g p a s)"
proof (cases a)
  case (DRead k)
  then show ?thesis using ok by (auto simp: Let_def sys_ok_raise split: option.split)
next
  case (DWrite k d)
  have "sys_ok g (s\<lparr>y_mem := m\<rparr>)" for m by (rule sys_ok_cong[OF ok]) auto
  moreover have "sys_ok g (s\<lparr>y_queue := (y_queue s)(x := y_queue s x @ [(b, p, d)])\<rparr>)"
    if "y_caps s p k = Some c" "k_obj c = x" "k_badge c = Some b" "Write \<in> k_rights c" "g_kind g x = Some Tool" for c x b
    by (rule sys_ok_cong[OF ok]) (use that in \<open>auto simp: holds_def split: if_split_asm\<close>)
  ultimately show ?thesis unfolding DWrite using ok by (auto simp: Let_def split: option.split)
next
  case (DCall k d hold)
  have "sys_ok g (s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [(b, p, d)])\<rparr>)"
    if "y_caps s p k = Some c" "k_obj c = x" "k_badge c = Some b" "Call \<in> k_rights c" "g_kind g x = Some Tool" for c x b
  proof (rule sys_ok_cong[OF ok])
    have "p \<noteq> monitor_pd \<and> 0 < k \<and> k < y_next s p" using sys_ok_cap(1-3)[OF ok \<open>y_caps s p k = Some c\<close>] by blast
    then have "p \<noteq> monitor_pd \<and> 1 < y_next s p" by linarith
    then show "(b', q, e) \<in> set (y_calls s y) \<or> g_kind g y = Some Tool \<and> (\<exists>q. holds s q y b' Call) \<and> q \<noteq> monitor_pd \<and> 1 < y_next s q"
      if "(b', q, e) \<in> set (y_calls (s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [(b, p, d)])\<rparr>) y)" for y b' q e
      using that \<open>y_caps s p k = Some c\<close> \<open>k_obj c = x\<close> \<open>k_badge c = Some b\<close> \<open>Call \<in> k_rights c\<close> \<open>g_kind g x = Some Tool\<close>
      by (auto simp: holds_def split: if_split_asm)
  qed simp_all
  then show ?thesis unfolding DCall using ok by (auto simp: Let_def sys_ok_raise split: option.split)
next
  case (DCopy k R)
  have "sys_ok g (add_kcap p (derive (p, k) c R) s)" if c: "y_caps s p k = Some c" "R \<subseteq> k_rights c" for c
  proof (rule sys_ok_add[OF ok sys_ok_cap(1)[OF ok c(1)]])
    show "clears (g_clear g (k_obj (derive (p, k) c R))) (y_taint s p)" if "outbound (k_rights (derive (p, k) c R))"
      using sys_ok_cap(4)[OF ok c(1)] outbound_mono[OF _ c(2)] that by simp
    show "\<exists>a. kcap_at s j = Some a \<and> k_issued a = I \<and> set (k_line a) \<subseteq> set (k_line (derive (p, k) c R))"
      if "(j, I) \<in> set (k_line (derive (p, k) c R))" for j I using line_derive[OF ok c(1) that] .
    show "q = p" if q: "g_kind g (k_obj (derive (p, k) c R)) = Some Buffer" "k_rights (derive (p, k) c R) \<inter> {Read, Write} \<noteq> {}"
      "g_server g (k_obj (derive (p, k) c R)) \<noteq> Some p" "client g s (k_obj (derive (p, k) c R)) q" for q
    proof -
      have "client g s (k_obj c) p" using q(1-3) c unfolding client_def derive_fields by blast
      then show ?thesis using q(4) sys_okD(4)[OF ok] unfolding one_client_def derive_fields by blast
    qed
  qed
  then show ?thesis unfolding DCopy using ok by (auto split: option.split)
next
  case (DGive k via q)
  show ?thesis unfolding DGive
    using ok sys_ok_issue[OF sys_ok_give[OF ok]] by (auto split: option.split)
qed (use ok in simp)

lemma strip_fields [simp]:
  "y_taint (strip g s t) = y_taint t" "y_next (strip g s t) = y_next t" "y_seen (strip g s t) = y_seen t"
  "y_mem (strip g s t) = y_mem t" "y_recv (strip g s t) = y_recv t" "y_resp (strip g s t) = y_resp t"
  "y_badges (strip g s t) = y_badges t" "y_queue (strip g s t) = y_queue t" "y_calls (strip g s t) = y_calls t"
  by (simp_all add: strip_def)

lemma strip_client: "client g (strip g s t) = client g t"
proof -
  have rw: "(\<exists>k c. y_caps (strip g s t) p k = Some c \<and> k_obj c = x \<and> k_rights c \<inter> {Read, Write} \<noteq> {}) \<longleftrightarrow>
      (\<exists>k c. y_caps t p k = Some c \<and> k_obj c = x \<and> k_rights c \<inter> {Read, Write} \<noteq> {})"
    if "g_kind g x = Some Buffer" for x p
    using that unfolding strip_def unserved_def by (fastforce split: if_split_asm)
  show ?thesis
  proof (intro ext)
    show "client g (strip g s t) x p = client g t x p" for x p
      unfolding client_def using rw[of x p] by (cases "g_kind g x = Some Buffer") (simp_all only: simp_thms)
  qed
qed

lemma leave_parts:
  "y_taint (leave g s t) = y_taint t" "y_mem (leave g s t) = y_mem t" "y_recv (leave g s t) = y_recv t"
  "y_resp (leave g s t) = y_resp t" "y_seen (leave g s t) = y_seen t" "y_caps (leave g s t) = y_caps (strip g s t)"
  "y_queue (leave g s t) = y_queue (settle g t (strip g s t))"
  "y_calls (leave g s t) = y_calls (settle g t (strip g s t))"
  by (simp_all add: leave_def) (rule ext, auto simp: settle_mem strip_client)

lemma strip_shrinks: "shrinks t (strip g s t)"
  by (auto simp: shrinks_def strip_def kfewer_def)

lemma sys_ok_leave:
  assumes ok: "sys_ok g t"
  shows "sys_ok g (leave g s t)"
  unfolding leave_def
proof (rule sys_ok_settle[OF ok strip_shrinks])
  show "lines_ok (strip g s t)"
    by (rule lines_ok_same[OF sys_okD(3)[OF ok]]) (simp add: strip_def option.rel_map option.rel_refl)
  show "clears (g_clear g (k_obj c)) (y_taint (strip g s t) p)"
    if c: "y_caps (strip g s t) p k = Some c" "outbound (k_rights c)" for p k c
  proof -
    obtain c0 where "y_caps t p k = Some c0" "kfewer c0 c" using shrinksE[OF strip_shrinks c(1)] .
    then show ?thesis using sys_ok_cap(4)[OF ok, of p k c0] outbound_mono[OF c(2), of "k_rights c0"]
      by (simp add: kfewer_def)
  qed
qed simp_all

lemma sys_ok_sup: "sys_ok g s \<Longrightarrow> open_sanitisers g \<Longrightarrow> sys_ok g (sup_step g r s)"
  by (simp add: sup_step_def sys_ok_leave sys_ok_sup_raw)

lemma sys_ok_dom: "sys_ok g s \<Longrightarrow> sys_ok g (dom_step g p a s)"
  by (simp add: dom_step_def sys_ok_leave sys_ok_dom_raw)

lemma sys_ok_step: "open_sanitisers g \<Longrightarrow> sys_ok g s \<Longrightarrow> sys_ok g (ystep g prog e s)"
  by (cases e) (simp_all add: sys_ok_sup sys_ok_dom)

lemma sys_ok_run: "open_sanitisers g \<Longrightarrow> sys_ok g s \<Longrightarrow> sys_ok g (yrun g prog es s)"
  unfolding yrun_def by (induction es arbitrary: s) (simp_all add: sys_ok_step)

section \<open>What an observer sees\<close>

text \<open>
  An observer at label L sees every domain whose taint is within L and every object
  whose label is within L. A domain knows its own capabilities, answers and calls in
  flight. The requests to the monitor are the same in both runs, and so are the badges
  that they named.
\<close>

definition ydom_view :: "label \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow>
    (label \<times> (nat \<Rightarrow> kcap option) \<times> nat \<times> obs list \<times> (obj_id \<Rightarrow> message list)) option" where
  "ydom_view L s p \<equiv> if y_taint s p \<subseteq> L
    then Some (y_taint s p, y_caps s p, y_next s p, y_seen s p,
               \<lambda>x. filter (\<lambda>m. fst (snd m) = p) (y_calls s x))
    else None"

definition yobj_view :: "config \<Rightarrow> label \<Rightarrow> sys \<Rightarrow> obj_id \<Rightarrow>
    (string \<times> string list \<times> string \<times> message list \<times> message list) option" where
  "yobj_view g L s x \<equiv> if g_label g x \<subseteq> L
    then Some (y_mem s x, y_recv s x, y_resp s x, y_queue s x, y_calls s x) else None"

definition ylow :: "config \<Rightarrow> label \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> bool" where
  "ylow g L s t \<equiv>
    ydom_view L s = ydom_view L t \<and> yobj_view g L s = yobj_view g L t \<and> y_badges s = y_badges t"

lemmas ylow_defs = ylow_def ydom_view_def yobj_view_def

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
  by (auto simp: ylow_defs put_def fun_eq_iff split: if_splits)

lemma ylow_boot:
  "(\<And>x. g_label g x \<subseteq> L \<Longrightarrow> d x = d' x \<and> r x = r' x) \<Longrightarrow> ylow g L (yboot d r) (yboot d' r')"
  by (auto simp: ylow_defs yboot_def fun_eq_iff)

section \<open>Sharing the right to call\<close>

text \<open>
  Each call in flight is backed by its caller alone. The confidentiality theorems need
  this. Clean-up goes by badge, so if another domain held a copy of the capability, that
  domain would decide whether the call outlives the caller's own capability. The caller
  is tainted by the reply, or not, and could tell an observer which it was.
\<close>

definition sole_caller :: "sys \<Rightarrow> bool" where
  "sole_caller s \<equiv> \<forall>x b p d q.
     (b, p, d) \<in> set (y_calls s x) \<and> holds s q x b Call \<longrightarrow> q = p"

text \<open>
  The condition always holds when capabilities to tools are never passed on, that is,
  when no request issues the right to pass one on (Grant on a tool). A badge then names
  one holder for good.
\<close>

definition no_passing :: "sys_event list \<Rightarrow> bool" where
  "no_passing es \<equiv> \<forall>p x R b. Ask (SMint p x R b) \<in> set es \<longrightarrow> Grant \<notin> R"

definition badge_held :: "sys \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> badge \<Rightarrow> bool" where
  "badge_held s p x b \<equiv> \<exists>k c. y_caps s p k = Some c \<and> k_obj c = x \<and> k_badge c = Some b"

definition private_badges :: "config \<Rightarrow> sys \<Rightarrow> bool" where
  "private_badges g s \<equiv>
    (\<forall>p x b. badge_held s p x b \<longrightarrow> b \<in> y_badges s x \<and> (\<forall>q. badge_held s q x b \<longrightarrow> q = p)) \<and>
    (\<forall>x b p d. (b, p, d) \<in> set (y_calls s x) \<longrightarrow> b \<in> y_badges s x \<and> (\<forall>q. badge_held s q x b \<longrightarrow> q = p)) \<and>
    (\<forall>p k c. y_caps s p k = Some c \<and> g_kind g (k_obj c) = Some Tool \<longrightarrow> Grant \<notin> k_rights c)"

lemma private_sole: "private_badges g s \<Longrightarrow> sole_caller s"
  unfolding private_badges_def sole_caller_def holds_def badge_held_def by blast

lemma private_boot: "private_badges g (yboot d r)"
  by (simp add: private_badges_def badge_held_def yboot_def)

lemma private_less:
  assumes s: "private_badges g s" and less: "shrinks s t" and badges: "\<And>x. y_badges s x \<subseteq> y_badges t x"
    and calls: "\<And>x. set (y_calls t x) \<subseteq> set (y_calls s x)"
  shows "private_badges g t"
proof -
  have held: "badge_held s p x b" if h: "badge_held t p x b" for p x b
  proof -
    obtain k c where c: "y_caps t p k = Some c" "k_obj c = x" "k_badge c = Some b"
      using h unfolding badge_held_def by blast
    obtain d where "y_caps s p k = Some d" "kfewer d c" using shrinksE[OF less c(1)] .
    then show ?thesis using c(2,3) unfolding badge_held_def kfewer_def by metis
  qed
  have "Grant \<notin> k_rights c" if c: "y_caps t p k = Some c" "g_kind g (k_obj c) = Some Tool" for p k c
  proof -
    obtain d where "y_caps s p k = Some d" "kfewer d c" using shrinksE[OF less c(1)] .
    then show ?thesis using s c(2) unfolding private_badges_def kfewer_def by (metis subsetD)
  qed
  moreover have "b \<in> y_badges t x \<and> (\<forall>q. badge_held t q x b \<longrightarrow> q = p)" if "badge_held t p x b" for p x b
    using held[OF that] held s badges unfolding private_badges_def by blast
  moreover have "b \<in> y_badges t x \<and> (\<forall>q. badge_held t q x b \<longrightarrow> q = p)" if "(b, p, d) \<in> set (y_calls t x)" for b p d x
    using that calls held s badges unfolding private_badges_def by blast
  ultimately show ?thesis unfolding private_badges_def by blast
qed

lemma shrinks_refl: "y_caps t = y_caps s \<Longrightarrow> shrinks s t"
  by (simp add: shrinks_def kfewer_def)

lemma private_settle:
  "private_badges g t \<Longrightarrow> private_badges g (settle g' s t)"
  by (erule private_less) (auto simp: shrinks_refl settle_calls)

lemma private_raise: "private_badges g s \<Longrightarrow> private_badges g (raise g' p l s)"
  using private_settle[OF private_less[OF _ raised_shrinks]] by (simp add: raise_raised)

lemma private_add:
  assumes s: "private_badges g s"
    and grant: "g_kind g (k_obj c) = Some Tool \<Longrightarrow> Grant \<notin> k_rights c"
    and badge: "\<And>b. k_badge c = Some b \<Longrightarrow> b \<in> y_badges s (k_obj c) \<and>
      (\<forall>q. badge_held s q (k_obj c) b \<longrightarrow> q = p) \<and> (\<forall>q d. (b, q, d) \<in> set (y_calls s (k_obj c)) \<longrightarrow> q = p)"
  shows "private_badges g (add_kcap p c s)"
proof -
  let ?t = "add_kcap p c s"
  note caps = add_kcap_at[of p c s]
  have held: "badge_held ?t q x b \<Longrightarrow> badge_held s q x b \<or> q = p \<and> x = k_obj c \<and> k_badge c = Some b" for q x b
    unfolding badge_held_def caps by (auto split: if_split_asm)
  have "Grant \<notin> k_rights e" if "y_caps ?t q k = Some e" "g_kind g (k_obj e) = Some Tool" for q k e
    using that s grant unfolding private_badges_def caps by (auto split: if_split_asm)
  moreover have "b \<in> y_badges ?t x \<and> (\<forall>r. badge_held ?t r x b \<longrightarrow> r = q)" if "badge_held ?t q x b" for q x b
    using held[OF that] held[of _ x b] s badge[of b] unfolding private_badges_def add_kcap_fields by blast
  moreover have "b \<in> y_badges ?t x \<and> (\<forall>r. badge_held ?t r x b \<longrightarrow> r = q)" if "(b, q, d) \<in> set (y_calls ?t x)" for q x b d
    using that held[of _ x b] s badge[of b] unfolding private_badges_def add_kcap_fields by blast
  ultimately show ?thesis unfolding private_badges_def by blast
qed

lemma private_mint:
  assumes s: "private_badges g s" and b: "b \<notin> y_badges s x" and R: "g_kind g x = Some Tool \<Longrightarrow> Grant \<notin> R"
  shows "private_badges g (add_kcap p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = Some b, k_line = []\<rparr> (use_kbadge x b s))"
proof -
  let ?c = "\<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = Some b, k_line = []\<rparr>" and ?u = "use_kbadge x b s"
  have u: "private_badges g ?u"
    by (rule private_less[OF s]) (auto simp: use_kbadge_def intro: shrinks_refl)
  have none: "\<not> badge_held s q x b" "(b, q, d) \<notin> set (y_calls s x)" for q d
    using s b unfolding private_badges_def by blast+
  have same: "badge_held ?u = badge_held s" "y_calls ?u = y_calls s" "b \<in> y_badges ?u x"
    by (simp_all add: badge_held_def use_kbadge_def fun_eq_iff)
  show ?thesis
    by (rule private_add[OF u]) (use R none same in simp_all)
qed

lemma private_tell: "private_badges g (tell P a s) = private_badges g s"
  by (simp add: private_badges_def badge_held_def tell_def)

lemma private_same:
  assumes "private_badges g s" "y_caps t = y_caps s" "y_badges t = y_badges s"
    and "\<And>x. set (y_calls t x) \<subseteq> set (y_calls s x)"
  shows "private_badges g t"
  by (rule private_less[OF assms(1) shrinks_refl[OF assms(2)] _ assms(4)]) (simp add: assms(3))

lemma private_without:
  assumes "private_badges g s" "weakened s k e"
  shows "private_badges g (settle g s (without k e s))"
  by (rule private_settle, rule private_less[OF assms(1) without_shrinks[OF assms(2)]]) simp_all

lemma private_raises: "private_badges g s \<Longrightarrow> private_badges g (fold (\<lambda>p. raise g p l) ps s)"
  by (induction ps arbitrary: s) (simp_all add: private_raise)

lemma private_sup_raw:
  assumes s: "private_badges g s" and R: "\<And>p x R b. r = SMint p x R b \<Longrightarrow> Grant \<notin> R"
  shows "private_badges g (sup_raw g r s)"
proof (cases r)
  case (SGrant p x R)
  let ?t = "grant_from g x p R s"
  let ?c = "\<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None, k_line = []\<rparr>"
  have t: "private_badges g ?t"
    unfolding grant_from_def using s private_less[OF s take_back_shrinks[of s g x p]] by simp
  moreover have "private_badges g (issue_kcap g p ?c ?t)" if "is_mem g x"
  proof -
    have "private_badges g (add_kcap p ?c ?t)" by (rule private_add[OF t]) (use that in \<open>auto simp: is_mem_def\<close>)
    then show ?thesis by (simp add: issue_kcap_def private_raise)
  qed
  ultimately show ?thesis unfolding SGrant sup_raw_grant using s t by simp
next
  case (SMint p x R b)
  have "private_badges g (use_kbadge x b s)"
    by (rule private_less[OF s]) (auto simp: use_kbadge_def intro: shrinks_refl)
  then show ?thesis unfolding SMint using s private_mint[OF s, of b x R p] R[OF SMint]
    by (simp add: mint_kcap_def private_raise)
next
  case (SDeclassify p x b)
  then show ?thesis using s private_mint[OF s, of b x "{Call}" p] by simp
next
  case (SNarrow k R)
  then show ?thesis using s by (auto split: option.split intro!: private_without[unfolded without_def] simp: kfewer_def)
next
  case (SRevoke k)
  then show ?thesis using s by (auto split: option.split intro!: private_without[unfolded without_def])
next
  case (STaint p l)
  then show ?thesis using private_raise[OF s] by simp
next
  case (SServe x)
  then show ?thesis using private_same[OF s] by simp
next
  case (SReply x)
  have "private_badges g (s\<lparr>y_recv := (y_recv s)(x := d), y_calls := (y_calls s)(x := [])\<rparr>)" for d
    by (rule private_same[OF s]) auto
  then show ?thesis unfolding SReply by (simp add: Let_def private_raises private_tell)
qed

lemma private_dom_raw:
  assumes s: "private_badges g s"
  shows "private_badges g (dom_raw g p a s)"
proof (cases a)
  case (DRead k)
  then show ?thesis using s by (auto simp: Let_def private_raise private_tell split: option.split)
next
  case (DWrite k d)
  have "private_badges g (s\<lparr>y_mem := m\<rparr>)" "private_badges g (s\<lparr>y_queue := q\<rparr>)" for m q
    by (rule private_same[OF s]; simp)+
  then show ?thesis unfolding DWrite using s by (auto simp: Let_def private_tell split: option.split)
next
  case (DCall k d hold)
  have put: "private_badges g (put x d s)" for x by (rule private_same[OF s]) (simp_all add: put_def)
  have "private_badges g (s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [(b, p, d)])\<rparr>)"
    if c: "y_caps s p k = Some c" "k_obj c = x" "k_badge c = Some b" for c x b
  proof -
    let ?t = "s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [(b, p, d)])\<rparr>"
    have held: "badge_held ?t = badge_held s" by (simp add: badge_held_def fun_eq_iff)
    have "badge_held s p x b" using c unfolding badge_held_def by blast
    then have "b \<in> y_badges s x \<and> (\<forall>q. badge_held s q x b \<longrightarrow> q = p)" using s unfolding private_badges_def by blast
    moreover have "(b', q, e) \<in> set (y_calls s y) \<or> b' = b \<and> q = p \<and> y = x"
      if "(b', q, e) \<in> set (y_calls ?t y)" for b' q e y
      using that by (auto split: if_split_asm)
    moreover have "y_badges ?t = y_badges s" "y_caps ?t = y_caps s" by simp_all
    ultimately show ?thesis using s unfolding private_badges_def held by metis
  qed
  then show ?thesis unfolding DCall using s put
    by (auto simp: Let_def private_raise private_tell split: option.split)
next
  case (DCopy k R)
  have "private_badges g (add_kcap p (derive (p, k) c R) s)" if c: "y_caps s p k = Some c" "R \<subseteq> k_rights c" for c
  proof (rule private_add[OF s])
    show "Grant \<notin> k_rights (derive (p, k) c R)" if "g_kind g (k_obj (derive (p, k) c R)) = Some Tool"
      using that c s unfolding private_badges_def derive_fields by blast
    fix b assume "k_badge (derive (p, k) c R) = Some b"
    then have "badge_held s p (k_obj c) b" using c(1) unfolding badge_held_def derive_fields by blast
    then show "b \<in> y_badges s (k_obj (derive (p, k) c R)) \<and>
        (\<forall>q. badge_held s q (k_obj (derive (p, k) c R)) b \<longrightarrow> q = p) \<and>
        (\<forall>q d. (b, q, d) \<in> set (y_calls s (k_obj (derive (p, k) c R))) \<longrightarrow> q = p)"
      using s unfolding private_badges_def derive_fields by blast
  qed
  then show ?thesis unfolding DCopy using s by (auto simp: private_tell split: option.split)
next
  case (DGive k via q)
  have "\<not> (Grant \<in> k_rights v \<and> g_kind g (k_obj v) = Some Tool)" if "y_caps s p via = Some v" for v
    using that s unfolding private_badges_def by blast
  then show ?thesis unfolding DGive using s by (auto simp: private_tell split: option.split)
qed (use s in simp)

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

lemma leave_idle:
  assumes "sys_ok g t" "y_caps t = y_caps s"
  shows "leave g s t = t"
proof -
  have "client g t = client g s" using assms(2) by (simp add: client_def fun_eq_iff)
  then have "strip g s t = t" by (simp add: strip_def unserved_def lost_server_def option.map_ident)
  then show ?thesis using settle_idle[OF assms(1)] by (simp add: leave_def)
qed

lemma private_leave: "private_badges g t \<Longrightarrow> private_badges g (leave g s t)"
  unfolding leave_def by (rule private_settle, erule private_less[OF _ strip_shrinks]) simp_all

lemma private_sup:
  "private_badges g s \<Longrightarrow> (\<And>p x R b. r = SMint p x R b \<Longrightarrow> Grant \<notin> R) \<Longrightarrow> private_badges g (sup_step g r s)"
  unfolding sup_step_def by (rule private_leave, rule private_sup_raw)

lemma private_dom: "private_badges g s \<Longrightarrow> private_badges g (dom_step g p a s)"
  unfolding dom_step_def by (rule private_leave, rule private_dom_raw)

lemma no_passing_sole:
  assumes "no_passing es" "private_badges g s"
  shows "sole_caller (yrun g prog (take n es) s)"
proof -
  have "no_passing es \<Longrightarrow> private_badges g s \<Longrightarrow> private_badges g (yrun g prog es s)" for es s
    unfolding yrun_def
  proof (induction es arbitrary: s)
    case (Cons e es)
    have "private_badges g (ystep g prog e s)"
      using Cons.prems private_sup[of g s] private_dom[of g s] by (cases e) (auto simp: no_passing_def)
    then show ?case using Cons.IH[of "ystep g prog e s"] Cons.prems(1) by (simp add: no_passing_def) blast
  qed simp
  moreover have "no_passing (take n es)" using assms(1) set_take_subset[of n es] unfolding no_passing_def by blast
  ultimately show ?thesis using private_sole assms(2) by blast
qed

section \<open>A badge does not outlive its buffer\<close>

text \<open>
  What the second stage of a step is for: a domain that has just lost a buffer can neither
  send to nor call the buffer's server.
\<close>

lemma strip_ends_access:
  assumes "client g s x p" "\<not> client g t x p" "g_server g x = Some S"
    and "y_caps (strip g s t) p k = Some c" "g_server g (k_obj c) = Some S"
    and "g_kind g (k_obj c) = Some Tool \<or> g_kind g (k_obj c) = Some Sanitiser"
  shows "k_rights c \<inter> {Write, Call} = {}"
proof -
  obtain d where d: "c = (if unserved g s t p d then d\<lparr>k_rights := k_rights d - {Write, Call}\<rparr> else d)"
    using assms(4) by (auto simp: strip_def)
  then have "k_obj c = k_obj d" by simp
  then have "unserved g s t p d" using assms unfolding unserved_def lost_server_def by auto
  then show ?thesis using d by auto
qed

lemma lost_buffer_ends_access:
  assumes "client g s x p" "\<not> client g (ystep g prog e s) x p" "g_server g x = Some S"
    and "y_caps (ystep g prog e s) p k = Some c" "g_server g (k_obj c) = Some S"
    and "g_kind g (k_obj c) = Some Tool \<or> g_kind g (k_obj c) = Some Sanitiser"
  shows "k_rights c \<inter> {Write, Call} = {}"
proof -
  have caps: "y_caps (leave g s t) = y_caps (strip g s t)" for t by (rule leave_parts)
  have "client g a = client g b" if "y_caps a = y_caps b" for a b using that by (simp add: client_def fun_eq_iff)
  then have client: "client g (leave g s t) = client g t" for t using caps strip_client by metis
  have "\<exists>t. ystep g prog e s = leave g s t" by (cases e) (auto simp: sup_step_def dom_step_def)
  then obtain t where "ystep g prog e s = leave g s t" by blast
  then show ?thesis using strip_ends_access[OF assms(1) _ assms(3) _ assms(5,6)] assms(2,4) caps client by simp
qed

end
