(*
 * Executable and relational operational semantics mirroring
 * sandbox/model/agentic_model/monitor.py.
 *
 * Covers the six monitor operations (grant, mint, narrow, revoke, taint,
 * declassify), six domain actions (read, write, call, send, copy, transfer),
 * and two tool-server actions (process, reply), plus well-formedness and
 * observation predicates. An action that monitor.py refuses gives None, or
 * RetDenied if the refused request still changed the state.
 *
 * Stricter than monitor.py in one respect: the monitor is never the holder,
 * target or taint subject of an operation, and its originals are not narrowed.
 *)

theory Agentic_Semantics
  imports Agentic_Model
begin

section \<open>Initial state and object registration\<close>

definition init_state :: monitor_state where
  "init_state = \<lparr>
    m_objects   = Map.empty,
    m_pds       = [monitor_pd \<mapsto> \<lparr> p_name = monitor_pd, p_taint = {}, p_running = True, p_slots = 0 \<rparr>],
    m_caps      = Map.empty,
    m_originals = Map.empty,
    m_next_id   = 1
  \<rparr>"

definition ensure_pd :: "pd_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "ensure_pd pn s = (
    case m_pds s pn of
      Some _ \<Rightarrow> s
    | None \<Rightarrow> s\<lparr> m_pds := (m_pds s)(pn \<mapsto> \<lparr> p_name = pn, p_taint = {}, p_running = True, p_slots = 0 \<rparr>) \<rparr>)"

definition next_slot :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> nat" where
  "next_slot s pn = (case m_pds s pn of None \<Rightarrow> 1 | Some p \<Rightarrow> Suc (p_slots p))"

definition use_slot :: "pd_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "use_slot pn s = (
    case m_pds s pn of
      None \<Rightarrow> s
    | Some p \<Rightarrow> s\<lparr> m_pds := (m_pds s)(pn \<mapsto> p\<lparr> p_slots := Suc (p_slots p) \<rparr>) \<rparr>)"

definition add_object :: "obj_state \<Rightarrow> monitor_state \<Rightarrow> monitor_state option" where
  "add_object obj s = (
    let oid = o_name obj in
    if oid \<in> dom (m_objects s) then None
    else
      let clr = (
            if o_kind obj = Sanitiser then None
            else if o_external obj \<and> o_clearance obj = None then Some {}
            else o_clearance obj);
          mapped = (
            case o_server obj of
              Some srv \<Rightarrow> if o_kind obj = Buffer then {srv} else {}
            | None \<Rightarrow> {});
          obj' = obj\<lparr>
            o_clearance  := clr,
            o_mapped     := mapped,
            o_queue      := [],
            o_inflight   := [],
            o_received   := []
          \<rparr>;
          s1 = (case o_server obj of Some srv \<Rightarrow> ensure_pd srv s | None \<Rightarrow> s);
          cid = m_next_id s1;
          orig_cap = \<lparr>
            c_id     = cid,
            c_slot   = next_slot s1 monitor_pd,
            c_holder = monitor_pd,
            c_obj    = oid,
            c_rights = all_rights,
            c_issued = all_rights,
            c_badge  = None,
            c_parent = None
          \<rparr>
      in Some (use_slot monitor_pd (s1\<lparr>
           m_objects   := (m_objects s1)(oid \<mapsto> obj'),
           m_caps      := (m_caps s1)(cid \<mapsto> orig_cap),
           m_originals := (m_originals s1)(oid \<mapsto> cid),
           m_next_id   := Suc cid
         \<rparr>)))"

section \<open>Executable CDT traversal and clean-up helpers\<close>

fun descends_b :: "(cap_id \<rightharpoonup> cap) \<Rightarrow> cap_id \<Rightarrow> cap_id \<Rightarrow> bool" where
  "descends_b caps cid root = (
    case caps cid of
      None \<Rightarrow> False
    | Some c \<Rightarrow>
        if cid = root then True
        else case c_parent c of
          None \<Rightarrow> False
        | Some pid \<Rightarrow> if pid < cid then descends_b caps pid root else False)"

definition live_caps :: "monitor_state \<Rightarrow> cap list" where
  "live_caps s = List.map_filter (m_caps s) [0..<m_next_id s]"

definition has_rw_cap :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> bool" where
  "has_rw_cap s holder oid \<equiv>
    \<exists>c \<in> set (live_caps s).
      c_holder c = holder \<and> c_obj c = oid \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c)"

definition has_badge_right :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> badge \<Rightarrow> right \<Rightarrow> bool" where
  "has_badge_right s oid b r \<equiv>
    \<exists>c \<in> set (live_caps s).
      c_obj c = oid \<and> c_badge c = Some b \<and> r \<in> c_rights c"

text \<open>
  Badges are not reused. Whether an earlier request for a badge was refused, or its
  capability revoked, must not show when it is requested again.
\<close>

definition badge_free :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> badge \<Rightarrow> bool" where
  "badge_free s oid b = (case m_objects s oid of None \<Rightarrow> True | Some obj \<Rightarrow> b \<notin> o_badges obj)"

definition use_badge :: "obj_id \<Rightarrow> badge \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "use_badge oid b s = (
    case m_objects s oid of
      None \<Rightarrow> s
    | Some obj \<Rightarrow> s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj\<lparr> o_badges := insert b (o_badges obj) \<rparr>) \<rparr>)"

definition taint_of :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> label" where
  "taint_of s pn = (case m_pds s pn of None \<Rightarrow> {} | Some p \<Rightarrow> p_taint p)"

definition delete_map_keys :: "cap_id list \<Rightarrow> (cap_id \<rightharpoonup> cap) \<Rightarrow> (cap_id \<rightharpoonup> cap)" where
  "delete_map_keys ids caps = fold (\<lambda>cid m. m(cid := None)) ids caps"

text \<open>
  A buffer is wiped once its client has gone. If the client's taint is above the
  buffer's label, a wipe now would tell the server about it, and the wipe waits for
  the next grant.
\<close>

definition cleanup_one :: "cap \<Rightarrow> right set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "cleanup_one cap removed s = (
    let oid = c_obj cap; holder = c_holder cap in
    case m_objects s oid of
      None \<Rightarrow> s
    | Some obj \<Rightarrow>
        if o_kind obj = Buffer \<and> (Read \<in> removed \<or> Write \<in> removed) then
          let mapped1 = (if has_rw_cap s holder oid then o_mapped obj
                         else o_mapped obj - {holder});
              obj1 = (if holder \<notin> server_set obj \<and> mapped1 - server_set obj = {} \<and>
                         taint_of s holder \<subseteq> o_label obj \<and>
                         o_contents obj \<noteq> ''''
                      then obj\<lparr> o_mapped := mapped1, o_contents := '''' \<rparr>
                      else obj\<lparr> o_mapped := mapped1 \<rparr>)
          in s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj1) \<rparr>
        else if (o_kind obj = Tool \<or> o_kind obj = Sanitiser) \<and>
                (Write \<in> removed \<or> Call \<in> removed) then
          (case c_badge cap of
             None \<Rightarrow> s
           | Some b \<Rightarrow>
               let q1 = (if Write \<in> removed \<and> \<not> has_badge_right s oid b Write
                         then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_queue obj)
                         else o_queue obj);
                   i1 = (if Call \<in> removed \<and> \<not> has_badge_right s oid b Call
                         then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_inflight obj)
                         else o_inflight obj);
                   obj1 = obj\<lparr> o_queue := q1, o_inflight := i1 \<rparr>
               in s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj1) \<rparr>)
        else s)"

definition delete_caps :: "cap list \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "delete_caps victims s = (
    let s1 = s\<lparr> m_caps := delete_map_keys (map c_id victims) (m_caps s) \<rparr>
    in fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims s1)"

definition revoke_tree :: "cap_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "revoke_tree root_id s = (
    let victims = filter (\<lambda>c. descends_b (m_caps s) (c_id c) root_id) (live_caps s)
    in delete_caps victims s)"

definition narrow_cap :: "cap \<Rightarrow> right set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "narrow_cap cap rs s = (
    let cid = c_id cap;
        removed = c_rights cap - rs;
        cap' = cap\<lparr> c_rights := c_rights cap \<inter> rs, c_issued := rs \<rparr>;
        victims = filter (\<lambda>c. c_id c \<noteq> cid \<and> descends_b (m_caps s) (c_id c) cid) (live_caps s);
        s1 = s\<lparr> m_caps := (delete_map_keys (map c_id victims) (m_caps s))(cid \<mapsto> cap') \<rparr>;
        s2 = fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims s1
    in if removed = {} then s2 else cleanup_one cap' removed s2)"

definition new_cap ::
  "pd_id \<Rightarrow> obj_id \<Rightarrow> right set \<Rightarrow> badge option \<Rightarrow> cap_id \<Rightarrow> monitor_state \<Rightarrow> (cap_id \<times> monitor_state)"
where
  "new_cap holder oid rs b parent_id s = (
    let cid = m_next_id s;
        cap = \<lparr>
          c_id     = cid,
          c_slot   = next_slot s holder,
          c_holder = holder,
          c_obj    = oid,
          c_rights = rs,
          c_issued = rs,
          c_badge  = b,
          c_parent = Some parent_id
        \<rparr>
    in (cid, use_slot holder (s\<lparr> m_caps := (m_caps s)(cid \<mapsto> cap), m_next_id := Suc cid \<rparr>)))"

definition map_buffer_if_rw :: "pd_id \<Rightarrow> obj_id \<Rightarrow> right set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "map_buffer_if_rw holder oid rs s = (
    if Read \<in> rs \<or> Write \<in> rs then
      case m_objects s oid of
        Some obj \<Rightarrow>
          if o_kind obj = Buffer then
            s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj\<lparr> o_mapped := insert holder (o_mapped obj) \<rparr>) \<rparr>
          else s
      | None \<Rightarrow> s
    else s)"

text \<open>
  A cut-off changes only the tainted domain's own capability. Copies that others
  hold stay, since losing one would tell them that this domain was tainted.
\<close>

definition cut_cap :: "cap \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "cut_cap c s = (
    let c' = c\<lparr> c_rights := c_rights c - {Write, Call} \<rparr>
    in cleanup_one c' (c_rights c \<inter> {Write, Call}) (s\<lparr> m_caps := (m_caps s)(c_id c \<mapsto> c') \<rparr>))"

definition taint_cut_one :: "pd_id \<Rightarrow> label \<Rightarrow> cap_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "taint_cut_one pd new_taint cid st = (
    case m_caps st cid of
      None \<Rightarrow> st
    | Some c \<Rightarrow>
        if c_holder c = pd \<and> (Write \<in> c_rights c \<or> Call \<in> c_rights c) then
          case m_objects st (c_obj c) of
            None \<Rightarrow> st
          | Some obj \<Rightarrow> if admits obj new_taint then st else cut_cap c st
        else st)"

definition do_taint :: "pd_id \<Rightarrow> label \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "do_taint pd lbls s = (
    if pd = monitor_pd then s
    else
      let s1 = ensure_pd pd s in
      case m_pds s1 pd of
        None \<Rightarrow> s1
      | Some p \<Rightarrow>
          if lbls \<subseteq> p_taint p then s1
          else
            let new_taint = p_taint p \<union> lbls;
                s2 = s1\<lparr> m_pds := (m_pds s1)(pd \<mapsto> p\<lparr> p_taint := new_taint \<rparr>) \<rparr>
            in fold (taint_cut_one pd new_taint) [0..<m_next_id s2] s2)"

text \<open>
  A buffer has one client besides its server. A grant takes it back from the client
  before, and wipes it. This runs for every grant, since skipping it would show who
  held the buffer.
\<close>

definition change_client :: "obj_id \<Rightarrow> pd_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "change_client oid holder s = (
    case m_objects s oid of
      None \<Rightarrow> s
    | Some obj \<Rightarrow>
        let keep = insert holder (server_set obj);
            lose = (\<lambda>c. if c_obj c = oid \<and> c_holder c \<notin> insert monitor_pd keep
                        then c\<lparr> c_rights := {} \<rparr> else c)
        in s\<lparr> m_caps := (\<lambda>cid. map_option lose (m_caps s cid)),
              m_objects := (m_objects s)(oid \<mapsto>
                obj\<lparr> o_mapped := o_mapped obj \<inter> keep, o_contents := '''' \<rparr>) \<rparr>)"

text \<open>Only a grant gives a buffer to a new client. A transfer cannot.\<close>

definition buffer_open_to :: "obj_state \<Rightarrow> pd_id \<Rightarrow> right set \<Rightarrow> bool" where
  "buffer_open_to obj holder rs \<equiv>
    o_kind obj = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<longrightarrow> holder \<in> server_set obj \<union> o_mapped obj"

section \<open>Actions and executable transition function\<close>

text \<open>RetCap and the actions name a capability by c_id. A domain sees c_slot in its place.\<close>

datatype ret_val =
    RetUnit
  | RetDenied
  | RetCap cap_id
  | RetStr string
  | RetStrOpt "string option"
  | RetLabel label
  | RetNat nat

datatype action =
  (* 6 monitor operations *)
    OpGrant      pd_id pd_id obj_id "right set"
  | OpMint       pd_id pd_id obj_id "right set" badge
  | OpNarrow     pd_id cap_id "right set"
  | OpRevoke     pd_id cap_id
  | OpTaint      pd_id pd_id label
  | OpDeclassify pd_id pd_id obj_id badge
  (* 6 protection-domain actions *)
  | ActRead      pd_id cap_id
  | ActWrite     pd_id cap_id string
  | ActCall      pd_id cap_id string bool
  | ActSend      pd_id cap_id string
  | ActCopy      pd_id cap_id "right set option"
  | ActTransfer  pd_id cap_id cap_id pd_id
  (* 2 tool-server actions *)
  | SrvProcess   obj_id
  | SrvReply     obj_id

text \<open>What the request itself does. The clean-up below follows every request.\<close>

definition exec_raw :: "action \<Rightarrow> monitor_state \<Rightarrow> (ret_val \<times> monitor_state) option" where
  "exec_raw act s = (
    case act of
      OpGrant req holder oid rs \<Rightarrow>
        if req \<noteq> monitor_pd \<or> holder = monitor_pd \<or> rs = {} then None
        else (case (m_objects s oid, m_originals s oid) of
          (Some obj, Some orig) \<Rightarrow>
            if o_kind obj = Tool \<or> o_kind obj = Sanitiser \<or> Call \<in> rs then None
            else
              let s0 = ensure_pd holder s;
                  s1 = (if o_kind obj = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> holder \<notin> server_set obj
                        then change_client oid holder s0 else s0) in
              (case m_pds s1 holder of
                Some pd \<Rightarrow>
                  if Write \<in> rs \<and> \<not> admits obj (p_taint pd) then Some (RetDenied, s1)
                  else
                    let (cid, s2) = new_cap holder oid rs None orig s1;
                        s3 = map_buffer_if_rw holder oid rs s2;
                        s4 = (if Read \<in> rs then do_taint holder (o_label obj) s3 else s3)
                    in Some (RetCap cid, s4)
              | None \<Rightarrow> None)
        | _ \<Rightarrow> None)

    | OpMint req holder oid rs b \<Rightarrow>
        if req \<noteq> monitor_pd \<or> holder = monitor_pd \<or> rs = {} \<or> b = 0 then None
        else (case (m_objects s oid, m_originals s oid) of
          (Some obj, Some orig) \<Rightarrow>
            if o_kind obj \<noteq> Tool \<or> \<not> badge_free s oid b then None
            else
              let s1 = use_badge oid b (ensure_pd holder s) in
              (case m_pds s1 holder of
                Some pd \<Rightarrow>
                  if (Write \<in> rs \<or> Call \<in> rs) \<and> \<not> admits obj (p_taint pd) then Some (RetDenied, s1)
                  else
                    let (cid, s2) = new_cap holder oid rs (Some b) orig s1;
                        s3 = (if Call \<in> rs then do_taint holder (o_label obj) s2 else s2)
                    in Some (RetCap cid, s3)
              | None \<Rightarrow> None)
        | _ \<Rightarrow> None)

    | OpNarrow req cid rs \<Rightarrow>
        if req \<noteq> monitor_pd then None
        else (case m_caps s cid of
          Some cap \<Rightarrow>
            if c_holder cap = monitor_pd \<or> \<not> (rs \<subseteq> c_issued cap) then None
            else Some (RetCap cid, narrow_cap cap rs s)
        | None \<Rightarrow> None)

    | OpRevoke req cid \<Rightarrow>
        if req \<noteq> monitor_pd then None
        else (case m_caps s cid of
          Some cap \<Rightarrow>
            if c_holder cap = monitor_pd then None
            else Some (RetUnit, revoke_tree cid s)
        | None \<Rightarrow> None)

    | OpTaint req holder lbls \<Rightarrow>
        if req \<noteq> monitor_pd \<or> holder = monitor_pd then None
        else
          let s1 = do_taint holder lbls s in
          (case m_pds s1 holder of
            Some pd \<Rightarrow> Some (RetLabel (p_taint pd), s1)
          | None \<Rightarrow> None)

    | OpDeclassify req holder oid b \<Rightarrow>
        if req \<noteq> monitor_pd \<or> holder = monitor_pd \<or> b = 0 then None
        else (case (m_objects s oid, m_originals s oid) of
          (Some obj, Some orig) \<Rightarrow>
            if o_kind obj \<noteq> Sanitiser \<or> \<not> badge_free s oid b then None
            else
              let s1 = use_badge oid b (ensure_pd holder s);
                  (cid, s2) = new_cap holder oid {Call} (Some b) orig s1
              in Some (RetCap cid, s2)
        | _ \<Rightarrow> None)

    | ActRead holder cid \<Rightarrow>
        (case m_caps s cid of
          Some cap \<Rightarrow>
            if c_holder cap \<noteq> holder \<or> Read \<notin> c_rights cap then None
            else (case m_objects s (c_obj cap) of
              Some obj \<Rightarrow>
                if o_kind obj \<noteq> Buffer \<and> o_kind obj \<noteq> Store then None
                else Some (RetStr (o_contents obj), do_taint holder (o_label obj) s)
            | None \<Rightarrow> None)
        | None \<Rightarrow> None)

    | ActWrite holder cid dat \<Rightarrow>
        (case m_caps s cid of
          Some cap \<Rightarrow>
            if c_holder cap \<noteq> holder \<or> Write \<notin> c_rights cap then None
            else (case (m_objects s (c_obj cap), m_pds s holder) of
              (Some obj, Some pd) \<Rightarrow>
                if (o_kind obj \<noteq> Buffer \<and> o_kind obj \<noteq> Store) \<or> \<not> admits obj (p_taint pd) then None
                else
                  let obj' = obj\<lparr> o_contents := dat \<rparr>
                  in Some (RetUnit, s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj') \<rparr>)
            | _ \<Rightarrow> None)
        | None \<Rightarrow> None)

    | ActCall holder cid dat hold \<Rightarrow>
        (case m_caps s cid of
          Some cap \<Rightarrow>
            if c_holder cap \<noteq> holder \<or> Call \<notin> c_rights cap then None
            else (case m_objects s (c_obj cap) of
              Some obj \<Rightarrow>
                if o_kind obj = Sanitiser then
                  if \<not> o_filter obj dat then None
                  else (case o_sink obj of
                    Some sink_id \<Rightarrow>
                      (case m_objects s sink_id of
                        Some sink_obj \<Rightarrow>
                          let sink' = sink_obj\<lparr> o_received := o_received sink_obj @ [dat] \<rparr>
                          in Some (RetStrOpt (Some ''delivered''),
                                   s\<lparr> m_objects := (m_objects s)(sink_id \<mapsto> sink') \<rparr>)
                      | None \<Rightarrow> None)
                  | None \<Rightarrow> None)
                else if o_kind obj = Tool then
                  (case (m_pds s holder, c_badge cap) of
                    (Some pd, Some b) \<Rightarrow>
                      if \<not> admits obj (p_taint pd) then None
                      else if hold then
                        let obj' = obj\<lparr> o_inflight := o_inflight obj @ [(b, holder, dat)] \<rparr>
                        in Some (RetStrOpt None,
                                 s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj') \<rparr>)
                      else
                        let obj' = obj\<lparr> o_received := o_received obj @ [dat] \<rparr>;
                            s1 = s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj') \<rparr>;
                            s2 = do_taint holder (o_label obj) s1
                        in Some (RetStrOpt (Some (o_answer obj (o_response obj) (o_received obj'))), s2)
                  | _ \<Rightarrow> None)
                else None
            | None \<Rightarrow> None)
        | None \<Rightarrow> None)

    | ActSend holder cid dat \<Rightarrow>
        (case m_caps s cid of
          Some cap \<Rightarrow>
            if c_holder cap \<noteq> holder \<or> Write \<notin> c_rights cap then None
            else (case (m_objects s (c_obj cap), m_pds s holder, c_badge cap) of
              (Some obj, Some pd, Some b) \<Rightarrow>
                if o_kind obj \<noteq> Tool \<or> \<not> admits obj (p_taint pd) then None
                else
                  let obj' = obj\<lparr> o_queue := o_queue obj @ [(b, holder, dat)] \<rparr>
                  in Some (RetUnit, s\<lparr> m_objects := (m_objects s)(c_obj cap \<mapsto> obj') \<rparr>)
            | _ \<Rightarrow> None)
        | None \<Rightarrow> None)

    | ActCopy holder cid opt_rs \<Rightarrow>
        if holder = monitor_pd then None
        else (case m_caps s cid of
          Some cap \<Rightarrow>
            if c_holder cap \<noteq> holder then None
            else
              let rs = (case opt_rs of None \<Rightarrow> c_rights cap | Some r \<Rightarrow> r) in
              if rs = {} \<or> \<not> (rs \<subseteq> c_rights cap) then None
              else
                let (new_cid, s1) = new_cap holder (c_obj cap) rs (c_badge cap) cid s
                in Some (RetCap new_cid, s1)
        | None \<Rightarrow> None)

    | ActTransfer holder cid via_id to_pd \<Rightarrow>
        if holder = monitor_pd \<or> to_pd = monitor_pd then None
        else (case (m_caps s cid, m_caps s via_id) of
          (Some cap, Some via_cap) \<Rightarrow>
            if c_holder cap \<noteq> holder \<or> c_holder via_cap \<noteq> holder \<or>
               Grant \<notin> c_rights via_cap \<or> c_rights cap = {} then None
            else (case (m_objects s (c_obj via_cap), m_objects s (c_obj cap), m_pds s holder) of
              (Some via_obj, Some target_obj, Some hpd) \<Rightarrow>
                if o_kind via_obj \<noteq> Tool \<or> o_server via_obj \<noteq> Some to_pd \<or>
                   \<not> admits via_obj (p_taint hpd) then None
                else
                  let s1 = ensure_pd to_pd s in
                  (case m_pds s1 to_pd of
                    Some rpd \<Rightarrow>
                      \<comment> \<open>Refusals that depend on the recipient are hidden from the sender.\<close>
                      if \<not> p_taint hpd \<subseteq> p_taint rpd \<or>
                         ((Write \<in> c_rights cap \<or> Call \<in> c_rights cap) \<and>
                          \<not> admits target_obj (p_taint rpd)) \<or>
                         \<not> buffer_open_to target_obj to_pd (c_rights cap) then Some (RetUnit, s1)
                      else
                        let (new_cid, s2) = new_cap to_pd (c_obj cap) (c_rights cap) (c_badge cap) cid s1;
                            s3 = map_buffer_if_rw to_pd (c_obj cap) (c_rights cap) s2;
                            s4 = (if Read \<in> c_rights cap then do_taint to_pd (o_label target_obj) s3 else s3)
                        in Some (RetUnit, s4)
                  | None \<Rightarrow> None)
            | _ \<Rightarrow> None)
        | _ \<Rightarrow> None)

    | SrvProcess oid \<Rightarrow>
        (case m_objects s oid of
          Some obj \<Rightarrow>
            let q = o_queue obj;
                obj' = obj\<lparr> o_received := o_received obj @ map (\<lambda>(_, _, d). d) q, o_queue := [] \<rparr>
            in Some (RetNat (length q), s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj') \<rparr>)
        | None \<Rightarrow> None)

    | SrvReply oid \<Rightarrow>
        (case m_objects s oid of
          Some obj \<Rightarrow>
            let infl = o_inflight obj;
                obj' = obj\<lparr> o_received := o_received obj @ map (\<lambda>(_, _, d). d) infl, o_inflight := [] \<rparr>;
                s1 = s\<lparr> m_objects := (m_objects s)(oid \<mapsto> obj') \<rparr>;
                s2 = fold (\<lambda>(_, caller, _) st.
                            if m_pds st caller \<noteq> None then do_taint caller (o_label obj) st else st)
                          infl s1
            in Some (RetNat (length infl), s2)
        | None \<Rightarrow> None))"

text \<open>
  A tool server finds a client's buffer from the badge of the request. A badge that
  outlives its buffer would therefore reach whoever has the buffer next. A domain that
  loses a buffer also loses Write and Call on every endpoint of the buffer's server,
  because the monitor does not know which badge goes with which buffer. Copies that
  others hold stay.
\<close>

definition lost_buffer :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> pd_id \<Rightarrow> pd_id \<Rightarrow> bool" where
  "lost_buffer s t pd srv \<equiv>
    pd \<noteq> monitor_pd \<and> pd \<noteq> srv \<and>
    (\<exists>c \<in> set (live_caps s).
      c_holder c = pd \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c) \<and> \<not> has_rw_cap t pd (c_obj c) \<and>
      (case m_objects s (c_obj c) of
         None \<Rightarrow> False
       | Some obj \<Rightarrow> o_kind obj = Buffer \<and> o_server obj = Some srv))"

definition cut_off :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> cap \<Rightarrow> bool" where
  "cut_off s t c \<equiv>
    case m_objects t (c_obj c) of
      None \<Rightarrow> False
    | Some obj \<Rightarrow> (o_kind obj = Tool \<or> o_kind obj = Sanitiser) \<and>
        (case o_server obj of None \<Rightarrow> False | Some srv \<Rightarrow> lost_buffer s t (c_holder c) srv)"

definition map_caps :: "(cap \<Rightarrow> cap) \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "map_caps f t = t\<lparr> m_caps := (\<lambda>cid. map_option f (m_caps t cid)) \<rparr>"

text \<open>
  The exported code works out every capability once. With the definition it would do so
  again at every lookup, and each step of a scenario would multiply the time.
\<close>

lemma map_caps_code [code]:
  "map_caps f t = (
    let tab = map (\<lambda>cid. map_option f (m_caps t cid)) [0..<m_next_id t]
    in t\<lparr> m_caps := (\<lambda>cid. if cid < m_next_id t then tab ! cid else map_option f (m_caps t cid)) \<rparr>)"
  unfolding map_caps_def Let_def by (rule arg_cong[where f = "\<lambda>g. t\<lparr> m_caps := g \<rparr>"]) auto

definition leave_servers :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "leave_servers s t = (
    let cut = (\<lambda>c. if cut_off s t c then c\<lparr> c_rights := c_rights c - {Write, Call} \<rparr> else c)
    in fold (\<lambda>c st. cleanup_one c (c_rights c \<inter> {Write, Call}) st) (filter (cut_off s t) (live_caps t))
         (map_caps cut t))"

definition exec_action :: "action \<Rightarrow> monitor_state \<Rightarrow> (ret_val \<times> monitor_state) option" where
  "exec_action act s = map_option (\<lambda>(v, t). (v, leave_servers s t)) (exec_raw act s)"

section \<open>Relational transition system\<close>

definition raw_step :: "monitor_state \<Rightarrow> action \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "raw_step s a s' \<equiv> \<exists>v. exec_raw a s = Some (v, s')"

definition step :: "monitor_state \<Rightarrow> action \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "step s a s' \<equiv> \<exists>v. exec_action a s = Some (v, s')"

lemma step_raw: "step s a s' \<longleftrightarrow> (\<exists>t. raw_step s a t \<and> s' = leave_servers s t)"
  by (auto simp: step_def raw_step_def exec_action_def)

abbreviation steps :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "steps \<equiv> (\<lambda>s s'. \<exists>a. step s a s')\<^sup>*\<^sup>*"

section \<open>Well-formedness predicate\<close>

definition wf_state :: "monitor_state \<Rightarrow> bool" where
  "wf_state s \<equiv>
    m_pds s monitor_pd \<noteq> None \<and>
    (\<forall>pn p. m_pds s pn = Some p \<longrightarrow> p_name p = pn \<and> p_running p) \<and>
    1 \<le> m_next_id s \<and>
    (\<forall>cid c. m_caps s cid = Some c \<longrightarrow>
      c_id c = cid \<and>
      cid < m_next_id s \<and>
      (\<exists>obj. m_objects s (c_obj c) = Some obj \<and> set_option (c_badge c) \<subseteq> o_badges obj) \<and>
      m_pds s (c_holder c) \<noteq> None \<and>
      (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
      c_slot c < next_slot s (c_holder c) \<and>
      (\<forall>cid' c'. m_caps s cid' = Some c' \<and> c_holder c' = c_holder c \<and> c_slot c' = c_slot c \<longrightarrow>
        cid' = cid) \<and>
      (\<forall>pid. c_parent c = Some pid \<longrightarrow>
        pid < cid \<and>
        (\<exists>p. m_caps s pid = Some p \<and> c_obj p = c_obj c \<and>
             (c_holder p \<noteq> monitor_pd \<longrightarrow> c_badge c = c_badge p)))) \<and>
    (\<forall>oid obj. m_objects s oid = Some obj \<longrightarrow>
      o_name obj = oid \<and>
      (\<exists>orig oc.
        m_originals s oid = Some orig \<and>
        m_caps s orig = Some oc \<and>
        c_holder oc = monitor_pd \<and>
        c_obj oc = oid \<and>
        c_parent oc = None \<and>
        c_rights oc = all_rights \<and>
        c_issued oc = all_rights \<and>
        c_badge oc = None) \<and>
      (o_kind obj = Sanitiser \<longrightarrow> o_clearance obj = None) \<and>
      (\<forall>srv. o_server obj = Some srv \<longrightarrow> m_pds s srv \<noteq> None)) \<and>
    (\<forall>oid orig. m_originals s oid = Some orig \<longrightarrow> m_objects s oid \<noteq> None)"

section \<open>Observation predicates (matching Monitor.check)\<close>

definition check_no_caps :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> bool" where
  "check_no_caps s pd oid \<equiv>
    \<not> (\<exists>c \<in> set (live_caps s). c_holder c = pd \<and> c_obj c = oid \<and> c_rights c \<noteq> {})"

definition check_unmapped :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> bool" where
  "check_unmapped s pd oid \<equiv>
    case m_objects s oid of
      Some obj \<Rightarrow> pd \<notin> o_mapped obj
    | None \<Rightarrow> False"

definition check_zeroed :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> bool" where
  "check_zeroed s oid \<equiv>
    case m_objects s oid of
      Some obj \<Rightarrow> o_contents obj = ''''
    | None \<Rightarrow> False"

definition check_queue_clear :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> bool" where
  "check_queue_clear s pd oid \<equiv>
    case m_objects s oid of
      Some obj \<Rightarrow> \<not> (\<exists>(_, sender, _) \<in> set (o_queue obj). sender = pd)
    | None \<Rightarrow> False"

definition check_no_inflight :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> bool" where
  "check_no_inflight s pd oid \<equiv>
    case m_objects s oid of
      Some obj \<Rightarrow> \<not> (\<exists>(_, caller, _) \<in> set (o_inflight obj). caller = pd)
    | None \<Rightarrow> False"

definition check_running :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> bool" where
  "check_running s pd \<equiv>
    case m_pds s pd of
      Some p \<Rightarrow> p_running p
    | None \<Rightarrow> False"

definition check_tainted :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> label \<Rightarrow> bool" where
  "check_tainted s pd lbls \<equiv>
    case m_pds s pd of
      Some p \<Rightarrow> lbls \<subseteq> p_taint p
    | None \<Rightarrow> False"

end
