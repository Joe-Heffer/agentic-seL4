(*
 * Executable and relational operational semantics mirroring
 * sandbox/model/agentic_model/monitor.py.
 *
 * Covers the six monitor operations (grant, mint, narrow, revoke, taint,
 * declassify), six domain actions (read, write, call, send, copy, transfer),
 * and two tool-server actions (process, reply), plus well-formedness and
 * observation predicates. An action that monitor.py refuses gives None.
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
    m_pds       = [monitor_pd \<mapsto> \<lparr> p_name = monitor_pd, p_taint = {}, p_running = True \<rparr>],
    m_caps      = Map.empty,
    m_originals = Map.empty,
    m_next_id   = 1
  \<rparr>"

definition ensure_pd :: "pd_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "ensure_pd pn s = (
    case m_pds s pn of
      Some _ \<Rightarrow> s
    | None \<Rightarrow> s\<lparr> m_pds := (m_pds s)(pn \<mapsto> \<lparr> p_name = pn, p_taint = {}, p_running = True \<rparr>) \<rparr>)"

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
            c_holder = monitor_pd,
            c_obj    = oid,
            c_rights = all_rights,
            c_badge  = None,
            c_parent = None
          \<rparr>
      in Some (s1\<lparr>
           m_objects   := (m_objects s1)(oid \<mapsto> obj'),
           m_caps      := (m_caps s1)(cid \<mapsto> orig_cap),
           m_originals := (m_originals s1)(oid \<mapsto> cid),
           m_next_id   := Suc cid
         \<rparr>))"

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

definition badge_free :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> badge \<Rightarrow> bool" where
  "badge_free s oid b \<equiv>
    \<forall>c \<in> set (live_caps s). \<not> (c_obj c = oid \<and> c_badge c = Some b)"

definition delete_map_keys :: "cap_id list \<Rightarrow> (cap_id \<rightharpoonup> cap) \<Rightarrow> (cap_id \<rightharpoonup> cap)" where
  "delete_map_keys ids caps = fold (\<lambda>cid m. m(cid := None)) ids caps"

definition cleanup_one :: "cap \<Rightarrow> right set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "cleanup_one cap removed s = (
    let oid = c_obj cap; holder = c_holder cap in
    case m_objects s oid of
      None \<Rightarrow> s
    | Some obj \<Rightarrow>
        if o_kind obj = Buffer \<and> (Read \<in> removed \<or> Write \<in> removed) then
          let mapped1 = (if has_rw_cap s holder oid then o_mapped obj
                         else o_mapped obj - {holder});
              obj1 = (if mapped1 - server_set obj = {} \<and>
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
        victims = filter (\<lambda>c. c_id c \<noteq> cid \<and> descends_b (m_caps s) (c_id c) cid) (live_caps s);
        caps1 = (delete_map_keys (map c_id victims) (m_caps s))(cid \<mapsto> cap\<lparr> c_rights := rs \<rparr>);
        s1 = s\<lparr> m_caps := caps1 \<rparr>;
        s2 = fold (\<lambda>v st. cleanup_one v (c_rights v) st) victims s1
    in if removed = {} then s2 else cleanup_one (cap\<lparr> c_rights := rs \<rparr>) removed s2)"

definition new_cap ::
  "pd_id \<Rightarrow> obj_id \<Rightarrow> right set \<Rightarrow> badge option \<Rightarrow> cap_id \<Rightarrow> monitor_state \<Rightarrow> (cap_id \<times> monitor_state)"
where
  "new_cap holder oid rs b parent_id s = (
    let cid = m_next_id s;
        cap = \<lparr>
          c_id     = cid,
          c_holder = holder,
          c_obj    = oid,
          c_rights = rs,
          c_badge  = b,
          c_parent = Some parent_id
        \<rparr>
    in (cid, s\<lparr> m_caps := (m_caps s)(cid \<mapsto> cap), m_next_id := Suc cid \<rparr>))"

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

definition taint_cut_one :: "pd_id \<Rightarrow> label \<Rightarrow> cap_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "taint_cut_one pd new_taint cid st = (
    case m_caps st cid of
      None \<Rightarrow> st
    | Some c \<Rightarrow>
        if c_holder c = pd \<and> (Write \<in> c_rights c \<or> Call \<in> c_rights c) then
          case m_objects st (c_obj c) of
            None \<Rightarrow> st
          | Some obj \<Rightarrow>
              if \<not> admits obj new_taint then
                (let rest = c_rights c - {Write} in
                 if (o_kind obj = Buffer \<or> o_kind obj = Store) \<and> rest \<noteq> {}
                 then narrow_cap c rest st
                 else revoke_tree cid st)
              else st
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

section \<open>Actions and executable transition function\<close>

datatype ret_val =
    RetUnit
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

definition exec_action :: "action \<Rightarrow> monitor_state \<Rightarrow> (ret_val \<times> monitor_state) option" where
  "exec_action act s = (
    case act of
      OpGrant req holder oid rs \<Rightarrow>
        if req \<noteq> monitor_pd \<or> holder = monitor_pd \<or> rs = {} then None
        else (case (m_objects s oid, m_originals s oid) of
          (Some obj, Some orig) \<Rightarrow>
            if o_kind obj = Tool \<or> o_kind obj = Sanitiser \<or> Call \<in> rs then None
            else
              let s1 = ensure_pd holder s in
              (case m_pds s1 holder of
                Some pd \<Rightarrow>
                  if Write \<in> rs \<and> \<not> admits obj (p_taint pd) then None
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
              let s1 = ensure_pd holder s in
              (case m_pds s1 holder of
                Some pd \<Rightarrow>
                  if (Write \<in> rs \<or> Call \<in> rs) \<and> \<not> admits obj (p_taint pd) then None
                  else
                    let (cid, s2) = new_cap holder oid rs (Some b) orig s1
                    in Some (RetCap cid, s2)
              | None \<Rightarrow> None)
        | _ \<Rightarrow> None)

    | OpNarrow req cid rs \<Rightarrow>
        if req \<noteq> monitor_pd then None
        else (case m_caps s cid of
          Some cap \<Rightarrow>
            if c_holder cap = monitor_pd \<or> \<not> (rs \<subseteq> c_rights cap) then None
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
              let s1 = ensure_pd holder s;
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
                        in Some (RetStrOpt (Some (o_response obj)), s2)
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
            if c_holder cap \<noteq> holder \<or> c_holder via_cap \<noteq> holder \<or> Grant \<notin> c_rights via_cap then None
            else (case (m_objects s (c_obj via_cap), m_objects s (c_obj cap), m_pds s holder) of
              (Some via_obj, Some target_obj, Some hpd) \<Rightarrow>
                if o_kind via_obj \<noteq> Tool \<or> o_server via_obj \<noteq> Some to_pd \<or>
                   \<not> admits via_obj (p_taint hpd) then None
                else
                  let s1 = ensure_pd to_pd s in
                  (case m_pds s1 to_pd of
                    Some rpd \<Rightarrow>
                      if (Write \<in> c_rights cap \<or> Call \<in> c_rights cap) \<and>
                         \<not> admits target_obj (p_taint rpd) then None
                      else
                        let (new_cid, s2) = new_cap to_pd (c_obj cap) (c_rights cap) (c_badge cap) cid s1;
                            s3 = map_buffer_if_rw to_pd (c_obj cap) (c_rights cap) s2;
                            s4 = (if Read \<in> c_rights cap then do_taint to_pd (o_label target_obj) s3 else s3)
                        in Some (RetCap new_cid, s4)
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

section \<open>Relational transition system\<close>

definition step :: "monitor_state \<Rightarrow> action \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "step s a s' \<equiv> \<exists>v. exec_action a s = Some (v, s')"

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
      m_objects s (c_obj c) \<noteq> None \<and>
      m_pds s (c_holder c) \<noteq> None \<and>
      (c_holder c = monitor_pd \<longleftrightarrow> c_parent c = None) \<and>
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
        c_badge oc = None) \<and>
      (o_kind obj = Sanitiser \<longrightarrow> o_clearance obj = None) \<and>
      (\<forall>srv. o_server obj = Some srv \<longrightarrow> m_pds s srv \<noteq> None)) \<and>
    (\<forall>oid orig. m_originals s oid = Some orig \<longrightarrow> m_objects s oid \<noteq> None)"

section \<open>Observation predicates (matching Monitor.check)\<close>

definition check_no_caps :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> bool" where
  "check_no_caps s pd oid \<equiv>
    \<not> (\<exists>c \<in> set (live_caps s). c_holder c = pd \<and> c_obj c = oid)"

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
