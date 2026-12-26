(*
 * SML export of the executable monitor semantics, for comparison with
 * sandbox/model/agentic_model/monitor.py by proofs/crosscheck_scenarios.py.
 *
 * The definitions here only build inputs and read results. Nothing is proved
 * about them, and no other theory uses them.
 *)

theory Agentic_Export
  imports Agentic_Semantics
begin

definition nat_zero :: nat where
  "nat_zero = 0"

definition nat_suc :: "nat \<Rightarrow> nat" where
  "nat_suc = Suc"

fun nat_unfold :: "nat \<Rightarrow> nat option" where
  "nat_unfold 0 = None"
| "nat_unfold (Suc n) = Some n"

definition mk_obj ::
  "string \<Rightarrow> obj_kind \<Rightarrow> string list \<Rightarrow> string list option \<Rightarrow> bool \<Rightarrow>
   string \<Rightarrow> string \<Rightarrow> string option \<Rightarrow> string option \<Rightarrow> (string \<Rightarrow> bool) \<Rightarrow>
   obj_state"
where
  "mk_obj nm k lbl clr ext cnt resp srv snk flt = \<lparr>
    o_name = nm,
    o_kind = k,
    o_label = set lbl,
    o_clearance = map_option set clr,
    o_external = ext,
    o_contents = cnt,
    o_response = resp,
    o_answer = (\<lambda>r _. r),
    o_server = srv,
    o_sink = snk,
    o_filter = flt,
    o_mapped = {},
    o_badges = {},
    o_queue = [],
    o_inflight = [],
    o_received = []
  \<rparr>"

definition mk_action_grant :: "string \<Rightarrow> string \<Rightarrow> string \<Rightarrow> right list \<Rightarrow> action" where
  "mk_action_grant req h oid rs = OpGrant req h oid (set rs)"

definition mk_action_mint :: "string \<Rightarrow> string \<Rightarrow> string \<Rightarrow> right list \<Rightarrow> nat \<Rightarrow> action" where
  "mk_action_mint req h oid rs b = OpMint req h oid (set rs) b"

definition mk_action_narrow :: "string \<Rightarrow> nat \<Rightarrow> right list \<Rightarrow> action" where
  "mk_action_narrow req cid rs = OpNarrow req cid (set rs)"

definition mk_action_taint :: "string \<Rightarrow> string \<Rightarrow> string list \<Rightarrow> action" where
  "mk_action_taint req h lbls = OpTaint req h (set lbls)"

definition mk_action_copy :: "string \<Rightarrow> nat \<Rightarrow> right list option \<Rightarrow> action" where
  "mk_action_copy req cid opt_rs = ActCopy req cid (map_option set opt_rs)"

definition check_tainted_list :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> string list \<Rightarrow> bool" where
  "check_tainted_list s pd lbls = check_tainted s pd (set lbls)"

definition get_external_received :: "monitor_state \<Rightarrow> string list \<Rightarrow> (string \<times> string list) list" where
  "get_external_received s oids =
    List.map_filter (\<lambda>oid.
      case m_objects s oid of
        Some obj \<Rightarrow> if o_external obj then Some (oid, o_received obj) else None
      | None \<Rightarrow> None) oids"

section \<open>Reading the state\<close>

text \<open>
  The reference model names a capability by its holder and slot, so these functions
  do too. A transfer returns nothing to its sender. created_cap finds what the
  recipient was given.
\<close>

definition cap_name :: "monitor_state \<Rightarrow> cap_id \<Rightarrow> (pd_id \<times> nat) option" where
  "cap_name s cid = map_option (\<lambda>c. (c_holder c, c_slot c)) (m_caps s cid)"

definition created_cap :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> cap_id option" where
  "created_cap s s' = (if m_next_id s < m_next_id s' then Some (m_next_id s) else None)"

definition obs_domain :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> (label \<times> bool \<times> nat) option" where
  "obs_domain s pn = map_option (\<lambda>p. (p_taint p, p_running p, p_slots p)) (m_pds s pn)"

definition obs_object ::
  "monitor_state \<Rightarrow> obj_id \<Rightarrow>
   (label \<times> clearance \<times> string \<times> pd_id set \<times> badge set \<times>
    (badge \<times> pd_id \<times> string) list \<times> (badge \<times> pd_id \<times> string) list \<times> string list) option"
where
  "obs_object s oid = map_option (\<lambda>obj.
    (o_label obj, o_clearance obj, o_contents obj, o_mapped obj, o_badges obj,
     o_queue obj, o_inflight obj, o_received obj)) (m_objects s oid)"

definition obs_caps ::
  "monitor_state \<Rightarrow>
   ((pd_id \<times> nat) option \<times> obj_id \<times> right set \<times> right set \<times> badge option \<times>
    (pd_id \<times> nat) option) list"
where
  "obs_caps s = map (\<lambda>c.
    (cap_name s (c_id c), c_obj c, c_rights c, c_issued c, c_badge c,
     Option.bind (c_parent c) (cap_name s))) (live_caps s)"

export_code
  init_state add_object ensure_pd exec_action
  nat_zero nat_suc nat_unfold String.Char
  mk_obj mk_action_grant mk_action_mint mk_action_narrow mk_action_taint mk_action_copy
  check_no_caps check_unmapped check_zeroed check_queue_clear
  check_no_inflight check_running check_tainted_list
  get_external_received
  cap_name created_cap obs_domain obs_object obs_caps
  List.set List.coset
  Buffer Store Tool Sanitiser
  Read Write Call Grant
  OpRevoke OpDeclassify
  ActRead ActWrite ActCall ActSend ActTransfer
  SrvProcess SrvReply
  RetUnit RetDenied RetCap RetStr RetStrOpt RetLabel RetNat
  monitor_pd
  in SML module_name Agentic_Monitor file_prefix "agentic_monitor"

end
