(*
 * SML code export of the executable monitor semantics for cross-checking
 * against evaluation/scenarios/ and sandbox/model/agentic_model/monitor.py.
 *
 * Uses only HOL/Main (no extra session dependencies) with list- and
 * nat-based helpers for clean SML interoperability.
 *)

theory Agentic_Export
  imports Agentic_Semantics
begin

definition str_of_nats :: "nat list \<Rightarrow> string" where
  "str_of_nats = map char_of"

definition nats_of_str :: "string \<Rightarrow> nat list" where
  "nats_of_str = map of_char"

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

text \<open>
  The capability a transfer delivered, which RetUnit hides from the sender.
\<close>

definition delivered_cap :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> cap_id option" where
  "delivered_cap s s' = (if m_next_id s < m_next_id s' then Some (m_next_id s) else None)"

export_code
  delivered_cap
  init_state add_object ensure_pd exec_action
  str_of_nats nats_of_str nat_zero nat_suc nat_unfold
  mk_obj mk_action_grant mk_action_mint mk_action_narrow mk_action_taint mk_action_copy
  check_no_caps check_unmapped check_zeroed check_queue_clear
  check_no_inflight check_running check_tainted_list
  get_external_received
  Buffer Store Tool Sanitiser
  Read Write Call Grant
  OpRevoke OpDeclassify
  ActRead ActWrite ActCall ActSend ActTransfer
  SrvProcess SrvReply
  RetUnit RetDenied RetCap RetStr RetStrOpt RetLabel RetNat
  monitor_pd
  in SML module_name Agentic_Monitor file_prefix "agentic_monitor"

end
