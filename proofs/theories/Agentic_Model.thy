(*
 * Abstract state model mirroring sandbox/model/agentic_model/monitor.py.
 * Session Agentic_seL4 is checked with Isabelle2025-2 (quick_and_dirty=false)
 * via scripts/isabelle.sh and .github/workflows/isabelle.yml.
 *)

theory Agentic_Model
  imports Main
begin

section \<open>Abstract types\<close>

datatype right = Read | Write | Call | Grant

definition all_rights :: "right set" where
  "all_rights = {Read, Write, Call, Grant}"

lemma all_rights_UNIV [simp]: "all_rights = UNIV"
proof (intro set_eqI iffI)
  fix r :: right
  show "r \<in> all_rights \<Longrightarrow> r \<in> UNIV" by simp
  show "r \<in> UNIV \<Longrightarrow> r \<in> all_rights"
    by (cases r) (simp_all add: all_rights_def)
qed

type_synonym label = "string set"
type_synonym clearance = "label option"  (* None admits every label *)
type_synonym pd_id = string
type_synonym obj_id = string
type_synonym cap_id = nat
type_synonym badge = nat

datatype obj_kind = Buffer | Store | Tool | Sanitiser

definition monitor_pd :: pd_id where
  "monitor_pd = ''monitor''"

section \<open>State records\<close>

text \<open>
  c_id names a capability inside the monitor. Its holder sees only c_slot, which is
  counted for each holder. c_issued is what the monitor issued: a cut-off takes
  rights out of c_rights and leaves c_issued, so that copies can still be revoked.
\<close>

record cap =
  c_id     :: cap_id
  c_slot   :: nat
  c_holder :: pd_id
  c_obj    :: obj_id
  c_rights :: "right set"
  c_issued :: "right set"
  c_badge  :: "badge option"
  c_parent :: "cap_id option"

record obj_state =
  o_name       :: obj_id
  o_kind       :: obj_kind
  o_label      :: label
  o_clearance  :: clearance
  o_external   :: bool
  o_contents   :: string
  o_response   :: string
  o_answer     :: "string \<Rightarrow> string list \<Rightarrow> string"  (* reply, given o_response and o_received *)
  o_server     :: "pd_id option"
  o_sink       :: "obj_id option"
  o_filter     :: "string \<Rightarrow> bool"  (* abstract sanitiser filter: True admits *)
  o_mapped     :: "pd_id set"
  o_badges     :: "badge set"
  o_queue      :: "(badge \<times> pd_id \<times> string) list"
  o_inflight   :: "(badge \<times> pd_id \<times> string) list"
  o_received   :: "string list"

record pd_state =
  p_name    :: pd_id
  p_taint   :: label
  p_running :: bool
  p_slots   :: nat

record monitor_state =
  m_objects   :: "obj_id \<rightharpoonup> obj_state"
  m_pds       :: "pd_id \<rightharpoonup> pd_state"
  m_caps      :: "cap_id \<rightharpoonup> cap"
  m_originals :: "obj_id \<rightharpoonup> cap_id"
  m_next_id   :: cap_id

section \<open>Flow admissibility\<close>

text \<open>
  A buffer or store admits only labels within its own, so a write never raises
  the label of memory (Obj.admits in monitor.py).
\<close>

definition eff_clearance :: "obj_state \<Rightarrow> clearance" where
  "eff_clearance obj \<equiv>
    if o_kind obj = Buffer \<or> o_kind obj = Store then
      Some (case o_clearance obj of None \<Rightarrow> o_label obj | Some c \<Rightarrow> c \<inter> o_label obj)
    else o_clearance obj"

definition admits :: "obj_state \<Rightarrow> label \<Rightarrow> bool" where
  "admits obj lbl \<equiv>
    case eff_clearance obj of
      None \<Rightarrow> True
    | Some c \<Rightarrow> lbl \<subseteq> c"

definition server_set :: "obj_state \<Rightarrow> pd_id set" where
  "server_set obj \<equiv>
    case o_server obj of
      None \<Rightarrow> {}
    | Some srv \<Rightarrow> {srv}"

end
