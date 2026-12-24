(*
 * Restates every proved theorem in project/plan.toml, and its witness, in full.
 * Each is proved from the original alone, so the session fails if the original
 * gains an assumption or loses part of its conclusion.
 *
 * proofs/audit.py requires a check_<name> lemma here for each of them. Write the
 * statement from docs/spec/, and change it only with human review.
 *)

theory Agentic_Checks
  imports Agentic_Dynamic_Flow
begin

section \<open>THM-12\<close>

lemma check_dynamic_permission_noninterference:
  fixes clr :: clearances and prog :: "pd_id \<Rightarrow> strategy" and es :: "event list"
    and s t :: flow_state and L :: label
  assumes "tight clr (f_label s)" and "flow_ok clr s" and "flow_ok clr t" and "low_equiv L s t"
  shows "low_equiv L (run clr prog es s) (run clr prog es t)"
  by (fact dynamic_permission_noninterference[OF assms])

lemma check_dynamic_permission_noninterference_nonvacuous:
  "tight w_clr (f_label (boot w_label (w_data ''0''))) \<and>
   flow_ok w_clr (boot w_label (w_data ''0'')) \<and>
   flow_ok w_clr (boot w_label (w_data ''1'')) \<and>
   low_equiv {} (boot w_label (w_data ''0'')) (boot w_label (w_data ''1'')) \<and>
   boot w_label (w_data ''0'') \<noteq> boot w_label (w_data ''1'')"
  "Call \<in> f_auth (run w_clr w_agent w_before (boot w_label (w_data ''0''))) ''agent'' ''net''"
  "Call \<notin> f_auth (run w_clr w_agent (w_before @ w_after) (boot w_label (w_data ''0''))) ''agent'' ''net''"
  "f_data (run w_clr w_agent (w_before @ w_after) (boot w_label (w_data ''0''))) ''net'' = [''other'']"
  "f_seen (run w_clr w_agent (w_before @ w_after) (boot w_label (w_data ''0''))) ''agent'' \<noteq>
   f_seen (run w_clr w_agent (w_before @ w_after) (boot w_label (w_data ''1''))) ''agent''"
  "f_data (run w_clr w_agent (w_before @ w_after) (boot w_label (w_data ''1''))) ''net'' = [''other'']"
  by (fact dynamic_permission_noninterference_nonvacuous)+

section \<open>No oracles\<close>

text \<open>
  Fails if any theorem above depends on an oracle, which includes \<open>sorry\<close>. This
  follows the whole derivation, so it also covers the lemmas used by the proofs.
\<close>

ML \<open>
  val checked =
    @{thms check_dynamic_permission_noninterference
      check_dynamic_permission_noninterference_nonvacuous
      label_upgrade_leaks flow_ok_needed low_equiv_needed};
  val _ =
    (case Thm_Deps.all_oracles checked of
      [] => writeln ("No oracles in " ^ string_of_int (length checked) ^ " checked facts")
    | found => error ("Checked theorems depend on: " ^ commas (map (#1 o #1) found)));
\<close>

end
