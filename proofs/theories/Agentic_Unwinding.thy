(*
 * Unwinding: if one step keeps two runs indistinguishable, so does a whole run.
 * Used by THM-12. THM-09 follows the same argument in a proof of its own.
 *)

theory Agentic_Unwinding
  imports Main
begin

text \<open>What each step of a run releases to the observer, with one entry for each event.\<close>

fun outputs :: "('e \<Rightarrow> 's \<Rightarrow> 's) \<Rightarrow> ('e \<Rightarrow> 's \<Rightarrow> 'o) \<Rightarrow> 'e list \<Rightarrow> 's \<Rightarrow> 'o list" where
  "outputs next_state released [] s = []"
| "outputs next_state released (e # es) s =
     released e s # outputs next_state released es (next_state e s)"

text \<open>
  Two states are related if the observer cannot tell them apart. A step keeps them
  related if it releases the same in both. A system that releases nothing has a
  constant release function.
\<close>

locale unwinding =
  fixes next_state :: "'e \<Rightarrow> 's \<Rightarrow> 's"
    and good :: "'s \<Rightarrow> bool"
    and related :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and released :: "'e \<Rightarrow> 's \<Rightarrow> 'o"
  assumes good_step: "good s \<Longrightarrow> good (next_state e s)"
    and related_step: "\<lbrakk> related s t; good s; good t; released e s = released e t \<rbrakk>
      \<Longrightarrow> related (next_state e s) (next_state e t)"
begin

theorem related_run:
  "\<lbrakk> related s t; good s; good t;
     outputs next_state released es s = outputs next_state released es t \<rbrakk>
   \<Longrightarrow> related (fold next_state es s) (fold next_state es t)"
  by (induction es arbitrary: s t) (simp_all add: good_step related_step)

end

lemma outputs_const: "outputs next_state (\<lambda>_ _. c) es s = map (\<lambda>_. c) es"
  by (induction es arbitrary: s) simp_all

end
