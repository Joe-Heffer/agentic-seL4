(*
 * Restates every proved theorem in project/plan.toml, and its witness, in full.
 * Each is proved from the original alone, so the session fails if the original
 * gains an assumption or loses part of its conclusion.
 *
 * Each needed_<hypothesis> lemma says that the theorem is false without that
 * hypothesis. check_statement compares it with the theorem as Isabelle parsed it.
 *
 * proofs/audit.py requires all of these for each theorem. Write the statements
 * from docs/spec/, and change them only with human review.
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

lemma needed_tight:
  "\<not> (\<forall>clr prog es s t L. flow_ok clr s \<and> flow_ok clr t \<and> low_equiv L s t \<longrightarrow>
     low_equiv L (run clr prog es s) (run clr prog es t))"
proof -
  let ?s = "\<lambda>v. boot w_label (w_data v)"
  let ?t = "\<lambda>v. run leak_clr leak_agents leak_events (?s v)"
  \<comment> \<open>nothing writes to the network, so its label does not change\<close>
  have "leak_agents p h l r \<noteq> Write_Obj ''net'' d" for p h l r d
    by (simp add: leak_agents_def)
  then have "f_label (do_action clr p (leak_agents p h l r) s) ''net'' = f_label s ''net''" for clr p h l r s
    by (cases "leak_agents p h l r") auto
  moreover have "f_label (do_request clr r s) = f_label s" for clr r s
    by (cases r) simp_all
  ultimately have "f_label (step clr leak_agents e s) ''net'' = f_label s ''net''" for clr e s
    by (cases e) simp_all
  then have "f_label (run clr leak_agents es s) ''net'' = f_label s ''net''" for clr es s
    unfolding run_def by (induction es arbitrary: s) simp_all
  then have "f_label (?t ''0'') ''net'' \<subseteq> {}"
    by (simp add: boot_def w_label_def)
  then have "\<not> low_equiv {} (?t ''0'') (?t ''1'')"
    using low_data[of "{}" "?t ''0''" "?t ''1''" "''net''"] label_upgrade_leaks(2,3) by auto
  then show ?thesis using label_upgrade_leaks(1) by blast
qed

lemma needed_flow_ok_s:
  "\<not> (\<forall>clr prog es s t L. tight clr (f_label s) \<and> flow_ok clr t \<and> low_equiv L s t \<longrightarrow>
     low_equiv L (run clr prog es s) (run clr prog es t))"
  using flow_ok_needed(1,2) by blast

lemma needed_flow_ok_t:
  "\<not> (\<forall>clr prog es s t L. tight clr (f_label s) \<and> flow_ok clr s \<and> low_equiv L s t \<longrightarrow>
     low_equiv L (run clr prog es s) (run clr prog es t))"
  using flow_ok_needed(3,4) by blast

lemma needed_low_equiv:
  "\<not> (\<forall>clr prog es s t L. tight clr (f_label s) \<and> flow_ok clr s \<and> flow_ok clr t \<longrightarrow>
     low_equiv L (run clr prog es s) (run clr prog es t))"
  using low_equiv_needed by blast

section \<open>No oracles\<close>

text \<open>
  Fails if any theorem above depends on an oracle, which includes \<open>sorry\<close>. This
  follows the whole derivation, so it also covers the lemmas used by the proofs.
\<close>

ML \<open>
  val checked =
    @{thms check_dynamic_permission_noninterference
      check_dynamic_permission_noninterference_nonvacuous
      needed_tight needed_flow_ok_s needed_flow_ok_t needed_low_equiv};
  val _ =
    (case Thm_Deps.all_oracles checked of
      [] => writeln ("No oracles in " ^ string_of_int (length checked) ^ " checked facts")
    | found => error ("Checked theorems depend on: " ^ commas (map (#1 o #1) found)));
\<close>

section \<open>Statements as Isabelle parsed them\<close>

text \<open>
  \<open>check_statement id theorem witness needed\<close> works on parsed terms, so notation
  and quoting cannot hide anything from it.

  \<^item> It fails unless \<open>needed\<close> has one lemma for each hypothesis, in order, and each
    denies the theorem without that hypothesis. The lemma may deny a special case,
    which is stronger.
  \<^item> It fails if the conclusion is an implication, which would hide a hypothesis, or
    if a type variable is restricted to a class that this session defines.
  \<^item> It fails if any checked theorem, witness or \<open>needed\<close> lemma depends on an oracle,
    or if a witness or \<open>needed\<close> lemma restricts a type variable to a non-default sort.
  \<^item> It exports where each constant and type that the theorem and witness depend on is
    declared. \<open>scripts/isabelle.sh build\<close> checks that \<open>proofs/statements/\<close> shows them all.
\<close>

ML \<open>
  local
    val thy = \<^theory>;
    val project = Long_Name.qualifier (Context.theory_long_name thy) ^ ".";
    val in_project = String.isPrefix project;

    fun entry (Defs.Const, c) = Name_Space.the_entry (Sign.const_space thy) c
      | entry (Defs.Type, c) = Name_Space.the_entry (Sign.type_space thy) c;
    fun is_project item = in_project (#theory_long_name (entry item));

    val add_tycons = Term.fold_subtypes (fn Type (c, _) => insert (op =) c | _ => I);
    fun typ_items T = map (pair Defs.Type) (add_tycons T []);
    fun term_items t =
      map (pair Defs.Const o #1) (Term.add_consts t []) @
      map (pair Defs.Type) (Term.fold_types add_tycons t []);

    (*Each rule says that once all of some items are needed, so are some others. A
      library constant is followed only where the project overloads it for a needed type.*)
    fun rule item ({lhs, rhs, ...}: Defs.spec) =
      let
        val types = maps typ_items lhs;
        val others = maps (fn (i, Ts) => i :: maps typ_items Ts) rhs;
        val overloads = filter is_project types;
      in
        if is_project item then SOME ([item], types @ others)
        else if null overloads then NONE
        else SOME (item :: overloads, others)
      end;
    val rules =
      maps (fn (item, specs) => map_filter (rule item) specs)
        (Defs.all_specifications_of (Theory.defs_of thy));

    fun key (Defs.Const, c) = "const " ^ c
      | key (Defs.Type, c) = "type " ^ c;
    fun dependencies items =
      let
        val add = fold (fn item => Symtab.update (key item, item));
        fun grow seen =
          let
            val needed = forall (Symtab.defined seen o key);
            val seen' = fold (fn (from, to) => if needed from then add to else I) rules seen;
          in if Symtab.size seen' = Symtab.size seen then seen else grow seen' end;
      in map #2 (Symtab.dest (grow (add items Symtab.empty))) end;

    fun declared_at item =
      let val {theory_long_name, pos, ...} = entry item in
        implode_space [Long_Name.base_name theory_long_name,
          string_of_int (the_default 0 (Position.line_of pos)), key item]
      end;

    fun strip_all (Const (\<^const_name>\<open>All\<close>, _) $ (t as Abs _)) = strip_all (#2 (Term.dest_abs_global t))
      | strip_all t = t;
    val contract = Envir.beta_eta_contract;
  in
    fun check_statement id thms witness needed =
      let
        fun err msg = error (id ^ ": " ^ msg);
        val show = Syntax.string_of_term_global thy;
        fun hol t = HOLogic.dest_Trueprop t
          handle TERM _ => err ("not a plain HOL proposition: " ^ show t);
        val props = map (contract o Thm.prop_of) thms;
        val _ = not (null props) orelse err "no theorem given";
        val _ =
          (case Thm_Deps.all_oracles (thms @ witness @ needed) of
            [] => ()
          | found => err ("depends on oracles: " ^ commas (map (#1 o #1) found)));
        val default_sort = Sign.defaultS thy;
        val _ = (witness @ needed) |> List.app (fn th =>
          Term.add_tvars (Thm.prop_of th) [] |> List.app (fn (_, S) =>
            if forall (member (op =) default_sort) S then ()
            else err ("witness or needed lemma restricts a type variable to class(es): " ^ commas S)));
        val hyps = map hol (Logic.strip_imp_prems (hd props));
        val _ =
          forall (fn p => eq_list (op aconv) (map hol (Logic.strip_imp_prems p), hyps)) props
            orelse err "its conclusions have different hypotheses";
        val concls = map (hol o Logic.strip_imp_concl) props;
        val _ = concls |> List.app (fn c =>
          (case strip_all c of
            Const (\<^const_name>\<open>implies\<close>, _) $ _ $ _ =>
              err ("write every hypothesis under 'assumes', not in the conclusion: " ^ show c)
          | _ => ()));
        val classes = maps (fn p => maps #2 (Term.add_tvars p [])) props;
        val _ = classes |> List.app (fn c =>
          if in_project (#theory_long_name (Name_Space.the_entry (Sign.class_space thy) c))
          then err ("class " ^ c ^ " hides a hypothesis") else ());

        val concl = foldr1 HOLogic.mk_conj concls;
        fun without i =
          (case nth_drop i hyps of
            [] => concl
          | rest => HOLogic.mk_imp (foldr1 HOLogic.mk_conj rest, concl));
        val _ =
          length needed = length hyps orelse
            err (string_of_int (length hyps) ^ " hypotheses, but " ^
              string_of_int (length needed) ^ " lemmas that show they are needed");
        val _ = needed |> map_index (fn (i, th) =>
          let
            fun bad () = err ("lemma " ^ string_of_int (i + 1) ^ " must be: not (for all variables) " ^
              show (without i) ^ "\nbut it is: " ^ show (Thm.prop_of th));
          in
            (case try HOLogic.dest_Trueprop (contract (Thm.prop_of th)) of
              SOME (Const (\<^const_name>\<open>Not\<close>, _) $ t) =>
                if Pattern.matches thy (without i, strip_all t) then () else bad ()
            | _ => bad ())
          end);

        val found = dependencies (maps term_items (props @ map Thm.prop_of witness));
        val out = map declared_at (filter is_project found);
        val _ = Export.export thy (Path.binding0 (Path.explode ("statements/" ^ id)))
          [XML.Text (cat_lines (sort_distinct string_ord out) ^ "\n")];
      in writeln (id ^ ": " ^ string_of_int (length hyps) ^ " hypotheses, all needed") end;
  end;
\<close>

ML \<open>
  check_statement "THM-12"
    @{thms dynamic_permission_noninterference}
    @{thms dynamic_permission_noninterference_nonvacuous}
    @{thms needed_tight needed_flow_ok_s needed_flow_ok_t needed_low_equiv};
\<close>

end
