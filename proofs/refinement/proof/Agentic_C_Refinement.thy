(*
 * Forward refinement from sandbox/monitor/src/core.c (abstracted by AutoCorres2
 * in Agentic_seL4_C_Core.Agentic_C_Monitor) to Agentic_seL4.Agentic_Semantics.
 *
 * Assumes the ten platform.h boundary specifications declared in
 * Agentic_C_Monitor.thy. Contains zero sorry/oops and zero axioms.
 *)

theory Agentic_C_Refinement
  imports
    Agentic_seL4_C_Base.Agentic_C_Base
begin

section \<open>1. Pointer abbreviations and split-heap frame lemmas\<close>

abbreviation pd_ptr :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> agentic_pd_C ptr" where
  "pd_ptr m pd \<equiv> PTR(agentic_pd_C) &(m\<rightarrow>[''pds_C'', replicate (unat pd) CHR ''1''])"

abbreviation obj_ptr :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> agentic_object_C ptr" where
  "obj_ptr m ob \<equiv> PTR(agentic_object_C) &(m\<rightarrow>[''objects_C'', replicate (unat ob) CHR ''1''])"

abbreviation cap_ptr ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> agentic_cap_C ptr" where
  "cap_ptr m pd sl \<equiv>
    PTR(agentic_cap_C) &(m\<rightarrow>[''pds_C'', replicate (unat pd) CHR ''1'',
                             ''caps_C'', replicate (unat sl) CHR ''1''])"

lemma struct_sizes [simp]:
  "size_of TYPE(agentic_monitor_C) = 30856"
  "size_of TYPE(agentic_pd_C) = 1320"
  "size_of TYPE(agentic_object_C) = 304"
  "size_of TYPE(agentic_cap_C) = 20"
  by (simp_all add: size_of_def agentic_monitor_C_size_of agentic_pd_C_size_of
      agentic_object_C_size_of agentic_cap_C_size_of)

lemma fl_pds_at:
  assumes "p < 16"
  shows "field_lookup (typ_info_t TYPE(agentic_monitor_C)) [''pds_C'', replicate p CHR ''1''] 0 =
         Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_pd_C)) (\<lambda>x. x.[p])
                           (\<lambda>v a. Arrays.update a p v))
                 pds_C (pds_C_update \<circ> (\<lambda>x _. x)), 8 + p * 1320)"
proof -
  have "field_lookup (typ_info_t TYPE(agentic_monitor_C)) ([''pds_C''] @ [replicate p CHR ''1'']) 0 =
        field_lookup (adjust_ti (typ_info_t TYPE(agentic_pd_C[16])) pds_C (pds_C_update \<circ> (\<lambda>x _. x)))
          [replicate p CHR ''1''] 8"
    by (rule field_lookup_prefix_Some''(1)[rule_format]) (simp_all add: fl_Some_simps(5))
  also have "... = Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_pd_C)) (\<lambda>x. x.[p])
                           (\<lambda>v a. Arrays.update a p v))
                 pds_C (pds_C_update \<circ> (\<lambda>x _. x)), 8 + p * 1320)"
    by (simp add: fl_update) (subst field_lookup_array, simp_all add: assms)
  finally show ?thesis by simp
qed

lemma fl_objs_at:
  assumes "ob < 32"
  shows "field_lookup (typ_info_t TYPE(agentic_monitor_C)) [''objects_C'', replicate ob CHR ''1''] 0 =
         Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_object_C)) (\<lambda>x. x.[ob])
                           (\<lambda>v a. Arrays.update a ob v))
                 objects_C (objects_C_update \<circ> (\<lambda>x _. x)), 21128 + ob * 304)"
proof -
  have "field_lookup (typ_info_t TYPE(agentic_monitor_C)) ([''objects_C''] @ [replicate ob CHR ''1'']) 0 =
        field_lookup (adjust_ti (typ_info_t TYPE(agentic_object_C[32])) objects_C (objects_C_update \<circ> (\<lambda>x _. x)))
          [replicate ob CHR ''1''] 21128"
    by (rule field_lookup_prefix_Some''(1)[rule_format]) (simp_all add: fl_Some_simps(6))
  also have "... = Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_object_C)) (\<lambda>x. x.[ob])
                           (\<lambda>v a. Arrays.update a ob v))
                 objects_C (objects_C_update \<circ> (\<lambda>x _. x)), 21128 + ob * 304)"
    by (simp add: fl_update) (subst field_lookup_array, simp_all add: assms)
  finally show ?thesis by simp
qed

lemma fl_caps_at:
  assumes "s < 65"
  shows "field_lookup (typ_info_t TYPE(agentic_pd_C)) [''caps_C'', replicate s CHR ''1''] 0 =
         Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_cap_C)) (\<lambda>x. x.[s])
                           (\<lambda>v a. Arrays.update a s v))
                 caps_C (caps_C_update \<circ> (\<lambda>x _. x)), 20 + s * 20)"
proof -
  have "field_lookup (typ_info_t TYPE(agentic_pd_C)) ([''caps_C''] @ [replicate s CHR ''1'']) 0 =
        field_lookup (adjust_ti (typ_info_t TYPE(agentic_cap_C[65])) caps_C (caps_C_update \<circ> (\<lambda>x _. x)))
          [replicate s CHR ''1''] 20"
    by (rule field_lookup_prefix_Some''(1)[rule_format]) (simp_all add: fl_Some_simps(11))
  also have "... = Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_cap_C)) (\<lambda>x. x.[s])
                           (\<lambda>v a. Arrays.update a s v))
                 caps_C (caps_C_update \<circ> (\<lambda>x _. x)), 20 + s * 20)"
    by (simp add: fl_update) (subst field_lookup_array, simp_all add: assms)
  finally show ?thesis by simp
qed

lemma off_pds_C: "field_offset TYPE(agentic_monitor_C) [''pds_C''] = 8"
  by (simp add: field_offset_def field_offset_untyped_def fl_Some_simps(5))

lemma off_objs_C: "field_offset TYPE(agentic_monitor_C) [''objects_C''] = 21128"
  by (simp add: field_offset_def field_offset_untyped_def fl_Some_simps(6))

lemma off_caps_C: "field_offset TYPE(agentic_pd_C) [''caps_C''] = 20"
  by (simp add: field_offset_def field_offset_untyped_def fl_Some_simps(11))

lemma off_pds_at: "p < 16 \<Longrightarrow> field_offset TYPE(agentic_monitor_C) [''pds_C'', replicate p CHR ''1''] = 8 + p * 1320"
  by (simp add: field_offset_def field_offset_untyped_def fl_pds_at)

lemma off_objs_at: "ob < 32 \<Longrightarrow> field_offset TYPE(agentic_monitor_C) [''objects_C'', replicate ob CHR ''1''] = 21128 + ob * 304"
  by (simp add: field_offset_def field_offset_untyped_def fl_objs_at)

lemma off_caps_at: "s < 65 \<Longrightarrow> field_offset TYPE(agentic_pd_C) [''caps_C'', replicate s CHR ''1''] = 20 + s * 20"
  by (simp add: field_offset_def field_offset_untyped_def fl_caps_at)

lemma off_pds_caps_at:
  assumes p: "p < 16" and s: "s < 65"
  shows "field_offset TYPE(agentic_monitor_C)
           [''pds_C'', replicate p CHR ''1'', ''caps_C'', replicate s CHR ''1''] =
         28 + p * 1320 + s * 20"
proof -
  have fl1: "field_lookup (typ_info_t TYPE(agentic_monitor_C))
               ([''pds_C'', replicate p CHR ''1''] @ [''caps_C'', replicate s CHR ''1'']) 0 =
             field_lookup (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_pd_C)) (\<lambda>x. x.[p])
                                       (\<lambda>v a. Arrays.update a p v))
                             pds_C (pds_C_update \<circ> (\<lambda>x _. x)))
               [''caps_C'', replicate s CHR ''1''] (8 + p * 1320)"
    by (rule field_lookup_prefix_Some''(1)[rule_format]) (simp_all add: fl_pds_at[OF p])
  have fl2: "field_lookup (typ_info_t TYPE(agentic_pd_C))
               [''caps_C'', replicate s CHR ''1''] (8 + p * 1320) =
             Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_cap_C)) (\<lambda>x. x.[s])
                               (\<lambda>v a. Arrays.update a s v))
                     caps_C (caps_C_update \<circ> (\<lambda>x _. x)),
                   28 + p * 1320 + s * 20)"
    using field_lookup_offset_shift'[OF fl_caps_at[OF s], of "8 + p * 1320"]
    by simp
  have fl12: "field_lookup (typ_info_t TYPE(agentic_monitor_C))
                [''pds_C'', replicate p CHR ''1'', ''caps_C'', replicate s CHR ''1''] 0 =
              Some (adjust_ti (adjust_ti (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_cap_C)) (\<lambda>x. x.[s])
                                (\<lambda>v a. Arrays.update a s v))
                              caps_C (caps_C_update \<circ> (\<lambda>x _. x)))
                        (\<lambda>x. x.[p]) (\<lambda>v a. Arrays.update a p v))
                      pds_C (pds_C_update \<circ> (\<lambda>x _. x)),
                    28 + p * 1320 + s * 20)"
    using fl1 fl2 by (simp add: fl_update)
  show ?thesis
    using field_lookup_export_uinfo_Some[OF fl12]
    by (simp add: field_offset_def field_offset_untyped_def typ_uinfo_t_def)
qed

lemma field_lvalue_caps_nest:
  fixes m :: "agentic_monitor_C ptr"
  assumes pd: "pd < 16" and sl: "sl < 65"
  shows "PTR(agentic_cap_C) &(pd_ptr m pd\<rightarrow>[''caps_C'', replicate (unat sl) CHR ''1'']) =
         cap_ptr m pd sl"
proof -
  have pd_nat: "unat pd < 16" using pd by unat_arith
  have sl_nat: "unat sl < 65" using sl by unat_arith
  show ?thesis
    by (simp add: field_lvalue_def off_pds_at[OF pd_nat] off_caps_at[OF sl_nat]
        off_pds_caps_at[OF pd_nat sl_nat] algebra_simps)
qed

lemma array_ptr_index_obj_ptr:
  fixes m :: "agentic_monitor_C ptr"
  assumes ob: "ob < 32"
  shows "array_ptr_index (PTR(agentic_object_C[32]) &(m\<rightarrow>[''objects_C''])) False (unat ob) =
         obj_ptr m ob"
proof -
  have ob_nat: "unat ob < 32" using ob by unat_arith
  have fl_arr: "field_lookup (typ_info_t TYPE(agentic_object_C[32])) [replicate (unat ob) CHR ''1''] 0 =
                Some (adjust_ti (typ_info_t TYPE(agentic_object_C)) (\<lambda>x. x.[unat ob])
                        (\<lambda>v a. Arrays.update a (unat ob) v), unat ob * 304)"
    by (subst field_lookup_array) (simp_all add: ob_nat)
  have off_arr: "field_offset TYPE(agentic_object_C[32]) [replicate (unat ob) CHR ''1''] = unat ob * 304"
    using field_lookup_export_uinfo_Some[OF fl_arr]
    by (simp add: field_offset_def field_offset_untyped_def typ_uinfo_t_def)
  have "array_ptr_index (PTR(agentic_object_C[32]) &(m\<rightarrow>[''objects_C''])) False (unat ob) =
        PTR(agentic_object_C) &((PTR(agentic_object_C[32]) &(m\<rightarrow>[''objects_C'']))\<rightarrow>[replicate (unat ob) CHR ''1''])"
    by (rule array_ptr_index_field_lvalue_conv) (simp add: ob_nat)
  also have "... = obj_ptr m ob"
    by (simp add: field_lvalue_def off_objs_C off_objs_at[OF ob_nat] off_arr algebra_simps)
  finally show ?thesis .
qed

lemma array_ptr_index_pd_ptr:
  fixes m :: "agentic_monitor_C ptr"
  assumes pd: "pd < 16"
  shows "array_ptr_index (PTR(agentic_pd_C[16]) &(m\<rightarrow>[''pds_C''])) False (unat pd) =
         pd_ptr m pd"
proof -
  have pd_nat: "unat pd < 16" using pd by unat_arith
  have fl_arr: "field_lookup (typ_info_t TYPE(agentic_pd_C[16])) [replicate (unat pd) CHR ''1''] 0 =
                Some (adjust_ti (typ_info_t TYPE(agentic_pd_C)) (\<lambda>x. x.[unat pd])
                        (\<lambda>v a. Arrays.update a (unat pd) v), unat pd * 1320)"
    by (subst field_lookup_array) (simp_all add: pd_nat)
  have off_arr: "field_offset TYPE(agentic_pd_C[16]) [replicate (unat pd) CHR ''1''] = unat pd * 1320"
    using field_lookup_export_uinfo_Some[OF fl_arr]
    by (simp add: field_offset_def field_offset_untyped_def typ_uinfo_t_def)
  have "array_ptr_index (PTR(agentic_pd_C[16]) &(m\<rightarrow>[''pds_C''])) False (unat pd) =
        PTR(agentic_pd_C) &((PTR(agentic_pd_C[16]) &(m\<rightarrow>[''pds_C'']))\<rightarrow>[replicate (unat pd) CHR ''1''])"
    by (rule array_ptr_index_field_lvalue_conv) (simp add: pd_nat)
  also have "... = pd_ptr m pd"
    by (simp add: field_lvalue_def off_pds_C off_pds_at[OF pd_nat] off_arr algebra_simps)
  finally show ?thesis .
qed

lemma array_ptr_index_cap_ptr:
  fixes m :: "agentic_monitor_C ptr"
  assumes pd: "pd < 16" and sl: "sl < 65"
  shows "array_ptr_index (PTR(agentic_cap_C[65]) &(pd_ptr m pd\<rightarrow>[''caps_C''])) False (unat sl) =
         cap_ptr m pd sl"
proof -
  have pd_nat: "unat pd < 16" using pd by unat_arith
  have sl_nat: "unat sl < 65" using sl by unat_arith
  have fl_arr: "field_lookup (typ_info_t TYPE(agentic_cap_C[65])) [replicate (unat sl) CHR ''1''] 0 =
                Some (adjust_ti (typ_info_t TYPE(agentic_cap_C)) (\<lambda>x. x.[unat sl])
                        (\<lambda>v a. Arrays.update a (unat sl) v), unat sl * 20)"
    by (subst field_lookup_array) (simp_all add: sl_nat)
  have off_arr: "field_offset TYPE(agentic_cap_C[65]) [replicate (unat sl) CHR ''1''] = unat sl * 20"
    using field_lookup_export_uinfo_Some[OF fl_arr]
    by (simp add: field_offset_def field_offset_untyped_def typ_uinfo_t_def)
  have "array_ptr_index (PTR(agentic_cap_C[65]) &(pd_ptr m pd\<rightarrow>[''caps_C''])) False (unat sl) =
        PTR(agentic_cap_C) &((PTR(agentic_cap_C[65]) &(pd_ptr m pd\<rightarrow>[''caps_C'']))\<rightarrow>[replicate (unat sl) CHR ''1''])"
    by (rule array_ptr_index_field_lvalue_conv) (simp add: sl_nat)
  also have "... = cap_ptr m pd sl"
    by (simp add: field_lvalue_def off_pds_at[OF pd_nat] off_caps_C
        off_pds_caps_at[OF pd_nat sl_nat] off_arr algebra_simps)
  finally show ?thesis .
qed

lemma ptr_val_eq_nat_inj:
  fixes a b :: nat and p :: addr
  assumes "a < 2 ^ LENGTH(addr_bitsize)" "b < 2 ^ LENGTH(addr_bitsize)"
    and "p + of_nat a = p + of_nat b"
  shows "a = b"
proof -
  have "of_nat a = (of_nat b :: addr)"
    using assms(3) by simp
  then have "unat (of_nat a :: addr) = unat (of_nat b :: addr)"
    by simp
  then show ?thesis
    using assms(1,2) by (simp add: unat_of_nat)
qed

lemma pd_ptr_eq_iff [simp]:
  fixes m :: "agentic_monitor_C ptr"
  assumes pd: "pd < 16" and pd': "pd' < 16"
  shows "pd_ptr m pd = pd_ptr m pd' \<longleftrightarrow> pd = pd'"
proof
  assume "pd_ptr m pd = pd_ptr m pd'"
  then have eq: "ptr_val (pd_ptr m pd) = ptr_val (pd_ptr m pd')" by simp
  have b1: "unat pd < 16" and b2: "unat pd' < 16" using assms by unat_arith+
  have "8 + unat pd * 1320 = 8 + unat pd' * 1320"
    by (rule ptr_val_eq_nat_inj[where p="ptr_val m"])
       (use b1 b2 eq in \<open>simp_all add: field_lvalue_def off_pds_at\<close>)
  then have "unat pd = unat pd'" by simp
  then show "pd = pd'" by (rule word_unat_eq_iff[THEN iffD2])
qed simp

lemma obj_ptr_eq_iff [simp]:
  fixes m :: "agentic_monitor_C ptr"
  assumes ob: "ob < 32" and ob': "ob' < 32"
  shows "obj_ptr m ob = obj_ptr m ob' \<longleftrightarrow> ob = ob'"
proof
  assume "obj_ptr m ob = obj_ptr m ob'"
  then have eq: "ptr_val (obj_ptr m ob) = ptr_val (obj_ptr m ob')" by simp
  have b1: "unat ob < 32" and b2: "unat ob' < 32" using assms by unat_arith+
  have "21128 + unat ob * 304 = 21128 + unat ob' * 304"
    by (rule ptr_val_eq_nat_inj[where p="ptr_val m"])
       (use b1 b2 eq in \<open>simp_all add: field_lvalue_def off_objs_at\<close>)
  then have "unat ob = unat ob'" by simp
  then show "ob = ob'" by (rule word_unat_eq_iff[THEN iffD2])
qed simp

lemma cap_ptr_eq_iff [simp]:
  fixes m :: "agentic_monitor_C ptr"
  assumes pd: "pd < 16" and pd': "pd' < 16" and sl: "sl < 65" and sl': "sl' < 65"
  shows "cap_ptr m pd sl = cap_ptr m pd' sl' \<longleftrightarrow> pd = pd' \<and> sl = sl'"
proof
  assume "cap_ptr m pd sl = cap_ptr m pd' sl'"
  then have eq: "ptr_val (cap_ptr m pd sl) = ptr_val (cap_ptr m pd' sl')" by simp
  have b1: "unat pd < 16" "unat pd' < 16" "unat sl < 65" "unat sl' < 65"
    using assms by unat_arith+
  have eq_nat: "28 + unat pd * 1320 + unat sl * 20 = 28 + unat pd' * 1320 + unat sl' * 20"
    by (rule ptr_val_eq_nat_inj[where p="ptr_val m"])
       (use b1 eq in \<open>simp_all add: field_lvalue_def off_pds_caps_at\<close>)
  then have lin: "unat pd * 66 + unat sl = unat pd' * 66 + unat sl'" by simp
  have "unat pd = (unat pd * 66 + unat sl) div 66"
    and "unat pd' = (unat pd' * 66 + unat sl') div 66"
    and "unat sl = (unat pd * 66 + unat sl) mod 66"
    and "unat sl' = (unat pd' * 66 + unat sl') mod 66"
    using b1 by simp_all
  then have "unat pd = unat pd' \<and> unat sl = unat sl'"
    using lin by simp
  then show "pd = pd' \<and> sl = sl'"
    by (blast intro: word_unat_eq_iff[THEN iffD2])
qed simp

definition mon_valid :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> bool" where
  "mon_valid s m \<equiv>
    IS_VALID(agentic_monitor_C) s m \<and>
    (\<forall>pd < (16 :: 32 word). IS_VALID(agentic_pd_C) s (pd_ptr m pd)) \<and>
    (\<forall>pd < (16 :: 32 word). \<forall>sl < (65 :: 32 word). IS_VALID(agentic_cap_C) s (cap_ptr m pd sl)) \<and>
    (\<forall>ob < (32 :: 32 word). IS_VALID(agentic_object_C) s (obj_ptr m ob))"

lemma mon_validD:
  assumes "mon_valid s m"
  shows "IS_VALID(agentic_monitor_C) s m"
    and "pd < 16 \<Longrightarrow> IS_VALID(agentic_pd_C) s (pd_ptr m pd)"
    and "pd < 16 \<Longrightarrow> sl < 65 \<Longrightarrow> IS_VALID(agentic_cap_C) s (cap_ptr m pd sl)"
    and "ob < 32 \<Longrightarrow> IS_VALID(agentic_object_C) s (obj_ptr m ob)"
  using assms unfolding mon_valid_def by simp_all

lemma heap_array_map_typing [simp]:
  "heap_typing (agentic_object_C.heap_array_map p f s) = heap_typing s"
  "heap_typing (agentic_pd_C.heap_array_map q g s) = heap_typing s"
  "heap_typing (agentic_cap_C.heap_array_map r h s) = heap_typing s"
  by (auto intro: agentic_object_C.heap_array_map_independent_field
      agentic_pd_C.heap_array_map_independent_field
      agentic_cap_C.heap_array_map_independent_field)

lemma mon_valid_heap_updates [simp]:
  "mon_valid (phantom_machine_state_''_update f s) m = mon_valid s m"
  "mon_valid (heap_agentic_object_C_update g s) m = mon_valid s m"
  "mon_valid (heap_agentic_cap_C_update h s) m = mon_valid s m"
  "mon_valid (dedicated_heap_agentic_pd_C_update k s) m = mon_valid s m"
  "mon_valid (dedicated_heap_agentic_monitor_C_update l s) m = mon_valid s m"
  "mon_valid (heap_agentic_pd_C_map p pf s) m = mon_valid s m"
  "mon_valid (heap_agentic_monitor_C_map m' mf s) m = mon_valid s m"
  by (simp_all add: mon_valid_def heap_agentic_pd_C_map_def heap_agentic_monitor_C_map_def)

text \<open>Frame lemmas for split-heap updates that leave addressable array fields unchanged.\<close>

lemma heap_agentic_pd_C_map_scalar:
  assumes "caps_C (f (heap_agentic_pd_C s p)) = caps_C (heap_agentic_pd_C s p)"
  shows "heap_agentic_pd_C_map p f s =
         dedicated_heap_agentic_pd_C_update
           (upd_fun p (\<lambda>old. merge_addressable_fields old (f (heap_agentic_pd_C s p)))) s"
  unfolding heap_agentic_pd_C_map_def
  by (rule agentic_cap_C.array_write_same)
     (use assms in \<open>simp add: heap_agentic_pd_C_def agentic_cap_C.heap_array_def\<close>)

lemma heap_agentic_monitor_C_map_scalar:
  assumes "pds_C (f (heap_agentic_monitor_C s m)) = pds_C (heap_agentic_monitor_C s m)"
    and "objects_C (f (heap_agentic_monitor_C s m)) = objects_C (heap_agentic_monitor_C s m)"
  shows "heap_agentic_monitor_C_map m f s =
         dedicated_heap_agentic_monitor_C_update
           (upd_fun m (\<lambda>old. merge_addressable_fields old (f (heap_agentic_monitor_C s m)))) s"
  unfolding heap_agentic_monitor_C_map_def
  apply (subst agentic_object_C.array_write_same)
  subgoal using assms(2) by (simp add: heap_agentic_monitor_C_def agentic_object_C.heap_array_def)
  apply (subst agentic_pd_C.array_write_same)
  subgoal using assms(1) by (simp add: heap_agentic_monitor_C_def agentic_pd_C.heap_array_def heap_agentic_pd_C_def agentic_cap_C.heap_array_def)
  by (simp add: heap_agentic_pd_C_def)

text \<open>Coherence between compound struct reads and split-heap element reads.\<close>

lemma pds_C_heap_monitor_eq [simp]:
  assumes pd: "pd < 16"
  shows "pds_C (heap_agentic_monitor_C s m).[unat pd] = heap_agentic_pd_C s (pd_ptr m pd)"
  using pd by (simp add: heap_agentic_monitor_C_def agentic_pd_C.heap_array_index array_ptr_index_pd_ptr unat_arith_simps)

lemma objects_C_heap_monitor_eq [simp]:
  assumes ob: "ob < 32"
  shows "objects_C (heap_agentic_monitor_C s m).[unat ob] = heap_agentic_object_C s (obj_ptr m ob)"
  using ob by (simp add: heap_agentic_monitor_C_def agentic_object_C.heap_array_index array_ptr_index_obj_ptr unat_arith_simps)

lemma caps_C_heap_pd_eq [simp]:
  assumes pd: "pd < 16" and sl: "sl < 65"
  shows "caps_C (heap_agentic_pd_C s (pd_ptr m pd)).[unat sl] = heap_agentic_cap_C s (cap_ptr m pd sl)"
  using pd sl by (simp del: field_lvalue_append add: heap_agentic_pd_C_def agentic_cap_C.heap_array_index array_ptr_index_cap_ptr unat_arith_simps)

section \<open>2. Bit and enum encodings\<close>

abbreviation "MASK_RIGHTS :: 32 word \<equiv> 0xF"
abbreviation "MASK_RW :: 32 word \<equiv> 0x3"
abbreviation "MASK_WC :: 32 word \<equiv> 0x6"

lemma mask_consts_eq:
  "SCAST(32 signed \<rightarrow> 32) (((AGENTIC_RIGHT_READ || AGENTIC_RIGHT_WRITE) || AGENTIC_RIGHT_CALL) || AGENTIC_RIGHT_GRANT) = MASK_RIGHTS"
  "SCAST(32 signed \<rightarrow> 32) (AGENTIC_RIGHT_READ || AGENTIC_RIGHT_WRITE) = MASK_RW"
  "SCAST(32 signed \<rightarrow> 32) (AGENTIC_RIGHT_WRITE || AGENTIC_RIGHT_CALL) = MASK_WC"
  "SCAST(32 signed \<rightarrow> 32) AGENTIC_RIGHT_READ = 1"
  "SCAST(32 signed \<rightarrow> 32) AGENTIC_RIGHT_WRITE = 2"
  "SCAST(32 signed \<rightarrow> 32) AGENTIC_RIGHT_CALL = 4"
  "SCAST(32 signed \<rightarrow> 32) AGENTIC_RIGHT_GRANT = 8"
  by (simp_all add: AGENTIC_RIGHT_READ_def AGENTIC_RIGHT_WRITE_def
      AGENTIC_RIGHT_CALL_def AGENTIC_RIGHT_GRANT_def)

definition bits_to_rights :: "32 word \<Rightarrow> right set" where
  "bits_to_rights w \<equiv>
    (if w AND 1 \<noteq> 0 then {Read} else {}) \<union>
    (if w AND 2 \<noteq> 0 then {Write} else {}) \<union>
    (if w AND 4 \<noteq> 0 then {Call} else {}) \<union>
    (if w AND 8 \<noteq> 0 then {Grant} else {})"

definition valid_rights_word :: "32 word \<Rightarrow> bool" where
  "valid_rights_word w \<equiv> w AND NOT MASK_RIGHTS = 0"

lemma Read_in_bits_to_rights [simp]: "Read \<in> bits_to_rights w \<longleftrightarrow> w AND 1 \<noteq> 0"
  and Write_in_bits_to_rights [simp]: "Write \<in> bits_to_rights w \<longleftrightarrow> w AND 2 \<noteq> 0"
  and Call_in_bits_to_rights [simp]: "Call \<in> bits_to_rights w \<longleftrightarrow> w AND 4 \<noteq> 0"
  and Grant_in_bits_to_rights [simp]: "Grant \<in> bits_to_rights w \<longleftrightarrow> w AND 8 \<noteq> 0"
  by (simp_all add: bits_to_rights_def)

lemma bits_to_rights_0 [simp]: "bits_to_rights 0 = {}"
  by (simp add: bits_to_rights_def)

lemma bits_to_rights_4 [simp]: "bits_to_rights 4 = {Call}"
  by (simp add: bits_to_rights_def)

lemma not_bit_32_ge:
  fixes c :: nat
  assumes "c < 2 ^ k" "k \<le> n"
  shows "\<not> bit (of_nat c :: 32 word) n"
proof -
  have "(2::nat) ^ k \<le> 2 ^ n" using assms(2) by (simp add: power_increasing)
  then have cn: "c < 2 ^ n" using assms(1) by linarith
  have "\<not> bit c n" using cn by (simp add: bit_iff_odd div_less)
  then show ?thesis
    by (cases "n < 32") (simp_all add: bit_of_nat_iff_bit bit_word_eqI[where 'a=32])
qed

lemma bit_and_1_eq_0: "(w :: 32 word) AND 1 = 0 \<longleftrightarrow> \<not> bit w 0"
proof
  assume "w AND 1 = 0"
  from arg_cong[OF this, of "\<lambda>x. bit x 0"] show "\<not> bit w 0"
    by (simp add: bit_and_iff bit_simps)
next
  assume h: "\<not> bit w 0"
  show "w AND 1 = 0"
  proof (rule bit_word_eqI)
    fix n :: nat assume "n < LENGTH(32)"
    show "bit (w AND 1) n \<longleftrightarrow> bit (0 :: 32 word) n"
    proof (cases n)
      case 0 then show ?thesis using h by (simp add: bit_and_iff)
    next
      case (Suc m)
      have "\<not> bit (1 :: 32 word) (Suc m)"
        using not_bit_32_ge[where c=1 and k=1 and n="Suc m"] by simp
      then show ?thesis using Suc by (simp add: bit_and_iff)
    qed
  qed
qed

lemma bit_and_1_iff: "(w :: 32 word) AND 1 \<noteq> 0 \<longleftrightarrow> bit w 0"
  using bit_and_1_eq_0 by simp

lemma bit_and_1_eq_1: "(w :: 32 word) AND 1 = 1 \<longleftrightarrow> bit w 0"
proof -
  have "w AND 1 = 0 \<or> w AND 1 = 1"
    by (auto simp: and_one_eq)
  then show ?thesis by (metis bit_and_1_eq_0 zero_neq_one)
qed

lemma bit_and_2_iff: "(w :: 32 word) AND 2 \<noteq> 0 \<longleftrightarrow> bit w 1"
proof -
  have "w AND 2 = 0 \<longleftrightarrow> \<not> bit w 1"
  proof
    assume "w AND 2 = 0"
    from arg_cong[OF this, of "\<lambda>x. bit x 1"] show "\<not> bit w 1"
      by (simp add: bit_and_iff bit_simps)
  next
    assume h: "\<not> bit w 1"
    show "w AND 2 = 0"
    proof (rule bit_word_eqI)
      fix n :: nat assume "n < LENGTH(32)"
      consider "n = 0" | "n = 1" | "n \<ge> 2" by arith
      then show "bit (w AND 2) n \<longleftrightarrow> bit (0 :: 32 word) n"
      proof cases
        case 1 then show ?thesis by (simp add: bit_and_iff bit_simps)
      next
        case 2 then show ?thesis using h by (simp add: bit_and_iff)
      next
        case 3
        have "\<not> bit (2 :: 32 word) n"
          using not_bit_32_ge[where c=2 and k=2 and n=n] 3 by simp
        then show ?thesis by (simp add: bit_and_iff)
      qed
    qed
  qed
  then show ?thesis by simp
qed

lemma bit_and_4_iff: "(w :: 32 word) AND 4 \<noteq> 0 \<longleftrightarrow> bit w 2"
proof -
  have "w AND 4 = 0 \<longleftrightarrow> \<not> bit w 2"
  proof
    assume "w AND 4 = 0"
    from arg_cong[OF this, of "\<lambda>x. bit x 2"] show "\<not> bit w 2"
      by (simp add: bit_and_iff bit_simps)
  next
    assume h: "\<not> bit w 2"
    show "w AND 4 = 0"
    proof (rule bit_word_eqI)
      fix n :: nat assume "n < LENGTH(32)"
      consider "n = 0" | "n = 1" | "n = 2" | "n \<ge> 3" by arith
      then show "bit (w AND 4) n \<longleftrightarrow> bit (0 :: 32 word) n"
      proof cases
        case 1 then show ?thesis by (simp add: bit_and_iff bit_simps)
      next
        case 2 then show ?thesis by (simp add: bit_and_iff bit_simps)
      next
        case 3 then show ?thesis using h by (simp add: bit_and_iff)
      next
        case 4
        have "\<not> bit (4 :: 32 word) n"
          using not_bit_32_ge[where c=4 and k=3 and n=n] 4 by simp
        then show ?thesis by (simp add: bit_and_iff)
      qed
    qed
  qed
  then show ?thesis by simp
qed

lemma bit_and_8_iff: "(w :: 32 word) AND 8 \<noteq> 0 \<longleftrightarrow> bit w 3"
proof -
  have "w AND 8 = 0 \<longleftrightarrow> \<not> bit w 3"
  proof
    assume "w AND 8 = 0"
    from arg_cong[OF this, of "\<lambda>x. bit x 3"] show "\<not> bit w 3"
      by (simp add: bit_and_iff bit_simps)
  next
    assume h: "\<not> bit w 3"
    show "w AND 8 = 0"
    proof (rule bit_word_eqI)
      fix n :: nat assume "n < LENGTH(32)"
      consider "n = 0" | "n = 1" | "n = 2" | "n = 3" | "n \<ge> 4" by arith
      then show "bit (w AND 8) n \<longleftrightarrow> bit (0 :: 32 word) n"
      proof cases
        case 1 then show ?thesis by (simp add: bit_and_iff bit_simps)
      next
        case 2 then show ?thesis by (simp add: bit_and_iff bit_simps)
      next
        case 3 then show ?thesis by (simp add: bit_and_iff bit_simps)
      next
        case 4 then show ?thesis using h by (simp add: bit_and_iff)
      next
        case 5
        have "\<not> bit (8 :: 32 word) n"
          using not_bit_32_ge[where c=8 and k=4 and n=n] 5 by simp
        then show ?thesis by (simp add: bit_and_iff)
      qed
    qed
  qed
  then show ?thesis by simp
qed

lemma bits_to_rights_empty_iff:
  assumes "valid_rights_word w"
  shows "bits_to_rights w = {} \<longleftrightarrow> w = 0"
proof
  assume emp: "bits_to_rights w = {}"
  have b0: "\<not> bit w 0"
    using emp by (simp only: bits_to_rights_def bit_and_1_iff) auto
  have b1: "\<not> bit w 1"
    using emp by (simp only: bits_to_rights_def bit_and_2_iff) auto
  have b2: "\<not> bit w 2"
    using emp by (simp only: bits_to_rights_def bit_and_4_iff) auto
  have b3: "\<not> bit w 3"
    using emp by (simp only: bits_to_rights_def bit_and_8_iff) auto
  have hi: "w AND NOT 0xF = 0"
    using assms by (simp add: valid_rights_word_def)
  show "w = 0"
  proof (rule bit_word_eqI)
    fix n :: nat assume n: "n < LENGTH(32)"
    consider "n = 0" | "n = 1" | "n = 2" | "n = 3" | "n \<ge> 4" by arith
    then show "bit w n \<longleftrightarrow> bit (0 :: 32 word) n"
    proof cases
      case 1 then show ?thesis using b0 by simp
    next
      case 2 then show ?thesis using b1 by simp
    next
      case 3 then show ?thesis using b2 by simp
    next
      case 4 then show ?thesis using b3 by simp
    next
      case 5
      have nf: "\<not> bit (0xF :: 32 word) n"
        using not_bit_32_ge[where c=15 and k=4 and n=n] 5 by simp
      have n_not_f: "bit (NOT (0xF :: 32 word)) n"
        using nf n by (simp only: bit_not_iff) simp
      have "bit (w AND NOT 0xF) n = False" using arg_cong[OF hi, of "\<lambda>x. bit x n"] by simp
      then have "\<not> bit w n" using n_not_f by (simp only: bit_and_iff) simp
      then show ?thesis by simp
    qed
  qed
qed simp

lemma bits_to_rights_inter:
  "bits_to_rights (a AND b) = bits_to_rights a \<inter> bits_to_rights b"
  apply (intro set_eqI)
  subgoal for r
    by (cases r)
       (simp_all only: Read_in_bits_to_rights Write_in_bits_to_rights
          Call_in_bits_to_rights Grant_in_bits_to_rights Int_iff
          bit_and_1_iff bit_and_2_iff bit_and_4_iff bit_and_8_iff,
        simp_all add: bit_and_iff)
  done

lemma bits_to_rights_union:
  "bits_to_rights (a OR b) = bits_to_rights a \<union> bits_to_rights b"
  apply (intro set_eqI)
  subgoal for r
    by (cases r)
       (simp_all only: Read_in_bits_to_rights Write_in_bits_to_rights
          Call_in_bits_to_rights Grant_in_bits_to_rights Un_iff
          bit_and_1_iff bit_and_2_iff bit_and_4_iff bit_and_8_iff,
        simp_all add: bit_or_iff)
  done

lemma bits_to_rights_diff:
  "bits_to_rights (a AND NOT b) = bits_to_rights a - bits_to_rights b"
  apply (intro set_eqI)
  subgoal for r
    by (cases r)
       (simp_all only: Read_in_bits_to_rights Write_in_bits_to_rights
          Call_in_bits_to_rights Grant_in_bits_to_rights Diff_iff
          bit_and_1_iff bit_and_2_iff bit_and_4_iff bit_and_8_iff,
        simp_all add: bit_and_iff bit_not_iff)
  done

lemma bits_to_rights_subset_iff:
  assumes "valid_rights_word a"
  shows "bits_to_rights a \<subseteq> bits_to_rights b \<longleftrightarrow> a AND NOT b = 0"
proof -
  have va: "a AND NOT 0xF = 0" using assms by (simp add: valid_rights_word_def)
  have v: "valid_rights_word (a AND NOT b)"
    unfolding valid_rights_word_def
  proof (rule bit_word_eqI)
    fix n :: nat assume n: "n < LENGTH(32)"
    have "bit (a AND NOT 0xF) n = False" using arg_cong[OF va, of "\<lambda>w. bit w n"] by simp
    then show "bit ((a AND NOT b) AND NOT MASK_RIGHTS) n \<longleftrightarrow> bit (0 :: 32 word) n"
      using n by (auto simp: bit_and_iff bit_not_iff)
  qed
  have "bits_to_rights a \<subseteq> bits_to_rights b \<longleftrightarrow> bits_to_rights (a AND NOT b) = {}"
    by (simp add: bits_to_rights_diff)
  also have "... \<longleftrightarrow> a AND NOT b = 0"
    by (rule bits_to_rights_empty_iff[OF v])
  finally show ?thesis .
qed

lemma bits_to_rights_rw_iff:
  "w AND MASK_RW \<noteq> 0 \<longleftrightarrow> Read \<in> bits_to_rights w \<or> Write \<in> bits_to_rights w"
proof -
  have "w AND 0x3 = 0 \<longleftrightarrow> \<not> bit w 0 \<and> \<not> bit w 1"
  proof (intro iffI conjI)
    assume h: "w AND 0x3 = 0"
    show "\<not> bit w 0" using arg_cong[OF h, of "\<lambda>x. bit x 0"] by (simp add: bit_and_iff bit_simps)
    show "\<not> bit w 1" using arg_cong[OF h, of "\<lambda>x. bit x 1"] by (simp add: bit_and_iff bit_simps)
  next
    assume h: "\<not> bit w 0 \<and> \<not> bit w 1"
    show "w AND 0x3 = 0"
    proof (rule bit_word_eqI)
      fix n :: nat assume "n < LENGTH(32)"
      consider "n = 0" | "n = 1" | "n \<ge> 2" by arith
      then show "bit (w AND 0x3) n \<longleftrightarrow> bit (0 :: 32 word) n"
      proof cases
        case 1 then show ?thesis using h by (simp add: bit_and_iff bit_simps)
      next
        case 2 then show ?thesis using h by (simp add: bit_and_iff bit_simps)
      next
        case 3
        have "\<not> bit (0x3 :: 32 word) n"
          using not_bit_32_ge[where c=3 and k=2 and n=n] 3 by simp
        then show ?thesis by (simp add: bit_and_iff)
      qed
    qed
  qed
  then show ?thesis by (simp add: bit_and_1_iff bit_and_1_eq_1 bit_and_2_iff)
qed

lemma bits_to_rights_wc_iff:
  "w AND MASK_WC \<noteq> 0 \<longleftrightarrow> Write \<in> bits_to_rights w \<or> Call \<in> bits_to_rights w"
proof -
  have "w AND 0x6 = 0 \<longleftrightarrow> \<not> bit w 1 \<and> \<not> bit w 2"
  proof (intro iffI conjI)
    assume h: "w AND 0x6 = 0"
    show "\<not> bit w 1" using arg_cong[OF h, of "\<lambda>x. bit x 1"] by (simp add: bit_and_iff bit_simps)
    show "\<not> bit w 2" using arg_cong[OF h, of "\<lambda>x. bit x 2"] by (simp add: bit_and_iff bit_simps)
  next
    assume h: "\<not> bit w 1 \<and> \<not> bit w 2"
    show "w AND 0x6 = 0"
    proof (rule bit_word_eqI)
      fix n :: nat assume "n < LENGTH(32)"
      consider "n = 0" | "n = 1" | "n = 2" | "n \<ge> 3" by arith
      then show "bit (w AND 0x6) n \<longleftrightarrow> bit (0 :: 32 word) n"
      proof cases
        case 1 then show ?thesis by (simp add: bit_and_iff bit_simps)
      next
        case 2 then show ?thesis using h by (simp add: bit_and_iff bit_simps)
      next
        case 3 then show ?thesis using h by (simp add: bit_and_iff bit_simps)
      next
        case 4
        have "\<not> bit (0x6 :: 32 word) n"
          using not_bit_32_ge[where c=6 and k=3 and n=n] 4 by simp
        then show ?thesis by (simp add: bit_and_iff)
      qed
    qed
  qed
  then show ?thesis by (simp add: bit_and_2_iff bit_and_4_iff)
qed

lemma valid_rights_word_and [simp]:
  "valid_rights_word a \<Longrightarrow> valid_rights_word (a AND b)"
  "valid_rights_word b \<Longrightarrow> valid_rights_word (a AND b)"
proof -
  assume va: "valid_rights_word a"
  have ha: "a AND NOT MASK_RIGHTS = 0" using va by (simp add: valid_rights_word_def)
  show "valid_rights_word (a AND b)"
    unfolding valid_rights_word_def
    by (rule bit_word_eqI)
       (use arg_cong[OF ha, of "\<lambda>w. bit w _"] in \<open>auto simp: bit_and_iff bit_not_iff\<close>)
next
  assume vb: "valid_rights_word b"
  have hb: "b AND NOT MASK_RIGHTS = 0" using vb by (simp add: valid_rights_word_def)
  show "valid_rights_word (a AND b)"
    unfolding valid_rights_word_def
    by (rule bit_word_eqI)
       (use arg_cong[OF hb, of "\<lambda>w. bit w _"] in \<open>auto simp: bit_and_iff bit_not_iff\<close>)
qed

lemma valid_rights_word_or [simp]:
  assumes "valid_rights_word a" "valid_rights_word b"
  shows "valid_rights_word (a OR b)"
proof -
  have ha: "a AND NOT MASK_RIGHTS = 0" and hb: "b AND NOT MASK_RIGHTS = 0"
    using assms by (simp_all add: valid_rights_word_def)
  show ?thesis
    unfolding valid_rights_word_def
    by (rule bit_word_eqI)
       (use arg_cong[OF ha, of "\<lambda>w. bit w _"] arg_cong[OF hb, of "\<lambda>w. bit w _"]
        in \<open>auto simp: bit_and_iff bit_or_iff bit_not_iff\<close>)
qed

lemma valid_rights_word_zero [simp]: "valid_rights_word 0"
  unfolding valid_rights_word_def by simp

lemma valid_rights_word_4 [simp]: "valid_rights_word 4"
  unfolding valid_rights_word_def by simp

lemma valid_rights_word_diff [simp]:
  assumes "valid_rights_word a"
  shows "valid_rights_word (a AND NOT b)"
proof -
  have ha: "a AND NOT MASK_RIGHTS = 0" using assms by (simp add: valid_rights_word_def)
  show ?thesis
    unfolding valid_rights_word_def
    by (rule bit_word_eqI)
       (use arg_cong[OF ha, of "\<lambda>w. bit w _"] in \<open>auto simp: bit_and_iff bit_not_iff\<close>)
qed

definition bits_to_label :: "(nat \<Rightarrow> string) \<Rightarrow> 64 word \<Rightarrow> label" where
  "bits_to_label ln w \<equiv> {ln i | i. i < 64 \<and> bit w i}"

lemma bits_to_label_0 [simp]: "bits_to_label ln 0 = {}"
  by (simp add: bits_to_label_def)

lemma bits_to_label_or:
  "bits_to_label ln (a OR b) = bits_to_label ln a \<union> bits_to_label ln b"
  by (auto simp: bits_to_label_def bit_or_iff)

lemma bits_to_label_subset_iff:
  assumes inj: "inj_on ln {..<64}"
  shows "bits_to_label ln a \<subseteq> bits_to_label ln b \<longleftrightarrow> a AND NOT b = 0"
proof
  assume sub: "bits_to_label ln a \<subseteq> bits_to_label ln b"
  show "a AND NOT b = 0"
  proof (rule bit_word_eqI)
    fix n :: nat assume n: "n < LENGTH(64)"
    have n64: "n < 64" using n by simp
    have "bit a n \<Longrightarrow> bit b n"
    proof -
      assume ha: "bit a n"
      have "ln n \<in> bits_to_label ln a" using n64 ha by (auto simp: bits_to_label_def)
      then have "ln n \<in> bits_to_label ln b" using sub by blast
      then obtain j where j: "j < 64" "bit b j" "ln j = ln n"
        by (auto simp: bits_to_label_def)
      have "j = n" using inj j(1,3) n64 unfolding inj_on_def by simp
      then show "bit b n" using j(2) by simp
    qed
    then show "bit (a AND NOT b) n \<longleftrightarrow> bit (0 :: 64 word) n"
      using n64 by (auto simp: bit_and_iff bit_not_iff)
  qed
next
  assume h: "a AND NOT b = 0"
  show "bits_to_label ln a \<subseteq> bits_to_label ln b"
  proof
    fix x assume "x \<in> bits_to_label ln a"
    then obtain i where i: "i < 64" "bit a i" "x = ln i"
      by (auto simp: bits_to_label_def)
    have "bit (a AND NOT b) i = False" using arg_cong[OF h, of "\<lambda>w. bit w i"] by simp
    then have "bit b i" using i(1,2) by (simp add: bit_and_iff bit_not_iff)
    then show "x \<in> bits_to_label ln b" using i(1,3) by (auto simp: bits_to_label_def)
  qed
qed

definition to_kind :: "32 signed word \<Rightarrow> obj_kind" where
  "to_kind k \<equiv>
    if k = AGENTIC_KIND_BUFFER then Buffer
    else if k = AGENTIC_KIND_STORE then Store
    else if k = AGENTIC_KIND_TOOL then Tool
    else Sanitiser"

definition valid_kind_word :: "32 signed word \<Rightarrow> bool" where
  "valid_kind_word k \<equiv> k \<in> {AGENTIC_KIND_BUFFER, AGENTIC_KIND_STORE, AGENTIC_KIND_TOOL, AGENTIC_KIND_SANITISER}"

lemma to_kind_simps [simp]:
  "to_kind AGENTIC_KIND_BUFFER = Buffer"
  "to_kind AGENTIC_KIND_STORE = Store"
  "to_kind AGENTIC_KIND_TOOL = Tool"
  "to_kind AGENTIC_KIND_SANITISER = Sanitiser"
  by (simp_all add: to_kind_def AGENTIC_KIND_BUFFER_def AGENTIC_KIND_STORE_def
      AGENTIC_KIND_TOOL_def AGENTIC_KIND_SANITISER_def)

definition to_clearance :: "(nat \<Rightarrow> string) \<Rightarrow> obj_kind \<Rightarrow> 64 word \<Rightarrow> clearance" where
  "to_clearance ln k c \<equiv>
    if k = Sanitiser \<or> c = -1 then None else Some (bits_to_label ln c)"

definition to_server :: "(32 word \<Rightarrow> pd_id) \<Rightarrow> 32 word \<Rightarrow> pd_id option" where
  "to_server pn srv \<equiv> if srv = 0xFFFFFFFF then None else Some (pn srv)"

lemma admits_word_iff:
  assumes inj: "inj_on ln {..<64}"
    and k: "valid_kind_word kw"
    and san: "to_kind kw = Sanitiser \<longrightarrow> cw = -1"
  shows "((\<not> (to_kind kw = Buffer \<or> to_kind kw = Store) \<or> tw AND NOT lw = 0) \<and> tw AND NOT cw = 0)
         \<longleftrightarrow> admits \<lparr>o_name = nm, o_kind = to_kind kw, o_label = bits_to_label ln lw,
                     o_clearance = to_clearance ln (to_kind kw) cw, o_external = ex,
                     o_contents = ct, o_response = rp, o_server = sv, o_sink = sk,
                     o_filter = fl, o_mapped = mp, o_badges = bg, o_queue = q,
                     o_inflight = infl, o_received = rc\<rparr> (bits_to_label ln tw)"
proof -
  have m1: "tw AND NOT (-1 :: 64 word) = 0" by simp
  show ?thesis
    using san
    by (cases "to_kind kw")
       (auto simp: admits_def eff_clearance_def to_clearance_def bits_to_label_subset_iff[OF inj] m1)
qed

section \<open>3. Configuration mapping and state abstraction relation\<close>

record c_cfg =
  c_pd_name  :: "32 word \<Rightarrow> pd_id"
  c_obj_name :: "32 word \<Rightarrow> obj_id"
  c_lbl_name :: "nat \<Rightarrow> string"

definition c_cfg_ok :: "c_cfg \<Rightarrow> bool" where
  "c_cfg_ok cfg \<equiv>
    inj_on (c_pd_name cfg) {pd. pd < 16} \<and>
    (\<forall>pd < (16 :: 32 word). c_pd_name cfg pd \<noteq> monitor_pd) \<and>
    inj_on (c_obj_name cfg) {ob. ob < 32} \<and>
    inj_on (c_lbl_name cfg) {..<64}"

abbreviation pd_cnt :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word" where
  "pd_cnt s m \<equiv> pd_count_C (heap_agentic_monitor_C s m)"

abbreviation obj_cnt :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word" where
  "obj_cnt s m \<equiv> object_count_C (heap_agentic_monitor_C s m)"

abbreviation get_c_pd :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> agentic_pd_C" where
  "get_c_pd s m pd \<equiv> heap_agentic_pd_C s (pd_ptr m pd)"

abbreviation get_c_obj :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> agentic_object_C" where
  "get_c_obj s m ob \<equiv> heap_agentic_object_C s (obj_ptr m ob)"

abbreviation get_c_cap ::
  "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> agentic_cap_C" where
  "get_c_cap s m pd sl \<equiv> heap_agentic_cap_C s (cap_ptr m pd sl)"

definition cap_matches ::
  "c_cfg \<Rightarrow> monitor_state \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> agentic_cap_C \<Rightarrow> cap \<Rightarrow> bool" where
  "cap_matches cfg st pd sl cc ac \<equiv>
    c_holder ac = c_pd_name cfg pd \<and>
    c_slot ac = unat sl \<and>
    c_obj ac = c_obj_name cfg (object_C cc) \<and>
    c_rights ac = bits_to_rights (rights_C cc) \<and>
    c_issued ac = bits_to_rights (issued_C cc) \<and>
    c_badge ac = (if badge_C cc = 0 then None else Some (unat (badge_C cc))) \<and>
    c_parent ac = m_originals st (c_obj ac)"

definition queue_has_write :: "monitor_state \<Rightarrow> bool" where
  "queue_has_write st \<equiv>
    \<forall>oid ob b sender dat.
      m_objects st oid = Some ob \<and> (b, sender, dat) \<in> set (o_queue ob) \<longrightarrow>
        has_badge_right st oid b Write"

definition slot_order :: "monitor_state \<Rightarrow> bool" where
  "slot_order st \<equiv>
    \<forall>cid1 c1 cid2 c2.
      m_caps st cid1 = Some c1 \<and> m_caps st cid2 = Some c2 \<and>
      c_holder c1 = c_holder c2 \<and> c_holder c1 \<noteq> monitor_pd \<longrightarrow>
      (cid1 < cid2 \<longleftrightarrow> c_slot c1 < c_slot c2)"

definition base_state_rel :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "base_state_rel cfg m s st \<equiv>
    mon_valid s m \<and>
    c_cfg_ok cfg \<and>
    base_inv st \<and>
    queue_has_write st \<and>
    slot_order st \<and>
    pd_cnt s m \<le> 16 \<and>
    obj_cnt s m \<le> 32 \<and>
    dom (m_pds st) = insert monitor_pd (c_pd_name cfg ` {pd. pd < pd_cnt s m}) \<and>
    dom (m_objects st) = c_obj_name cfg ` {ob. ob < obj_cnt s m} \<and>
    (\<forall>pd < pd_cnt s m.
      let p = get_c_pd s m pd; ps = phantom_machine_state_'' s in
      slots_C p \<le> 64 \<and>
      suspensions_C p = 0 \<and>
      failed_C p = 0 \<and>
      plat_running ps pd \<and>
      (\<exists>ap. m_pds st (c_pd_name cfg pd) = Some ap \<and>
        p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C p) \<and>
        p_slots ap = unat (slots_C p) \<and>
        p_running ap)) \<and>
    (\<forall>ob < obj_cnt s m.
      let obc = get_c_obj s m ob; ps = phantom_machine_state_'' s in
      valid_kind_word (kind_C obc) \<and>
      (to_kind (kind_C obc) = Sanitiser \<longrightarrow> clearance_C obc = -1) \<and>
      (server_C obc = 0xFFFFFFFF \<or> server_C obc < pd_cnt s m) \<and>
      (\<forall>pd. pd_cnt s m \<le> pd \<and> pd < 16 \<longrightarrow> mapped_C obc.[unat pd] = 0) \<and>
      (\<exists>ao. m_objects st (c_obj_name cfg ob) = Some ao \<and>
        o_kind ao = to_kind (kind_C obc) \<and>
        o_label ao = bits_to_label (c_lbl_name cfg) (label_C obc) \<and>
        o_clearance ao = to_clearance (c_lbl_name cfg) (to_kind (kind_C obc)) (clearance_C obc) \<and>
        o_server ao = to_server (c_pd_name cfg) (server_C obc) \<and>
        o_contents ao = plat_contents ps ob \<and>
        o_queue ao = plat_queue ps ob \<and>
        o_inflight ao = plat_inflight ps ob \<and>
        (\<forall>pd < pd_cnt s m. c_pd_name cfg pd \<in> o_mapped ao \<longleftrightarrow> mapped_C obc.[unat pd] \<noteq> 0) \<and>
        (\<forall>b. 1 \<le> b \<and> b \<le> 255 \<longrightarrow> (b \<in> o_badges ao \<longleftrightarrow> badge_used_C obc.[b] \<noteq> 0)) \<and>
        o_badges ao \<subseteq> {1..255})) \<and>
    (\<forall>pd < pd_cnt s m. \<forall>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<longrightarrow>
      (let cc = get_c_cap s m pd sl in
       object_C cc < obj_cnt s m \<and>
       valid_rights_word (rights_C cc) \<and>
       valid_rights_word (issued_C cc) \<and>
       badge_C cc \<le> 255 \<and>
       (live_C cc \<noteq> 0 \<longrightarrow>
         ((badge_C cc = 0) \<longleftrightarrow>
           to_kind (kind_C (get_c_obj s m (object_C cc))) \<in> {Buffer, Store}) \<and>
         (\<exists>cid ac. m_caps st cid = Some ac \<and> cap_matches cfg st pd sl cc ac)))) \<and>
    (\<forall>cid ac. m_caps st cid = Some ac \<and> c_holder ac \<noteq> monitor_pd \<longrightarrow>
      (\<exists>pd < pd_cnt s m. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
        live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
        cap_matches cfg st pd sl (get_c_cap s m pd sl) ac))"

definition state_rel :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "state_rel cfg m s st \<equiv> base_state_rel cfg m s st \<and> inv_flow_admissible st"

lemma state_rel_base: "state_rel cfg m s st \<Longrightarrow> base_state_rel cfg m s st"
  and state_rel_flow: "state_rel cfg m s st \<Longrightarrow> inv_flow_admissible st"
  unfolding state_rel_def by simp_all

lemma state_rel_core_inv: "state_rel cfg m s st \<Longrightarrow> core_inv st"
  unfolding state_rel_def base_state_rel_def core_inv_def by simp

lemma base_state_rel_parts:
  assumes "base_state_rel cfg m s st"
  shows "mon_valid s m"
    and "c_cfg_ok cfg"
    and "base_inv st"
    and "queue_has_write st"
    and "slot_order st"
    and "pd_cnt s m \<le> 16"
    and "obj_cnt s m \<le> 32"
    and "dom (m_pds st) = insert monitor_pd (c_pd_name cfg ` {pd. pd < pd_cnt s m})"
    and "dom (m_objects st) = c_obj_name cfg ` {ob. ob < obj_cnt s m}"
  using assms unfolding base_state_rel_def by simp_all

lemma base_state_rel_pdD:
  assumes "base_state_rel cfg m s st" "pd < pd_cnt s m"
  shows "slots_C (get_c_pd s m pd) \<le> 64"
    and "suspensions_C (get_c_pd s m pd) = 0"
    and "failed_C (get_c_pd s m pd) = 0"
    and "plat_running (phantom_machine_state_'' s) pd"
    and "\<exists>ap. m_pds st (c_pd_name cfg pd) = Some ap \<and>
           p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd)) \<and>
           p_slots ap = unat (slots_C (get_c_pd s m pd)) \<and>
           p_running ap"
proof -
  have P: "\<forall>pd < pd_cnt s m.
    let p = get_c_pd s m pd; ps = phantom_machine_state_'' s in
    slots_C p \<le> 64 \<and> suspensions_C p = 0 \<and> failed_C p = 0 \<and> plat_running ps pd \<and>
    (\<exists>ap. m_pds st (c_pd_name cfg pd) = Some ap \<and>
      p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C p) \<and>
      p_slots ap = unat (slots_C p) \<and> p_running ap)"
    using assms(1) unfolding base_state_rel_def by simp
  from P[rule_format, OF assms(2)] show
    "slots_C (get_c_pd s m pd) \<le> 64"
    "suspensions_C (get_c_pd s m pd) = 0"
    "failed_C (get_c_pd s m pd) = 0"
    "plat_running (phantom_machine_state_'' s) pd"
    "\<exists>ap. m_pds st (c_pd_name cfg pd) = Some ap \<and>
      p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd)) \<and>
      p_slots ap = unat (slots_C (get_c_pd s m pd)) \<and> p_running ap"
    by (simp_all add: Let_def)
qed

lemma base_state_rel_objD:
  assumes "base_state_rel cfg m s st" "ob < obj_cnt s m"
  shows "valid_kind_word (kind_C (get_c_obj s m ob))"
    and "to_kind (kind_C (get_c_obj s m ob)) = Sanitiser \<longrightarrow> clearance_C (get_c_obj s m ob) = -1"
    and "server_C (get_c_obj s m ob) = 0xFFFFFFFF \<or> server_C (get_c_obj s m ob) < pd_cnt s m"
    and "\<forall>pd. pd_cnt s m \<le> pd \<and> pd < 16 \<longrightarrow> mapped_C (get_c_obj s m ob).[unat pd] = 0"
    and "\<exists>ao. m_objects st (c_obj_name cfg ob) = Some ao \<and>
           o_kind ao = to_kind (kind_C (get_c_obj s m ob)) \<and>
           o_label ao = bits_to_label (c_lbl_name cfg) (label_C (get_c_obj s m ob)) \<and>
           o_clearance ao = to_clearance (c_lbl_name cfg) (to_kind (kind_C (get_c_obj s m ob))) (clearance_C (get_c_obj s m ob)) \<and>
           o_server ao = to_server (c_pd_name cfg) (server_C (get_c_obj s m ob)) \<and>
           o_contents ao = plat_contents (phantom_machine_state_'' s) ob \<and>
           o_queue ao = plat_queue (phantom_machine_state_'' s) ob \<and>
           o_inflight ao = plat_inflight (phantom_machine_state_'' s) ob \<and>
           (\<forall>pd < pd_cnt s m. c_pd_name cfg pd \<in> o_mapped ao \<longleftrightarrow> mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0) \<and>
           (\<forall>b. 1 \<le> b \<and> b \<le> 255 \<longrightarrow> (b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0)) \<and>
           o_badges ao \<subseteq> {1..255}"
proof -
  have P: "\<forall>ob < obj_cnt s m.
    let obc = get_c_obj s m ob; ps = phantom_machine_state_'' s in
    valid_kind_word (kind_C obc) \<and>
    (to_kind (kind_C obc) = Sanitiser \<longrightarrow> clearance_C obc = -1) \<and>
    (server_C obc = 0xFFFFFFFF \<or> server_C obc < pd_cnt s m) \<and>
    (\<forall>pd. pd_cnt s m \<le> pd \<and> pd < 16 \<longrightarrow> mapped_C obc.[unat pd] = 0) \<and>
    (\<exists>ao. m_objects st (c_obj_name cfg ob) = Some ao \<and>
      o_kind ao = to_kind (kind_C obc) \<and>
      o_label ao = bits_to_label (c_lbl_name cfg) (label_C obc) \<and>
      o_clearance ao = to_clearance (c_lbl_name cfg) (to_kind (kind_C obc)) (clearance_C obc) \<and>
      o_server ao = to_server (c_pd_name cfg) (server_C obc) \<and>
      o_contents ao = plat_contents ps ob \<and>
      o_queue ao = plat_queue ps ob \<and>
      o_inflight ao = plat_inflight ps ob \<and>
      (\<forall>pd < pd_cnt s m. c_pd_name cfg pd \<in> o_mapped ao \<longleftrightarrow> mapped_C obc.[unat pd] \<noteq> 0) \<and>
      (\<forall>b. 1 \<le> b \<and> b \<le> 255 \<longrightarrow> (b \<in> o_badges ao \<longleftrightarrow> badge_used_C obc.[b] \<noteq> 0)) \<and>
      o_badges ao \<subseteq> {1..255})"
    using assms(1) unfolding base_state_rel_def by simp
  from P[rule_format, OF assms(2)] show
    "valid_kind_word (kind_C (get_c_obj s m ob))"
    "to_kind (kind_C (get_c_obj s m ob)) = Sanitiser \<longrightarrow> clearance_C (get_c_obj s m ob) = -1"
    "server_C (get_c_obj s m ob) = 0xFFFFFFFF \<or> server_C (get_c_obj s m ob) < pd_cnt s m"
    "\<forall>pd. pd_cnt s m \<le> pd \<and> pd < 16 \<longrightarrow> mapped_C (get_c_obj s m ob).[unat pd] = 0"
    "\<exists>ao. m_objects st (c_obj_name cfg ob) = Some ao \<and>
       o_kind ao = to_kind (kind_C (get_c_obj s m ob)) \<and>
       o_label ao = bits_to_label (c_lbl_name cfg) (label_C (get_c_obj s m ob)) \<and>
       o_clearance ao = to_clearance (c_lbl_name cfg) (to_kind (kind_C (get_c_obj s m ob))) (clearance_C (get_c_obj s m ob)) \<and>
       o_server ao = to_server (c_pd_name cfg) (server_C (get_c_obj s m ob)) \<and>
       o_contents ao = plat_contents (phantom_machine_state_'' s) ob \<and>
       o_queue ao = plat_queue (phantom_machine_state_'' s) ob \<and>
       o_inflight ao = plat_inflight (phantom_machine_state_'' s) ob \<and>
       (\<forall>pd < pd_cnt s m. c_pd_name cfg pd \<in> o_mapped ao \<longleftrightarrow> mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0) \<and>
       (\<forall>b. 1 \<le> b \<and> b \<le> 255 \<longrightarrow> (b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0)) \<and>
       o_badges ao \<subseteq> {1..255}"
    by (simp_all add: Let_def)
qed

lemma base_state_rel_capD:
  assumes "base_state_rel cfg m s st" "pd < pd_cnt s m" "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)"
  shows "object_C (get_c_cap s m pd sl) < obj_cnt s m"
    and "valid_rights_word (rights_C (get_c_cap s m pd sl))"
    and "valid_rights_word (issued_C (get_c_cap s m pd sl))"
    and "badge_C (get_c_cap s m pd sl) \<le> 255"
    and "live_C (get_c_cap s m pd sl) \<noteq> 0 \<longrightarrow>
           ((badge_C (get_c_cap s m pd sl) = 0) \<longleftrightarrow>
             to_kind (kind_C (get_c_obj s m (object_C (get_c_cap s m pd sl)))) \<in> {Buffer, Store}) \<and>
           (\<exists>cid ac. m_caps st cid = Some ac \<and> cap_matches cfg st pd sl (get_c_cap s m pd sl) ac)"
proof -
  have P: "\<forall>pd < pd_cnt s m. \<forall>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<longrightarrow>
    (let cc = get_c_cap s m pd sl in
     object_C cc < obj_cnt s m \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and>
     badge_C cc \<le> 255 \<and>
     (live_C cc \<noteq> 0 \<longrightarrow>
       ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj s m (object_C cc))) \<in> {Buffer, Store}) \<and>
       (\<exists>cid ac. m_caps st cid = Some ac \<and> cap_matches cfg st pd sl cc ac)))"
    using assms(1) unfolding base_state_rel_def by simp
  from P[rule_format, OF assms(2) conjI[OF assms(3,4)]] show
    "object_C (get_c_cap s m pd sl) < obj_cnt s m"
    "valid_rights_word (rights_C (get_c_cap s m pd sl))"
    "valid_rights_word (issued_C (get_c_cap s m pd sl))"
    "badge_C (get_c_cap s m pd sl) \<le> 255"
    "live_C (get_c_cap s m pd sl) \<noteq> 0 \<longrightarrow>
       ((badge_C (get_c_cap s m pd sl) = 0) \<longleftrightarrow>
         to_kind (kind_C (get_c_obj s m (object_C (get_c_cap s m pd sl)))) \<in> {Buffer, Store}) \<and>
       (\<exists>cid ac. m_caps st cid = Some ac \<and> cap_matches cfg st pd sl (get_c_cap s m pd sl) ac)"
    by (simp_all add: Let_def)
qed

lemma base_state_rel_caps_revD:
  assumes "base_state_rel cfg m s st" "m_caps st cid = Some ac" "c_holder ac \<noteq> monitor_pd"
  shows "\<exists>pd < pd_cnt s m. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
           live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
           cap_matches cfg st pd sl (get_c_cap s m pd sl) ac"
proof -
  have P: "\<forall>cid ac. m_caps st cid = Some ac \<and> c_holder ac \<noteq> monitor_pd \<longrightarrow>
    (\<exists>pd < pd_cnt s m. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
      live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
      cap_matches cfg st pd sl (get_c_cap s m pd sl) ac)"
    using assms(1) unfolding base_state_rel_def by (elim conjE) assumption
  from P[rule_format, OF conjI[OF assms(2,3)]] show ?thesis .
qed

section \<open>4. Pure helper specifications\<close>

lemma is_memory'_spec:
  assumes "mon_valid s m" "ob < 32"
  shows "is_memory' (obj_ptr m ob) \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> r = (if to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store} then 1 else 0) \<rbrace>"
  unfolding is_memory'_def
  apply runs_to_vcg
  using mon_validD(4)[OF assms]
  by (auto simp: to_kind_def AGENTIC_KIND_BUFFER_def
      AGENTIC_KIND_STORE_def AGENTIC_KIND_TOOL_def AGENTIC_KIND_SANITISER_def split: if_splits)

lemma admits'_spec:
  assumes "base_state_rel cfg m s st" "ob < obj_cnt s m"
    and "m_objects st (c_obj_name cfg ob) = Some ao"
  shows "admits' (obj_ptr m ob) tw \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow> admits ao (bits_to_label (c_lbl_name cfg) tw)) \<rbrace>"
proof -
  have mv: "mon_valid s m" and oc: "obj_cnt s m \<le> 32" and cok: "c_cfg_ok cfg"
    using base_state_rel_parts[OF assms(1)] by simp_all
  have ob32: "ob < 32" using assms(2) oc by simp
  have vk: "valid_kind_word (kind_C (get_c_obj s m ob))"
    and san: "to_kind (kind_C (get_c_obj s m ob)) = Sanitiser \<longrightarrow> clearance_C (get_c_obj s m ob) = -1"
    using base_state_rel_objD[OF assms(1,2)] by simp_all
  obtain ao' where ao': "m_objects st (c_obj_name cfg ob) = Some ao'"
    and kind: "o_kind ao' = to_kind (kind_C (get_c_obj s m ob))"
    and lbl: "o_label ao' = bits_to_label (c_lbl_name cfg) (label_C (get_c_obj s m ob))"
    and clr: "o_clearance ao' = to_clearance (c_lbl_name cfg) (to_kind (kind_C (get_c_obj s m ob))) (clearance_C (get_c_obj s m ob))"
    using base_state_rel_objD(5)[OF assms(1,2)] by blast
  have [simp]: "ao' = ao" using ao' assms(3) by simp
  have inj: "inj_on (c_lbl_name cfg) {..<64}" using cok unfolding c_cfg_ok_def by simp
  show ?thesis
    unfolding admits'_def
    supply is_memory'_spec[OF mv ob32, runs_to_vcg]
    apply runs_to_vcg
    using mon_validD(4)[OF mv ob32] vk san kind lbl clr inj
    apply (auto simp: admits_def eff_clearance_def to_clearance_def bits_to_label_subset_iff)
    done
qed

lemma valid_rights'_spec:
  "valid_rights' rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow> (rs \<noteq> 0 \<and> valid_rights_word rs)) \<rbrace>"
  unfolding valid_rights'_def
  by runs_to_vcg (auto simp: mask_consts_eq valid_rights_word_def)

lemma must_wait'_spec:
  assumes "mon_valid s m" "ob < 32"
  shows "must_wait' (obj_ptr m ob) removed \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow>
        to_kind (kind_C (get_c_obj s m ob)) \<notin> {Buffer, Store} \<and> removed AND MASK_WC \<noteq> 0) \<rbrace>"
  unfolding must_wait'_def
  supply is_memory'_spec[OF assms, runs_to_vcg]
  by runs_to_vcg (auto simp: mask_consts_eq)

lemma valid_slot'_spec:
  assumes "mon_valid s m" "pd_cnt s m \<le> 16"
    and "\<forall>pd < pd_cnt s m. slots_C (get_c_pd s m pd) \<le> 64"
  shows "valid_slot' m pd sl \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow>
        pd < pd_cnt s m \<and> 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
        live_C (get_c_cap s m pd sl) \<noteq> 0) \<rbrace>"
  unfolding valid_slot'_def
  using assms
  by runs_to_vcg (auto dest!: mon_validD simp: unat_arith_simps)

section \<open>4b. Platform boundary and reply specifications\<close>

lemma reply'_spec:
  "reply' st v \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = word_of_int st \<and> value_C r = v \<rbrace>"
  unfolding reply'_def by runs_to_vcg

lemma agentic_plat_suspend'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_suspend' pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_suspend'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_resume'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_resume' pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_resume'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_install'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_install' holder sl ob rs b \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s \<rbrace>"
  using assms unfolding agentic_plat_install'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_revoke'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_revoke' holder sl \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s \<rbrace>"
  using assms unfolding agentic_plat_revoke'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_narrow'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_narrow' holder sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s \<rbrace>"
  using assms unfolding agentic_plat_narrow'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_cut_off'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_cut_off' holder sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s \<rbrace>"
  using assms unfolding agentic_plat_cut_off'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_map'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_map' pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_map pd ob rs (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_map'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_unmap'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_unmap' pd ob \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_unmap pd ob (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_unmap'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_wipe'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_wipe' ob \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_wipe ob (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_wipe'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_ask_server'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_ask_server' ep b dr ab \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_ask_server ep b (dr \<noteq> 0) (ab \<noteq> 0) (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_ask_server'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_suspend'_gen:
  "agentic_plat_suspend' pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s) \<rbrace>"
  unfolding agentic_plat_suspend'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_resume'_gen:
  "agentic_plat_resume' pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s) \<rbrace>"
  unfolding agentic_plat_resume'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_install'_gen:
  "agentic_plat_install' holder sl ob rs b \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<or> r = 0) \<and> s' = s \<rbrace>"
  unfolding agentic_plat_install'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_revoke'_gen:
  "agentic_plat_revoke' holder sl \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<or> r = 0) \<and> s' = s \<rbrace>"
  unfolding agentic_plat_revoke'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_narrow'_gen:
  "agentic_plat_narrow' holder sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<or> r = 0) \<and> s' = s \<rbrace>"
  unfolding agentic_plat_narrow'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_cut_off'_gen:
  "agentic_plat_cut_off' holder sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<or> r = 0) \<and> s' = s \<rbrace>"
  unfolding agentic_plat_cut_off'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_map'_gen:
  "agentic_plat_map' pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_map pd ob rs (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s) \<rbrace>"
  unfolding agentic_plat_map'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_unmap'_gen:
  "agentic_plat_unmap' pd ob \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_unmap pd ob (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s) \<rbrace>"
  unfolding agentic_plat_unmap'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_wipe'_gen:
  "agentic_plat_wipe' ob \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_wipe ob (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s) \<rbrace>"
  unfolding agentic_plat_wipe'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_ask_server'_gen:
  "agentic_plat_ask_server' ep b dr ab \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_ask_server ep b (dr \<noteq> 0) (ab \<noteq> 0) (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s) \<rbrace>"
  unfolding agentic_plat_ask_server'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma plat_ok_updates [simp]:
  "plat_ok (plat_do_suspend pd ps) = plat_ok ps"
  "plat_ok (plat_do_resume pd ps) = plat_ok ps"
  "plat_ok (plat_do_map pd ob rs ps) = plat_ok ps"
  "plat_ok (plat_do_unmap pd ob ps) = plat_ok ps"
  "plat_ok (plat_do_wipe ob ps) = plat_ok ps"
  "plat_ok (plat_do_ask_server ep b dr ab ps) = plat_ok ps"
  by (simp_all add: plat_do_suspend_def plat_do_resume_def plat_do_map_def
      plat_do_unmap_def plat_do_wipe_def plat_do_ask_server_def)

section \<open>5. Split-heap scalar frames and stateful helper specifications\<close>

lemma monitor_scalar_frames [simp]:
  "pd_count_C (heap_agentic_monitor_C (heap_agentic_cap_C_update f s) m) = pd_cnt s m"
  "object_count_C (heap_agentic_monitor_C (heap_agentic_cap_C_update f s) m) = obj_cnt s m"
  "pd_count_C (heap_agentic_monitor_C (heap_agentic_object_C_update g s) m) = pd_cnt s m"
  "object_count_C (heap_agentic_monitor_C (heap_agentic_object_C_update g s) m) = obj_cnt s m"
  "pd_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_pd_C_update h s) m) = pd_cnt s m"
  "object_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_pd_C_update h s) m) = obj_cnt s m"
  "pd_count_C (heap_agentic_monitor_C (phantom_machine_state_''_update k s) m) = pd_cnt s m"
  "object_count_C (heap_agentic_monitor_C (phantom_machine_state_''_update k s) m) = obj_cnt s m"
  by (simp_all add: heap_agentic_monitor_C_def)

lemma pd_scalar_frames [simp]:
  "taint_C (heap_agentic_pd_C (heap_agentic_cap_C_update f s) p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (heap_agentic_pd_C (heap_agentic_cap_C_update f s) p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (heap_agentic_pd_C (heap_agentic_cap_C_update f s) p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (heap_agentic_pd_C (heap_agentic_cap_C_update f s) p) = failed_C (heap_agentic_pd_C s p)"
  "taint_C (heap_agentic_pd_C (heap_agentic_object_C_update g s) p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (heap_agentic_pd_C (heap_agentic_object_C_update g s) p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (heap_agentic_pd_C (heap_agentic_object_C_update g s) p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (heap_agentic_pd_C (heap_agentic_object_C_update g s) p) = failed_C (heap_agentic_pd_C s p)"
  "taint_C (heap_agentic_pd_C (phantom_machine_state_''_update k s) p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (heap_agentic_pd_C (phantom_machine_state_''_update k s) p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (heap_agentic_pd_C (phantom_machine_state_''_update k s) p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (heap_agentic_pd_C (phantom_machine_state_''_update k s) p) = failed_C (heap_agentic_pd_C s p)"
  by (simp_all add: heap_agentic_pd_C_def)

lemma typ_uinfo_mon_ne_pd [simp]:
  "typ_uinfo_t TYPE(agentic_monitor_C) \<noteq> typ_uinfo_t TYPE(agentic_pd_C)"
  "typ_uinfo_t TYPE(agentic_pd_C) \<noteq> typ_uinfo_t TYPE(agentic_monitor_C)"
proof -
  have "size_td (typ_uinfo_t TYPE(agentic_monitor_C)) \<noteq> size_td (typ_uinfo_t TYPE(agentic_pd_C))"
    by (simp add: typ_uinfo_t_def export_uinfo_size agentic_monitor_C_size_of agentic_pd_C_size_of)
  then show "typ_uinfo_t TYPE(agentic_monitor_C) \<noteq> typ_uinfo_t TYPE(agentic_pd_C)"
    and "typ_uinfo_t TYPE(agentic_pd_C) \<noteq> typ_uinfo_t TYPE(agentic_monitor_C)"
    by auto
qed

lemma merge_addr_agentic_pd_C [simp]:
  "merge_addressable_fields (old :: agentic_pd_C) new = caps_C_update (\<lambda>_. caps_C old) new"
proof -
  have fg: "fg_cons caps_C (caps_C_update \<circ> (\<lambda>x _. x))"
    by (simp add: fg_cons_def comp_def)
  show ?thesis
    by (simp add: open_types.addressable_fields_def \<T>_def typ_uinfo_t_def[symmetric]
        field_ti_def fl_Some_simps(11) merge_ti_list_def fg comp_def)
qed

lemma merge_addr_agentic_monitor_C [simp]:
  "merge_addressable_fields (old :: agentic_monitor_C) new =
     objects_C_update (\<lambda>_. objects_C old) (pds_C_update (\<lambda>_. pds_C old) new)"
proof -
  have fg_p: "fg_cons pds_C (pds_C_update \<circ> (\<lambda>x _. x))"
    by (simp add: fg_cons_def comp_def)
  have fg_o: "fg_cons objects_C (objects_C_update \<circ> (\<lambda>x _. x))"
    by (simp add: fg_cons_def comp_def)
  show ?thesis
    by (simp add: open_types.addressable_fields_def \<T>_def typ_uinfo_t_def[symmetric]
        field_ti_def fl_Some_simps(5,6) merge_ti_list_def fg_p fg_o comp_def)
qed

lemma pd_heap_map_taint_eq [simp]:
  "heap_agentic_pd_C_map p (\<lambda>_. taint_C_update f (heap_agentic_pd_C s p)) s =
   dedicated_heap_agentic_pd_C_update (upd_fun p (taint_C_update f)) s"
  by (subst heap_agentic_pd_C_map_scalar)
     (simp_all add: heap_agentic_pd_C_def, cases s, simp add: upd_fun_def fun_eq_iff)

lemma pd_heap_map_slots_eq [simp]:
  "heap_agentic_pd_C_map p (\<lambda>_. slots_C_update f (heap_agentic_pd_C s p)) s =
   dedicated_heap_agentic_pd_C_update (upd_fun p (slots_C_update f)) s"
  by (subst heap_agentic_pd_C_map_scalar)
     (simp_all add: heap_agentic_pd_C_def, cases s, simp add: upd_fun_def fun_eq_iff)

lemma pd_heap_map_suspensions_eq [simp]:
  "heap_agentic_pd_C_map p (\<lambda>_. suspensions_C_update f (heap_agentic_pd_C s p)) s =
   dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update f)) s"
  by (subst heap_agentic_pd_C_map_scalar)
     (simp_all add: heap_agentic_pd_C_def, cases s, simp add: upd_fun_def fun_eq_iff)

lemma pd_heap_map_failed_eq [simp]:
  "heap_agentic_pd_C_map p (\<lambda>_. failed_C_update f (heap_agentic_pd_C s p)) s =
   dedicated_heap_agentic_pd_C_update (upd_fun p (failed_C_update f)) s"
  by (subst heap_agentic_pd_C_map_scalar)
     (simp_all add: heap_agentic_pd_C_def, cases s, simp add: upd_fun_def fun_eq_iff)

lemma monitor_heap_map_pd_count_eq [simp]:
  "heap_agentic_monitor_C_map m (\<lambda>_. pd_count_C_update f (heap_agentic_monitor_C s m)) s =
   dedicated_heap_agentic_monitor_C_update (upd_fun m (pd_count_C_update f)) s"
  by (subst heap_agentic_monitor_C_map_scalar)
     (simp_all add: heap_agentic_monitor_C_def, cases s, simp add: upd_fun_def fun_eq_iff)

lemma monitor_heap_map_object_count_eq [simp]:
  "heap_agentic_monitor_C_map m (\<lambda>_. object_count_C_update f (heap_agentic_monitor_C s m)) s =
   dedicated_heap_agentic_monitor_C_update (upd_fun m (object_count_C_update f)) s"
  by (subst heap_agentic_monitor_C_map_scalar)
     (simp_all add: heap_agentic_monitor_C_def, cases s, simp add: upd_fun_def fun_eq_iff)

lemma dedicated_pd_upd_frames [simp]:
  "heap_agentic_cap_C (dedicated_heap_agentic_pd_C_update f s) = heap_agentic_cap_C s"
  "heap_agentic_object_C (dedicated_heap_agentic_pd_C_update f s) = heap_agentic_object_C s"
  "heap_agentic_cap_C (dedicated_heap_agentic_monitor_C_update g s) = heap_agentic_cap_C s"
  "heap_agentic_object_C (dedicated_heap_agentic_monitor_C_update g s) = heap_agentic_object_C s"
  "dedicated_heap_agentic_pd_C (dedicated_heap_agentic_monitor_C_update g s) = dedicated_heap_agentic_pd_C s"
  by simp_all

lemma dedicated_pd_upd_self [simp]:
  "taint_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (taint_C_update f1)) s) q) =
     (if q = p then f1 (taint_C (heap_agentic_pd_C s p)) else taint_C (heap_agentic_pd_C s q))"
  "slots_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (slots_C_update f2)) s) q) =
     (if q = p then f2 (slots_C (heap_agentic_pd_C s p)) else slots_C (heap_agentic_pd_C s q))"
  "suspensions_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update f3)) s) q) =
     (if q = p then f3 (suspensions_C (heap_agentic_pd_C s p)) else suspensions_C (heap_agentic_pd_C s q))"
  "failed_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (failed_C_update f4)) s) q) =
     (if q = p then f4 (failed_C (heap_agentic_pd_C s p)) else failed_C (heap_agentic_pd_C s q))"
  by (simp_all add: heap_agentic_pd_C_def upd_fun_def)

lemma dedicated_mon_upd_self [simp]:
  "pd_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_monitor_C_update (upd_fun m (pd_count_C_update f)) s) m) =
     f (pd_cnt s m)"
  "object_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_monitor_C_update (upd_fun m (pd_count_C_update f)) s) m) =
     obj_cnt s m"
  "pd_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_monitor_C_update (upd_fun m (object_count_C_update f)) s) m) =
     pd_cnt s m"
  "object_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_monitor_C_update (upd_fun m (object_count_C_update f)) s) m) =
     f (obj_cnt s m)"
  by (simp_all add: heap_agentic_monitor_C_def upd_fun_def)

text \<open>Pure query loops: @{const holder_has'}, @{const memory_rights'}, @{const has_client'}.\<close>

lemma holder_has'_spec:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and sl_b: "slots_C (get_c_pd s m pd) \<le> 64"
  shows "holder_has' m pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow>
        (\<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
          live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
          object_C (get_c_cap s m pd sl) = ob \<and>
          rights_C (get_c_cap s m pd sl) AND rs \<noteq> 0)) \<rbrace>"
proof -
  let ?slots = "slots_C (get_c_pd s m pd)"
  let ?hit = "\<lambda>sl. live_C (get_c_cap s m pd sl) \<noteq> 0 \<and> object_C (get_c_cap s m pd sl) = ob \<and>
                   rights_C (get_c_cap s m pd sl) AND rs \<noteq> 0"
  let ?I = "\<lambda>rv t. t = s \<and> (case rv of
      Result sl \<Rightarrow> 1 \<le> sl \<and> sl \<le> ?slots + 1 \<and> (\<forall>k. 1 \<le> k \<and> k < sl \<longrightarrow> \<not> ?hit k)
    | Exn v \<Rightarrow> v = (1 :: 8 word) \<and> (\<exists>k. 1 \<le> k \<and> k \<le> ?slots \<and> ?hit k))"
  have b_sl: "unat ?slots \<le> 64" using sl_b by unat_arith
  show ?thesis
    unfolding holder_has'_def
    apply runs_to_vcg
    subgoal using pd by simp
    subgoal using mon_validD(1)[OF mv] by simp
    apply (rule runs_to_whileLoop_exn'[where
        R="measure (\<lambda>(sl, _). Suc (unat ?slots) - unat sl)" and I="?I"])
    subgoal for a t
      apply runs_to_vcg
      using mon_validD(3)[OF mv pd] sl_b b_sl
      apply (auto simp: word_le_nat_alt word_less_nat_alt unat_plus_simple)
      done
    subgoal for a t
      apply runs_to_vcg
      using sl_b b_sl
      apply (auto simp: word_le_nat_alt word_less_nat_alt unat_plus_simple)
      done
    subgoal for a t by auto
    subgoal by (rule wf_measure)
    subgoal using sl_b by auto
    done
qed

lemma memory_rights'_spec:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and sl_b: "slots_C (get_c_pd s m pd) \<le> 64"
  shows "memory_rights' m pd ob \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and>
        valid_rights_word r \<and>
        (r \<noteq> 0 \<longleftrightarrow>
          (\<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
            live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
            object_C (get_c_cap s m pd sl) = ob \<and>
            rights_C (get_c_cap s m pd sl) AND MASK_RW \<noteq> 0)) \<rbrace>"
proof -
  let ?slots = "slots_C (get_c_pd s m pd)"
  let ?rw = "\<lambda>sl. if live_C (get_c_cap s m pd sl) \<noteq> 0 \<and> object_C (get_c_cap s m pd sl) = ob
                  then rights_C (get_c_cap s m pd sl) AND MASK_RW else 0"
  let ?acc = "\<lambda>sl. fold (\<lambda>k a. a OR ?rw k) (map of_nat [1..<unat sl]) 0"
  let ?I = "\<lambda>(rs, sl) t. t = s \<and> 1 \<le> sl \<and> sl \<le> ?slots + 1 \<and>
    (rs AND NOT MASK_RW = 0) \<and>
    (rs \<noteq> 0 \<longleftrightarrow> (\<exists>k. 1 \<le> k \<and> k < sl \<and>
      live_C (get_c_cap s m pd k) \<noteq> 0 \<and>
      object_C (get_c_cap s m pd k) = ob \<and>
      rights_C (get_c_cap s m pd k) AND MASK_RW \<noteq> 0))"
  have b_sl: "unat ?slots \<le> 64" using sl_b by unat_arith
  have valid_rw_to_rights: "\<And>(w :: 32 word). w AND NOT MASK_RW = 0 \<Longrightarrow> valid_rights_word w"
  proof -
    fix w :: "32 word" assume h: "w AND NOT MASK_RW = 0"
    show "valid_rights_word w"
      unfolding valid_rights_word_def
      apply (rule bit_word_eqI)
      subgoal for n
        using arg_cong[OF h, of "\<lambda>x. bit x n"]
        by (cases "n = 0"; cases "n = 1") (auto simp: bit_and_iff bit_not_iff bit_simps)
      done
  qed
  have or_nz: "\<And>(a :: 32 word) (b :: 32 word). (a OR b \<noteq> 0) \<longleftrightarrow> (a \<noteq> 0 \<or> b \<noteq> 0)"
    by (auto simp: word_or_zero)
  have or_mask_rw: "\<And>(a :: 32 word) (b :: 32 word). a AND NOT MASK_RW = 0 \<Longrightarrow> (a OR (b AND MASK_RW)) AND NOT MASK_RW = 0"
  proof -
    fix a b :: "32 word" assume ha: "a AND NOT MASK_RW = 0"
    show "(a OR (b AND MASK_RW)) AND NOT MASK_RW = 0"
      apply (rule bit_word_eqI)
      subgoal for n using arg_cong[OF ha, of "\<lambda>x. bit x n"] by (auto simp: bit_and_iff bit_or_iff bit_not_iff)
      done
  qed
  show ?thesis
    unfolding memory_rights'_def
    apply runs_to_vcg
    subgoal using pd by simp
    subgoal using mon_validD(1)[OF mv] by simp
    apply (rule runs_to_whileLoop_res[where
        R="measure (\<lambda>((_, sl), _). Suc (unat ?slots) - unat sl)" and I="?I"])
    subgoal for a t
      apply (cases a)
      apply runs_to_vcg
      using mon_validD(3)[OF mv pd] sl_b b_sl
      apply (auto simp: mask_consts_eq or_nz or_mask_rw word_le_nat_alt word_less_nat_alt unat_plus_simple)
      done
    subgoal for a t
      apply (cases a)
      using valid_rw_to_rights sl_b b_sl
      apply (auto simp: word_le_nat_alt word_less_nat_alt unat_plus_simple)
      done
    subgoal by (rule wf_measure)
    subgoal using sl_b by auto
    done
qed

lemma has_client'_spec:
  assumes mv: "mon_valid s m" and ob: "ob < 32" and pc_b: "pd_cnt s m \<le> 16"
  shows "has_client' m (obj_ptr m ob) \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow>
        (\<exists>pd < pd_cnt s m. mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0 \<and>
          pd \<noteq> server_C (get_c_obj s m ob))) \<rbrace>"
proof -
  let ?pc = "pd_cnt s m"
  let ?hit = "\<lambda>pd. mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0 \<and> pd \<noteq> server_C (get_c_obj s m ob)"
  let ?I = "\<lambda>rv t. t = s \<and> (case rv of
      Result pd \<Rightarrow> pd \<le> ?pc \<and> (\<forall>k < pd. \<not> ?hit k)
    | Exn v \<Rightarrow> v = (1 :: 8 word) \<and> (\<exists>k < ?pc. ?hit k))"
  have b_pc: "unat ?pc \<le> 16" using pc_b by unat_arith
  show ?thesis
    unfolding has_client'_def
    apply runs_to_vcg
    subgoal using mon_validD(1)[OF mv] by simp
    apply (rule runs_to_whileLoop_exn'[where
        R="measure (\<lambda>(pd, _). unat ?pc - unat pd)" and I="?I"])
    subgoal for a t
      apply runs_to_vcg
      using mon_validD(4)[OF mv ob] pc_b b_pc
      apply (auto simp: word_le_nat_alt word_less_nat_alt unat_plus_simple)
      done
    subgoal for a t
      apply runs_to_vcg
      using pc_b b_pc
      apply (auto simp: word_le_nat_alt word_less_nat_alt unat_plus_simple)
      done
    subgoal for a t by auto
    subgoal by (rule wf_measure)
    subgoal by auto
    done
qed

text \<open>Domain suspension lifecycle helpers: @{const suspend'}, @{const resume'}, @{const begin'}, @{const end'}.\<close>

lemma suspend'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = 0"
    and fail: "failed_C (get_c_pd s m pd) = 0"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "suspend' m pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        s' = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>_. 1)))
               (s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr>) \<rbrace>"
  unfolding suspend'_def
  supply agentic_plat_suspend'_ok[OF pok, runs_to_vcg]
  apply runs_to_vcg
  using pd mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] susp fail
  by auto

lemma resume'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = 1"
    and fail: "failed_C (get_c_pd s m pd) = 0"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "resume' m pd 1 \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        s' = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>_. 0)))
               (s\<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_'' s)\<rparr>) \<rbrace>"
  unfolding resume'_def
  apply runs_to_vcg
  using pd mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] susp fail pok
  apply (auto simp: plat_outcome_def agentic_plat_resume'_def runs_to_iff)
  done

lemma resume'_fail_closed:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = 1"
  shows "resume' m pd 0 \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 0 \<and>
        failed_C (get_c_pd s' m pd) = 1 \<and>
        suspensions_C (get_c_pd s' m pd) = 0 \<and>
        plat_running (phantom_machine_state_'' s') pd = plat_running (phantom_machine_state_'' s) pd \<rbrace>"
  unfolding resume'_def
  apply runs_to_vcg
  using pd mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] susp
  by auto

lemma begin'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = 0"
    and fail: "failed_C (get_c_pd s m pd) = 0"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "begin' m pd wait \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        (if wait = 0 then s' = s
         else s' = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>_. 1)))
                     (s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr>)) \<rbrace>"
  unfolding begin'_def
  supply suspend'_ok[OF mv pd susp fail pok, runs_to_vcg]
  by runs_to_vcg auto

lemma end'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = (if wait = 0 then 0 else 1)"
    and fail: "failed_C (get_c_pd s m pd) = 0"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "end' m pd wait 1 \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        (if wait = 0 then s' = s
         else s' = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>_. 0)))
                     (s\<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_'' s)\<rparr>)) \<rbrace>"
proof (cases "wait = 0")
  case True
  show ?thesis
    unfolding end'_def
    apply runs_to_vcg
    using True pd mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] fail
    by auto
next
  case False
  have s1: "suspensions_C (get_c_pd s m pd) = 1" using False susp by simp
  show ?thesis
    unfolding end'_def
    supply resume'_ok[OF mv pd s1 fail pok, runs_to_vcg]
    apply runs_to_vcg
    using False by auto
qed

lemma end'_fail_closed:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = (if wait = 0 then 0 else 1)"
    and run_b: "wait \<noteq> 0 \<longrightarrow> \<not> plat_running (phantom_machine_state_'' s) pd"
  shows "end' m pd wait 0 \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 0 \<and>
        failed_C (get_c_pd s' m pd) = 1 \<and>
        suspensions_C (get_c_pd s' m pd) = 0 \<and>
        ((wait \<noteq> 0 \<or> plat_ok (phantom_machine_state_'' s)) \<longrightarrow>
          \<not> plat_running (phantom_machine_state_'' s') pd) \<rbrace>"
proof (cases "wait = 0")
  case True
  have s0: "suspensions_C (get_c_pd s m pd) = 0" using True susp by simp
  show ?thesis
    unfolding end'_def suspend'_def resume'_def
    apply (simp add: True)
    supply agentic_plat_suspend'_gen[runs_to_vcg]
    apply runs_to_vcg
    using pd mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] s0
    by (simp_all add: plat_do_suspend_def plat_outcome_def)
next
  case False
  have s1: "suspensions_C (get_c_pd s m pd) = 1" using False susp by simp
  show ?thesis
    unfolding end'_def
    apply (simp add: False)
    supply resume'_fail_closed[OF mv pd s1, runs_to_vcg]
    using False run_b
    by runs_to_vcg auto
qed

text \<open>Badge reservation and capability slot allocation helpers: @{const use_badge'} and @{const issue'}.\<close>

lemma use_badge'_spec:
  assumes mv: "mon_valid s m" and ob: "ob < 32"
  shows "use_badge' (obj_ptr m ob) badge \<bullet> s
    \<lbrace> \<lambda>Res r s'.
        if badge = 0 \<or> 255 < badge then r = sint AGENTIC_DENIED \<and> s' = s
        else if badge_used_C (get_c_obj s m ob).[unat badge] \<noteq> 0 then
          r = sint AGENTIC_BADGE_IN_USE \<and> s' = s
        else r = sint AGENTIC_OK \<and>
          s' = heap_agentic_object_C_update
                 (\<lambda>h. h(obj_ptr m ob := badge_used_C_update
                          (\<lambda>a. Arrays.update a (unat badge) 1) (h (obj_ptr m ob)))) s \<rbrace>"
proof -
  have b256: "\<not> 255 < badge \<Longrightarrow> badge < 256" by unat_arith
  show ?thesis
    unfolding use_badge'_def
    apply runs_to_vcg
    using mon_validD(4)[OF mv ob] b256
    by simp_all
qed

lemma issue'_no_space:
  assumes mv: "mon_valid s m" and holder: "holder < 16"
    and full: "64 \<le> slots_C (get_c_pd s m holder)"
  shows "issue' m holder ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<rbrace>"
  unfolding issue'_def
  supply reply'_spec[runs_to_vcg]
  apply runs_to_vcg
  using holder mon_validD(1)[OF mv] mon_validD(2)[OF mv holder] full
  by auto

lemma issue'_ok:
  assumes mv: "mon_valid s m" and holder: "holder < 16"
    and room: "slots_C (get_c_pd s m holder) < 64"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "issue' m holder ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'.
        let sl = slots_C (get_c_pd s m holder) + 1;
            cc = live_C_update (\<lambda>_. 1) (object_C_update (\<lambda>_. ob) (rights_C_update (\<lambda>_. rs)
                   (issued_C_update (\<lambda>_. rs) (badge_C_update (\<lambda>_. badge) (get_c_cap s m holder sl)))))
        in status_C r = AGENTIC_OK \<and> value_C r = UCAST(32 \<rightarrow> 64) sl \<and>
           s' = heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m holder sl := cc))
                  (dedicated_heap_agentic_pd_C_update
                     (upd_fun (pd_ptr m holder) (slots_C_update (\<lambda>_. sl))) s) \<rbrace>"
proof -
  let ?sl = "slots_C (get_c_pd s m holder) + 1"
  have sl_b: "?sl < 65" using room by unat_arith
  show ?thesis
    unfolding issue'_def
    supply agentic_plat_install'_ok[OF pok, runs_to_vcg] reply'_spec[runs_to_vcg]
    apply runs_to_vcg
    using holder mon_validD(1)[OF mv] mon_validD(2)[OF mv holder] mon_validD(3)[OF mv holder sl_b] room sl_b
    apply (auto simp: field_lvalue_caps_nest[OF holder sl_b] Let_def AGENTIC_OK_def fun_upd_def
        intro!: ext)
    done
qed

lemma issue'_fail_closed:
  assumes mv: "mon_valid s m" and holder: "holder < 16"
    and room: "slots_C (get_c_pd s m holder) < 64"
  shows "issue' m holder ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'.
        (status_C r = AGENTIC_KERNEL_ERROR \<and> value_C r = 0 \<and> s' = s) \<or>
        (let sl = slots_C (get_c_pd s m holder) + 1;
             cc = live_C_update (\<lambda>_. 1) (object_C_update (\<lambda>_. ob) (rights_C_update (\<lambda>_. rs)
                    (issued_C_update (\<lambda>_. rs) (badge_C_update (\<lambda>_. badge) (get_c_cap s m holder sl)))))
         in status_C r = AGENTIC_OK \<and> value_C r = UCAST(32 \<rightarrow> 64) sl \<and>
            s' = heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m holder sl := cc))
                   (dedicated_heap_agentic_pd_C_update
                      (upd_fun (pd_ptr m holder) (slots_C_update (\<lambda>_. sl))) s)) \<rbrace>"
proof -
  let ?sl = "slots_C (get_c_pd s m holder) + 1"
  have sl_b: "?sl < 65" using room by unat_arith
  show ?thesis
    unfolding issue'_def
    supply agentic_plat_install'_gen[runs_to_vcg] reply'_spec[runs_to_vcg]
    apply runs_to_vcg
    using holder mon_validD(1)[OF mv] mon_validD(2)[OF mv holder] mon_validD(3)[OF mv holder sl_b] room sl_b
    apply (auto simp: field_lvalue_caps_nest[OF holder sl_b] Let_def AGENTIC_OK_def
        AGENTIC_KERNEL_ERROR_def fun_upd_def intro!: ext)
    done
qed

end
