(*
 * How the C code encodes rights, labels, kinds, clearances and servers.
 *)

theory Agentic_C_Encoding
  imports Agentic_seL4_C_Base.Agentic_C_Base
begin

section \<open>Bit and enum encodings\<close>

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
                     o_contents = ct, o_response = rp, o_answer = an, o_server = sv, o_sink = sk,
                     o_filter = fl, o_mapped = mp, o_badges = bg, o_queue = q,
                     o_inflight = infl, o_received = rc\<rparr> (bits_to_label ln tw)"
proof -
  have m1: "tw AND NOT (-1 :: 64 word) = 0" by simp
  show ?thesis
    using san
    by (cases "to_kind kw")
       (auto simp: admits_def eff_clearance_def to_clearance_def bits_to_label_subset_iff[OF inj] m1)
qed

end
