theory Logic
  imports Tactics
begin

section \<open> Logic \<close>

definition plus_fact :: HOL.bool where
  "plus_fact = (2 + 2 = (4::nat))"

definition is_three :: "nat \<Rightarrow> HOL.bool" where
  "is_three n = (n = 3)"

definition injective :: "('a \<Rightarrow> 'b) \<Rightarrow> HOL.bool" where
  "injective f = (\<forall> x y. f x = f y \<longrightarrow> x = y)"

lemma succ_inj: "injective Suc"
  by (simp add: injective_def)

subsection \<open> Logical Connectives \<close>

subsubsection \<open> Conjunction \<close>

lemma and_example: "3 + 4 = 7 \<and> (2::nat) * 2 = 4"
  by simp

lemma and_intro: "A \<Longrightarrow> B \<Longrightarrow> A \<and> B"
  by simp

lemma and_exercise: "(n::nat) + m = 0 \<Longrightarrow> n = 0 \<and> m = 0"
  by simp

lemma and_example2: "(n::nat) = 0 \<and> m = 0 \<Longrightarrow> n + m = 0"
  by simp

lemma and_example3: "(n::nat) + m = 0 \<Longrightarrow> n * m = 0"
  by simp

lemma proj1: "P \<and> Q \<Longrightarrow> P"
  by simp

lemma proj2: "P \<and> Q \<Longrightarrow> Q"
  by simp

theorem and_commut: "P \<and> Q \<Longrightarrow> Q \<and> P"
  by simp

theorem and_assoc: "P \<and> (Q \<and> R) \<Longrightarrow> (P \<and> Q) \<and> R"
  by simp

subsubsection \<open> Disjunction \<close>

lemma or_example: "(n::nat) = 0 \<or> m = 0 \<Longrightarrow> n * m = 0"
  by simp

lemma or_intro: "A \<Longrightarrow> A \<or> B"
  by simp

lemma zero_or_succ: "n = 0 \<or> n = Suc (pred n)"
  by (induction n) (simp_all)

lemma mult_eq_0: "(n::nat) * m = 0 \<Longrightarrow> n = 0 \<or> m = 0"
  by simp

theorem or_commut: "P \<or> Q \<Longrightarrow> Q \<or> P"
  by auto

subsubsection \<open> Falsehood and Negation \<close>

theorem ex_falso_quodlibet: "HOL.False \<Longrightarrow> P"
  by simp

theorem not_implies_our_not: "\<not>P \<Longrightarrow> P \<Longrightarrow> Q"
  by simp

theorem zero_not_one: "\<not> ((0::nat) = 1)"
  by simp

theorem zero_not_one': "(0::nat) \<noteq> 1"
  by simp

theorem not_False: "\<not> HOL.False"
  by simp

theorem contradiction_implies_anything: "(P \<and> \<not>P) \<Longrightarrow> Q"
  by simp

theorem double_neg: "P \<Longrightarrow> \<not>\<not>P"
  by simp

theorem contrapositive: "(P \<Longrightarrow> Q) \<Longrightarrow> (\<not>Q \<Longrightarrow> \<not>P)"
  by auto

theorem not_both_true_and_false: "\<not>(P \<and> \<not>P)"
  by simp

theorem not_true_is_false: "b \<noteq> True \<Longrightarrow> b = False"
  by (cases b) simp_all

subsubsection \<open> Truth \<close>

(* True is true. *)
theorem True_is_true: "HOL.True"
  by simp

subsubsection \<open> Logical Equivalance \<close>

definition iff :: "HOL.bool \<Rightarrow> HOL.bool \<Rightarrow> HOL.bool" where
   "iff P Q \<equiv> (P \<longrightarrow> Q) \<and> (Q \<longrightarrow> P)"

theorem iff_sym: "iff P Q \<Longrightarrow> iff Q P"
  by (simp add: iff_def)

lemma not_true_iff_false: "b \<noteq> bool.True \<longleftrightarrow> b = bool.False"
  by (cases b) simp_all

theorem iff_refl: "P \<longleftrightarrow> P"
  by simp

theorem iff_trans: "P \<longleftrightarrow> Q \<Longrightarrow> Q \<longleftrightarrow> R \<Longrightarrow> P \<longleftrightarrow> R"
  by simp

theorem or_distributes_over_and: "P \<or> (Q \<and> R) \<longleftrightarrow> (P \<or> Q) \<and> (P \<or> R)"
  by auto

lemma mult_0: "(n::nat) * m = 0 \<longleftrightarrow> n = 0 \<or> m = 0"
  by simp

lemma or_assoc: "P \<or> (Q \<or> R) \<longleftrightarrow> (P \<or> Q) \<or> R"
  by simp

subsubsection \<open> Existential Quantification\<close>

lemma four_is_even: "\<exists> n::nat. 4 = n + n"
  by presburger

subsubsection \<open> Programming with Propisition \<close>

fun In :: "'a \<Rightarrow> 'a list \<Rightarrow> HOL.bool" where
  "In _ [] = HOL.False"
| "In a (x # xs) = (x = a \<or> In a xs)"

lemma In_example_1: "In 4 (1 # 2 # 3 # 4 # 5 # [])"
  by simp

lemma In_example_2: "In (n::nat) (2 # 4 # []) \<Longrightarrow> (\<exists> n'. n = 2 * n')"
  by auto

lemma In_map: "In a xs \<Longrightarrow> In (f a) (map f xs)"
  by (induction xs) auto

lemma In_map_iff: "In y (map f xs) \<longleftrightarrow> (\<exists> x. f x = y \<and> In x xs)"
  by (induction xs) auto

lemma In_app_iff: "In a (xs @ ys) \<longleftrightarrow> In a xs \<or> In a ys"
  by (induction xs) auto

end
