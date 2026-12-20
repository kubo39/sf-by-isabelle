theory Tactics
  imports Poly
begin

section \<open> Tactics \<close>

theorem silly1: "n = m \<Longrightarrow> n # p # [] = n # q # [] \<Longrightarrow> n # p # [] = m # q # []"
  by simp

theorem silly_ex: "(\<And> n::nat. evenb n = True \<Longrightarrow> oddb (Suc n) = True) \<Longrightarrow> evenb (Suc (Suc 1)) = True \<Longrightarrow> oddb 4 = True"
  by simp

theorem rev_exercise1: "xs = rev ys \<Longrightarrow> ys = rev xs"
  by (simp add: rev_involutive)

subsection \<open> The apply ... with ... Tactic \<close>

lemma trans_eq_example: "a # b # [] = c # d # [] \<Longrightarrow> c # d # [] = e # f # [] \<Longrightarrow> a # b # [] = e # f # []"
  by simp

lemma trans_eq: "n = m \<Longrightarrow> m = p \<Longrightarrow> n = p"
  by simp

lemma trans_eq_exercise: "m = minustwo p \<Longrightarrow> n + q = m \<Longrightarrow> n + q = minustwo p"
  by simp

subsection \<open> The inversion tactic \<close>

theorem S_inversion: "Suc n = Suc m \<Longrightarrow> n = m"
  by simp

theorem inversion_ex1: "(n # m # []) = (p # p # []) \<Longrightarrow> (n # []) = (m # [])"
  by simp

theorem inversion_ex2: "(n # []) = (m # []) \<Longrightarrow> n = m"
  by simp

theorem inversion_ex3: "x # y # l = z # j \<Longrightarrow> y # l = x # j \<Longrightarrow> x = y"
  by simp

theorem inversion_ex6: "x # y # l = [] \<Longrightarrow> y # l = z # j \<Longrightarrow> x = z"
  by simp

theorem f_equal: "x = y \<Longrightarrow> f x = f y"
  by simp

subsection \<open> Using tactic on Hypotheses \<close>

theorem S_inj: "beq_nat (Suc n) (Suc m) = b \<Longrightarrow> beq_nat n m = b"
  by simp

theorem plus_n_n_injective: "(n::nat) + n = m + m \<Longrightarrow> n = m"
proof (induction n arbitrary: m)
  case 0
  then show ?case by (cases m) simp_all
next
  case (Suc n)
  then show ?case by (cases m) simp_all
qed

subsection \<open> Varying the induction Hypotheses \<close>

theorem beq_nat_true: "beq_nat n m = True \<Longrightarrow> n = m"
proof (induction n arbitrary: m)
  case 0
  then show ?case by (cases m) simp_all
next
  case (Suc n)
  then show ?case by (cases m) simp_all
qed

subsection \<open> Unfolding Definition \<close>

definition square ::"nat \<Rightarrow> nat" where
  "square n = n * n"

lemma square_multi: "square (n * m) = (square n) * (square m)"
  by (simp add: square_def)

definition foo ::"nat \<Rightarrow> nat" where "foo _ = 5"

theorem silly_fact_1: "foo m + 1 = foo (m + 1) + 1"
  by (simp add: foo_def)

fun bar ::"nat \<Rightarrow> nat" where
  "bar 0 = 5"
| "bar (Suc n) = 5"

theorem silly_fact_2: "bar m + 1 = bar (m + 1) + 1"
  by (cases m) (simp_all)

subsection \<open> Using destruct on Compound Expressions \<close>

definition sillyfun :: "nat \<Rightarrow> bool" where
  "sillyfun n = (if n = 3 then False else (if n = 5 then False else False))"

theorem sillyfun_false: "sillyfun n = False"
  by (simp add: sillyfun_def)

theorem combine_split: "split xs = (ys, zs) \<Longrightarrow> combine ys zs = xs"
proof (induction xs arbitrary: ys zs)
  case Nil
  then show ?case by simp
next
  case (Cons p xs)
  then show ?case by (cases p; cases "split xs") auto
qed

end
