theory Induction
  imports Basics
begin

section \<open> Induction \<close>

subsection \<open> Induction \<close>

theorem plus_n_O_firsttry: "n = plus n 0"
  (* \<^bold>apply simp *)
  oops

theorem plus_n_O_secondtry: "n = plus n 0"
  apply (cases n)
   apply simp
  apply simp
  oops

theorem plus_n_O: "n = plus n 0"
  by (induction n) (simp_all)

theorem minus_diag: "minus n n = 0"
  by (induction n) (simp_all)

theorem mult_0_r: "mult n 0 = 0"
  by (induction n) (simp_all)

theorem plus_n_Sm: "Suc (plus n m) = plus n (Suc m)"
  by (induction n) (simp_all)

theorem plus_comm: "plus n m = plus m n"
  by (induction n) (simp_all add: plus_n_O plus_n_Sm)

theorem plus_assoc: "plus n (plus m p) = plus (plus n m) p"
  by (induction n) (simp_all)

fun double :: "nat \<Rightarrow> nat" where
  "double 0 = 0"
| "double (Suc n) = Suc (Suc (double n))"

value "double 2" (* 4::nat *)

lemma double_plus: "double n = plus n n"
  by (induction n) (simp_all add: plus_n_Sm)

theorem evenb_S: "evenb (Suc n) = negb (evenb n)"
  by (induction n) (simp_all add: negb_involutive)

  text \<open>
destruct_induction:

The difference is induction hypothesis.

apply (cases n):
  1. n = 0 \<Longrightarrow> n = plus n 0
  2. \<And>nat. n = Suc nat \<Longrightarrow> n = plus n 0

apply (induction n):
  1. 0 = plus 0 0
  2. \<And>n. n = plus n 0 \<Longrightarrow> Suc n = plus (Suc n) 0
Induction hypothesis: n = plus n 0.
\<close>

subsection \<open> Assert \<close>

theorem mult_O_plus': "mult (plus 0 n) m = mult n m"
proof -
  have H: "plus 0 n = n" by simp
  show ?thesis by (subst H) (rule refl)
qed

(* firsttry works in Isabelle! *)
theorem plus_rearrange_firsttry: "plus (plus n m) (plus p q) = plus (plus m n) (plus p q)"
  by (simp add: plus_comm)

theorem plus_rearrange: "plus (plus n m) (plus p q) = plus (plus m n) (plus p q)"
proof -
  have H: "plus n m = plus m n" by (simp add: plus_comm)
  show ?thesis by (subst H) (rule refl)
qed

subsection \<open> formal verification vs. unformal verification \<close>

theorem plus_assoc': "plus n (plus m p) = plus (plus n m) p"
  by (induction n) (simp_all)

subsection \<open> kadai \<close>

theorem plus_swap: "plus n (plus m p) = plus m (plus n p)"
proof -
  have "plus n (plus m p) = plus (plus n m) p" by (rule plus_assoc [of n m p])
  also have "plus (plus n m) p = plus (plus m n) p" by (simp add: plus_comm)
  also have "plus (plus m n) p  = plus m (plus n p)" by (rule plus_assoc [symmetric])
  finally show ?thesis .
qed

end
