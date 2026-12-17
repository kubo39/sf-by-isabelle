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
  apply (induction n)
   apply simp
  apply simp
  done

theorem minus_diag: "minus n n = 0"
  apply (induction n)
   apply simp_all
  done

theorem mult_0_r: "mult n 0 = 0"
  apply (induction n)
   apply simp
  apply simp
  done

theorem plus_n_Sm: "Suc (plus n m) = plus n (Suc m)"
  apply (induction n)
   apply simp
  apply simp
  done

theorem plus_comm: "plus n m = plus m n"
  apply (induction n)
   apply (simp add: plus_n_O)
  apply (simp add: plus_n_Sm)
  done

theorem plus_assoc: "plus n (plus m p) = plus (plus n m) p"
  apply (induction n)
   apply simp
  apply simp
  done

fun double :: "nat \<Rightarrow> nat" where
  "double 0 = 0"
| "double (Suc n) = Suc (Suc (double n))"

value "double 2" (* 4::nat *)

lemma double_plus: "double n = plus n n"
  apply (induction n)
   apply simp
  apply (simp add: plus_n_Sm)
  done

theorem evenb_S: "evenb (Suc n) = negb (evenb n)"
  apply (induction n)
   apply simp
  apply (simp add: negb_involutive)
  done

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
  apply (subgoal_tac "plus 0 n = n")
   apply simp (* for mult_O_plus' *)
  apply simp
  done

(* Isar: *)

theorem mult_O_plus'_isar: "mult (plus 0 n) m = mult n m"
proof -
  have H: "plus 0 n = n" by simp
  show ?thesis by (subst H) (rule refl)
qed

(* firsttry works in Isabelle! *)
theorem plus_rearrange_firsttry: "plus (plus n m) (plus p q) = plus (plus m n) (plus p q)"
  apply (simp add: plus_comm)
  done

theorem plus_rearrange: "plus (plus n m) (plus p q) = plus (plus m n) (plus p q)"
  apply (subgoal_tac "plus n m = plus m n")
   apply simp
  apply (simp add: plus_comm)
  done

subsection \<open> formal verification vs. unformal verification \<close>

theorem plus_assoc': "plus n (plus m p) = plus (plus n m) p"
  apply (induction n)
   apply simp
  apply simp
  done

subsection \<open> kadai \<close>

theorem plus_swap: "plus n (plus m p) = plus m (plus n p)"
  apply (subst plus_assoc [of n m p])
  apply (subgoal_tac "plus n m = plus m n")  (* assert(H: n + m = m + n) *)
   apply simp                                (* rewrite \<rightarrow> H *)
   apply (subst plus_assoc [of m n p])
   apply (rule refl)
  apply (rule plus_comm)
  done

end
