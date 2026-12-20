theory IndProp
  imports Logic
begin

section \<open> IndProp \<close>

subsection \<open> Inductively defined propositions \<close>

inductive ev :: "nat \<Rightarrow> HOL.bool" where
  ev_0: "ev 0"
| ev_SS: "ev n \<Longrightarrow> ev (Suc (Suc n))"

theorem ev_4: "ev (Suc (Suc (Suc (Suc 0))))"
  apply (rule ev_SS)
  apply (rule ev_SS)
  apply (rule ev_0)
  done

theorem ev_double: "ev (double n)"
  apply (induction n)
   apply (simp add: ev_0)
  apply simp
  apply (rule ev_SS)
  apply assumption
  done

subsection \<open> Using Evidence in Proofs \<close>

subsubsection \<open> Inversion on Evidence \<close>

theorem ev_minus2: "ev n \<Longrightarrow> ev (pred (pred n))"
  apply (induction rule: ev.induct)
   apply (simp_all add: ev_0)
  done

(*
inductive_set even :: "nat set" where
  zero[intro!]: "0 \<in> even"
| step[intro!]: "n \<in> even \<Longrightarrow> Suc (Suc n) \<in> even"

inductive_cases Suc_Suc_cases [elim!]: "Suc (Suc n) \<in> even"
*)

(* theorem ev_minus2: "\<forall> n. n \<in> even \<longrightarrow> (pred (pred n)) \<in> even" *)

end