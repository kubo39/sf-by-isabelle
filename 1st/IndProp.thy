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
  apply (erule ev.cases)
   apply (simp)
   apply (rule ev_0)
  apply simp
  done

(* Isabelle-ish *)
theorem ev_minus2_isabelle: "ev n \<Longrightarrow> ev (pred (pred n))"
  by (erule ev.cases) (auto intro: ev.intros)

(* Isar *)
theorem ev_minus2_isar:
  assumes E: "ev n"
  shows "ev (pred (pred n))"
  using E by cases (auto intro: ev.intros)

theorem evSS_ev: "ev (Suc (Suc n)) \<Longrightarrow> ev n"
  by (erule ev.cases) auto

(* Isar *)
theorem evSS_ev_isar:
  assumes E: "ev (Suc (Suc n))"
  shows "ev n"
  using E by cases auto

(* Use inductive_cases *)
inductive_cases evSS_elim: "ev (Suc (Suc n))"

theorem evSS_ev_ic: "ev (Suc (Suc n)) \<Longrightarrow> ev n"
  by (erule evSS_elim)

end
