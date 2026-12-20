theory IndProp
  imports Logic
begin

section \<open> IndProp \<close>

subsection \<open> Inductively defined propositions \<close>

inductive ev :: "nat \<Rightarrow> HOL.bool" where
  ev_0: "ev 0"
| ev_SS: "ev n \<Longrightarrow> ev (Suc (Suc n))"

theorem ev_4: "ev (Suc (Suc (Suc (Suc 0))))"
  by (rule ev.intros)+

theorem ev_double: "ev (double n)"
  by (induction n) (auto intro: ev.intros)

subsection \<open> Using Evidence in Proofs \<close>

subsubsection \<open> Inversion on Evidence \<close>

text \<open>
(* Isabelle-ish *)
theorem ev_minus2: "ev n \<Longrightarrow> ev (pred (pred n))"
  by (erule ev.cases) (auto intro: ev.intros)
\<close>

(* Isar *)
theorem ev_minus2:
  assumes E: "ev n"
  shows "ev (pred (pred n))"
  using E by cases (auto intro: ev.intros)

(* Use inductive_cases *)
inductive_cases evSS_elim: "ev (Suc (Suc n))"

theorem evSS_ev:
  assumes E: "ev (Suc (Suc n))"
  shows "ev n"
  using E by (rule evSS_elim)

end
