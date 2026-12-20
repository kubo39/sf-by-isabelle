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

theorem ev_inversion:
  assumes E: "ev n"
  shows "n = 0 \<or> (\<exists> n'. n = Suc (Suc n') \<and> ev n')"
  using E by cases (auto intro: ev.intros)

theorem ev_minus2:
  assumes E: "ev n"
  shows "ev (pred (pred n))"
  using E by cases (auto intro: ev.intros)

inductive_cases evSS_elim: "ev (Suc (Suc n))"

theorem evSS_ev:
  assumes E: "ev (Suc (Suc n))"
  shows "ev n"
  using E by (rule evSS_elim)


theorem one_not_even: "\<not> ev 1"
proof
  assume "ev 1" (* negation introduction *)
  then show HOL.False by cases auto
qed

theorem ev5_nonsense:
  assumes E: "ev 5"
  shows "2 + 2 = (9::nat)"
proof -
  have "ev (Suc (Suc (Suc (Suc (Suc 0)))))" using E by (simp add: eval_nat_numeral)
  then have "ev (Suc (Suc (Suc 0)))" by (rule evSS_ev)
  then have "ev (Suc 0)" by (rule evSS_ev)
  then show ?thesis by cases
qed

end
