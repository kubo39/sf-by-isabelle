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


section \<open> Case Study: Regular Expression \<close>

datatype 'T reg_exp =
  EmptySet
  | EmptyStr
  | Char 'T
  | App "'T reg_exp" "'T reg_exp"
  | Union "'T reg_exp" "'T reg_exp"
  | Star "'T reg_exp"

inductive exp_match :: "'T list \<Rightarrow> 'T reg_exp \<Rightarrow> HOL.bool" (infix "=~" 50)
  where
  MEmpty: "[] =~ EmptyStr"
| MChar: "x # [] =~ Char x"
| MApp: "s1 =~ re1 \<Longrightarrow> s2 =~ re2 \<Longrightarrow> (s1 @ s2) =~ App re1 re2"
| MUnionL: "s1 =~ re1 \<Longrightarrow> s1 =~ Union re1 re2"
| MUnionR: "s2 =~ re2 \<Longrightarrow> s2 =~ Union re1 re2"
| MStar0: "[] =~ Star re"
| MStarApp: "s1 =~ re \<Longrightarrow> s2 =~ Star re \<Longrightarrow> (s1 @ s2) =~ Star re"

lemma reg_exp_ex1: "(1 # []) =~ Char 1"
  by (rule MChar)

lemma reg_exp_ex2: "1 # 2 # [] =~ (App (Char 1) (Char 2))"
proof -
  have "(1 # []) @ (2 # []) =~ (App (Char 1) (Char 2))"
    by (rule MApp) (rule MChar)+
  then show ?thesis by simp
qed

lemma reg_exp_ex3: "\<not> ((1 # 2 # []) =~ Char 1)"
proof
  assume "1 # 2 # [] =~ (Char 1)"
  then show HOL.False by cases
qed

end
