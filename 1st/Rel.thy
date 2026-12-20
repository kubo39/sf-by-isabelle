theory Rel
  imports IndProp
begin

section \<open> Rel \<close>

type_synonym 'a relation = "'a \<Rightarrow> 'a \<Rightarrow> HOL.bool"

inductive le :: "nat relation" where
  le_n: "le n n"
| le_S: "le n m \<Longrightarrow> le n (Suc m)"

subsection \<open> Basic Properties \<close>

definition partial_func :: "'X relation \<Rightarrow> HOL.bool" where
  "partial_func R = (\<forall> x y1 y2. R x y1 \<longrightarrow> R x y2 \<longrightarrow> y1 = y2)"

theorem le_not_partial_func: "\<not> (partial_func le)"
  unfolding partial_func_def
  using le_n le_S by blast

end
