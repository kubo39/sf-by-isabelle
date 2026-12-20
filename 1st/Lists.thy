theory Lists
  imports Induction
begin

section \<open> Lists \<close>

datatype natprod = pair nat nat

fun fst :: "natprod \<Rightarrow> nat" where
  "fst (pair x y) = x"

value "fst (pair 3 5)"

fun snd :: "natprod \<Rightarrow> nat" where
  "snd (pair x y) = y"

fun swap_pair :: "natprod \<Rightarrow> natprod" where
  "swap_pair (pair x y) = pair y x"

theorem surjective_pairing': "pair n m = (pair (fst (pair n m)) (snd (pair n m)))"
  by simp

theorem surjective_pairing: "p = pair (fst p) (snd p)"
  by (cases p) (simp)

theorem snd_fst_is_swap: "pair (snd p) (fst p) = swap_pair p"
  by (cases p) (simp)

theorem fst_swap_is_snd: "fst (swap_pair p) = snd p"
  by (cases p) (simp)

no_notation Nil ("[]") and Cons (infixr "#" 65) and append (infixr "@" 65)

datatype natlist = Nil ("[]")
  | Cons nat "natlist" (infixr "#" 65)
hide_type list

fun repeat :: "nat \<Rightarrow> nat \<Rightarrow> natlist" where
  "repeat _ 0 = []"
| "repeat n (Suc count') = n # (repeat n count')"

fun length :: "natlist \<Rightarrow> nat" where
  "length [] = 0"
| "length (x # xs) = Suc (length xs)"

primrec app :: "natlist \<Rightarrow> natlist \<Rightarrow> natlist" (infixr "@" 65)
  where
  "[] @ ys = ys"
| "(x # xs) @ ys = x # (xs @ ys)"

lemma test_app1: "(1 # (2 # (3 # []))) @ (4 # (5 # [])) = 1 # 2 # 3 # 4 # 5 # []" by simp

fun hd :: "nat \<Rightarrow> natlist \<Rightarrow> nat" where
  "hd init [] = init"
| "hd _ (x # xs) = x"

fun tl :: "natlist \<Rightarrow> natlist" where
  "tl [] = []"
| "tl (x # xs) = xs"

lemma test_hd1: "hd 0 (1 # 2 # 3 # []) = 1" by simp
lemma test_hd2: "hd 0 [] = 0" by simp
lemma test_tl: "tl (1 # 2 # 3 # []) = 2 # 3 # []" by simp

fun nonzeros :: "natlist \<Rightarrow> natlist" where
  "nonzeros [] = []"
| "nonzeros (x # xs) = (if x = 0 then nonzeros xs else x # (nonzeros xs))"

lemma test_nonzeros: "nonzeros (0 # 1 # 0 # 2 # 3 # 0 # 0 # []) = 1 # 2 # 3 # []"
  by simp

fun oddmembers :: "natlist \<Rightarrow> natlist" where
  "oddmembers [] = []"
| "oddmembers (x # xs) = (if odd x then x # oddmembers xs else oddmembers xs)"

lemma test_oddmembers: "oddmembers (0 # 1 # 0 # 2 # 3 # 0 # 0 # []) = 1 # 3 # []"
  by simp

definition countoddmembers :: "natlist \<Rightarrow> nat" where
  "countoddmembers xs = length (oddmembers xs)"

lemma test_countoddmembers1: "countoddmembers (1 # 0 # 3 # 1 # 4 # 5 # []) = 4"
  unfolding countoddmembers_def
  by simp

lemma test_countoddmembers2: "countoddmembers (0 # 2 # 4 # []) = 0"
  unfolding countoddmembers_def
  by simp

lemma test_countoddmembers3: "countoddmembers [] = 0"
  unfolding countoddmembers_def
  by simp

subsection \<open> inferences \<close>

theorem nil_app: "[] @ xs = xs" by simp

theorem tl_length_pred: "pred (length xs) = length (tl xs)"
  by (induction xs) (simp_all)

theorem app_assoc [simp]: "(xs @ ys) @zs = xs @ (ys @ zs)"
  by (induction xs) (simp_all)

fun rev :: "natlist \<Rightarrow> natlist" where
  "rev [] = []"
| "rev (x # xs) = (rev xs) @ (x # [])"

lemma test_rev1: "rev (1 # 2 # 3 # []) = 3 # 2 # 1 # []" by simp
lemma test_rev2: "rev [] = []" by simp

theorem app_length [simp]: "length (xs @ ys) = (length xs) + (length ys)"
  by (induction xs) (simp_all)

theorem rev_length: "length (rev xs) = length xs"
  by (induction xs) (simp_all)

theorem app_nil_r [simp]: "xs @ [] = xs"
  by (induction xs) (simp_all)

theorem rev_app_distr [simp]: "rev (xs @ ys) = rev ys @ rev xs"
  by (induction xs) (simp_all)

theorem rev_involutive: "rev (rev xs) = xs"
  by (induction xs) (simp_all)

subsection \<open> option \<close>

fun nth_bad :: "natlist \<Rightarrow> nat \<Rightarrow> nat" where
  "nth_bad [] _ = 42"
| "nth_bad (x # xs) 0 = x"
| "nth_bad (x # xs) (Suc n) = nth_bad xs n"

datatype natoption = Some nat | None

fun nth_error :: "natlist \<Rightarrow> nat \<Rightarrow> natoption" where
  "nth_error [] _ = None"
| "nth_error (x # xs) 0 = Some x"
| "nth_error (x # xs) (Suc n) = nth_error xs n"

lemma test_nth_error1: "nth_error (4 # 5 # 6 # 7 # []) 0 = Some 4" by eval
lemma test_nth_error2: "nth_error (4 # 5 # 6 # 7 # []) 3 = Some 7" by eval
lemma test_nth_error3: "nth_error (4 # 5 # 6 # 7 # []) 9 = None" by eval

subsection \<open> Partial Maps \<close>

datatype id = Id nat

fun eqb_id :: "id \<Rightarrow> id \<Rightarrow> HOL.bool" where
  "eqb_id (Id n1) (Id n2) = (n1 = n2)"

end