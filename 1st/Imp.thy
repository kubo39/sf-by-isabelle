theory Imp
  imports Basics
begin

datatype aexp = ANum nat |
                APlus aexp aexp |
                AMinus aexp aexp |
                AMult aexp aexp

datatype bexp = BTrue |
                BFalse |
                BEq aexp aexp |
                BLe aexp aexp |
                BNot bexp |
                BAnd bexp bexp

section \<open> Evaluation \<close>

fun aeval :: "aexp \<Rightarrow> nat" where
  "aeval (ANum n) = n"
| "aeval (APlus a1 a2) = (aeval a1) + (aeval a2)"
| "aeval (AMinus a1 a2) = (aeval a1) - (aeval a2)"
| "aeval (AMult a1 a2) = (aeval a1) * (aeval a2)"

lemma test_aeval: "aeval (APlus (ANum 2) (ANum 2)) = 4"
  by eval

fun beval :: "bexp \<Rightarrow> bool" where
  "beval BTrue = True"
| "beval BFalse = False"
| "beval (BEq a1 a2) = beq_nat (aeval a1) (aeval a2)"
| "beval (BLe a1 a2) = leb (aeval a1) (aeval a2)"
| "beval (BNot b1) = negb (beval b1)"
| "beval (BAnd b1 b2) = andb (beval b1) (beval b2)"

section \<open> Optimization \<close>

fun optimize_0plus :: "aexp \<Rightarrow> aexp" where
  "optimize_0plus (ANum n) = ANum n"
| "optimize_0plus (APlus (ANum 0) e2) = e2"
| "optimize_0plus (APlus e1 e2) = APlus (optimize_0plus e1) (optimize_0plus e2)"
| "optimize_0plus (AMinus e1 e2) = AMinus (optimize_0plus e1) (optimize_0plus e2)"
| "optimize_0plus (AMult e1 e2) = AMult (optimize_0plus e1) (optimize_0plus e2)"

lemma test_optimize_0plus:
  "(beval (BEq (optimize_0plus (APlus (ANum 2) (APlus (ANum 0) (APlus (ANum 0) (ANum 1)))))
           (APlus (ANum 2) (ANum 1)))) = True"
  by eval

theorem optimize_0plus_sound: "aeval (optimize_0plus a) = aeval a"
  by (induction rule: optimize_0plus.induct) auto

section \<open> Expression with variables \<close>

datatype aexpr = ANum nat |
                 AId string |
                 APlus aexpr aexpr |
                 AMinus aexpr aexpr |
                AMult aexpr aexpr

definition W :: string where "W = ''W''"
definition X :: string where "X = ''X''"
definition Y :: string where "Y = ''Y''"
definition Z :: string where "Z = ''Z''"

datatype bexpr = BTrue |
                BFalse |
                BEq aexpr aexpr |
                BLe aexpr aexpr |
                BNot bexpr |
                BAnd bexpr bexpr

type_synonym state = "string \<Rightarrow> nat"

fun aeval' :: "state \<Rightarrow> aexpr \<Rightarrow> nat" where
  "aeval' _ (ANum n) = n"
| "aeval' st (AId x) = st x"
| "aeval' st (APlus a1 a2) = (aeval' st a1) + (aeval' st a2)"
| "aeval' st (AMinus a1 a2) = (aeval' st a1) - (aeval' st a2)"
| "aeval' st (AMult a1 a2) = (aeval' st a1) * (aeval' st a2)"

fun beval' :: "state \<Rightarrow> bexpr \<Rightarrow> bool" where
  "beval' _ BTrue = True"
| "beval' _ BFalse = False"
| "beval' st (BEq a1 a2) = beq_nat (aeval' st a1) (aeval' st a2)"
| "beval' st (BLe a1 a2) = leb (aeval' st a1) (aeval' st a2)"
| "beval' st (BNot b1) = negb (beval' st b1)"
| "beval' st (BAnd b1 b2) = andb (beval' st b1) (beval' st b2)"

lemma "aeval' (\<lambda> x. 0) (APlus (ANum 3) (AId ''v'')) = 3" by eval

subsection \<open> Notation \<close>

definition bool_to_bexpr :: "Basics.bool \<Rightarrow> bexpr" where
  "bool_to_bexpr b = (if b = True then BTrue else BFalse)"

section \<open> Command \<close>

datatype com = CSkip ("SKIP") |
               CAss string aexpr ("_ ::= _" [1000, 61] 61) |
               CSeq com com ("_;;/ _" [60, 61] 60) |
               CIf bexpr com com ("(TEST _/ THEN _/ ELSE _/ FI)" [0, 0, 61] 60) |
               CWhile bexpr com ("(WHILE _/ DO _/ END)" [0, 61] 61)

value "SKIP"
value "TEST BTrue THEN SKIP ELSE SKIP FI"

definition fact_in_isabelle :: com where
 "fact_in_isabelle =
    Z ::= AId X;;
    Y ::= ANum 1;;
    WHILE BNot (BEq (AId Z) (ANum 0)) DO (
      Y ::= AMult (AId Y) (AId Z);;
      Z ::= AMinus (AId Z) (ANum 1)
    ) END
"

definition plus2 :: com where "plus2 = X ::= (APlus (AId X) (ANum 2))"
definition XtimesYinZ :: com where "XtimesYinZ = Z ::= (AMult (AId X) (AId Y))"
definition subtract_slowly_body :: com where
  "subtract_slowly_body =
     Z ::= AMinus (AId Z) (ANum 1);;
     X ::= AMinus (AId X) (ANum 1)
"

definition subtract_slowly :: com where
  "subtract_slowly =
    WHILE BNot (BEq (AId X) (ANum 0)) DO (
      subtract_slowly_body
    ) END
"

definition subtract_3_from_5_slowly :: com where
  "subtract_3_from_5_slowly =
    X ::= ANum 3;;
    Z ::= ANum 5;;
    subtract_slowly
"

definition loop :: com where
  "loop =
    WHILE BTrue DO
      SKIP
    END
"

section \<open> evaluation of commands \<close>

inductive ceval :: "com \<Rightarrow> state \<Rightarrow> state \<Rightarrow> HOL.bool" where
  E_Skip: "ceval SKIP st st"
| E_Ass: "aeval' st a1 = n \<Longrightarrow> ceval (x ::= a1) st (st(x := n))"
| E_Seq: "ceval c1 st st' \<Longrightarrow> ceval c2 st' st'' \<Longrightarrow> ceval (c1 ;; c2) st st''"
| E_IfTrue: "beval' st b = True \<Longrightarrow> ceval c1 st st' \<Longrightarrow> ceval (TEST b THEN c1 ELSE c2 FI) st st'"
| E_IfFalse: "beval' st b = False \<Longrightarrow> ceval c2 st st' \<Longrightarrow> ceval (TEST b THEN c1 ELSE c2 FI) st st'"
| E_WhileFalse: "beval' st b = False \<Longrightarrow> ceval (WHILE b DO c END) st st"
| E_WhileTrue: "beval' st b = True \<Longrightarrow> ceval c st st' \<Longrightarrow> ceval (WHILE b DO c END) st' st'' \<Longrightarrow> ceval (WHILE b DO c END) st st''"

lemma ceval_example1:
  "ceval (X ::= ANum 2;;
          (TEST BLe (AId X) (ANum 1) THEN Y ::= ANum 3 ELSE Z ::= ANum 4 FI))
         (\<lambda>_. 0) ((\<lambda>_. 0)(X := 2, Z := 4))"
proof (rule E_Seq)
  show "ceval (X ::= ANum 2) (\<lambda>_. 0) ((\<lambda>_. 0)(X := 2))"
    by (rule E_Ass) simp
  show "ceval (TEST BLe (AId X) (ANum 1) THEN Y ::= ANum 3 ELSE Z ::= ANum 4 FI)
          ((\<lambda>_. 0)(X := 2)) ((\<lambda>_. 0)(X := 2, Z := 4))"
  proof (rule E_IfFalse)
    show "beval' ((\<lambda>_. 0)(X := 2)) (BLe (AId X) (ANum 1)) = False"
      by eval
    show "ceval (Z ::= ANum 4) ((\<lambda>_. 0)(X := 2)) ((\<lambda>_. 0)(X := 2, Z := 4))"
      by (rule E_Ass) simp
  qed
qed

end
