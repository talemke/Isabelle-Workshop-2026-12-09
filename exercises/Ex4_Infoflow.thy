(*  Isabelle for Security -- Hands-on 4: prove an analysis sound

    New in this exercise: structured proofs. Instead of a script of
    \<open>apply\<close> steps, the proof names its cases:

        proof (induction c arbitrary: s t)
          case Skip
          then show ?case by simp
        next
          ...
        qed

    \<open>case X\<close> gives you the assumptions of that case, \<open>?case\<close> is what you
    have to show, and \<open>by ...\<close> or \<open>sledgehammer\<close> finishes it.
*)

theory Ex4_Infoflow
  imports Main
begin

section \<open>The language (as in the demo)\<close>

type_synonym vname = string
type_synonym state = "vname \<Rightarrow> nat"

datatype exp = N nat | V vname | Plus exp exp

fun eval :: "exp \<Rightarrow> state \<Rightarrow> nat" where
  "eval (N n) s = n"
| "eval (V x) s = s x"
| "eval (Plus e1 e2) s = eval e1 s + eval e2 s"

datatype com = Skip | Assign vname exp | Seq com com | If exp com com

fun exec :: "com \<Rightarrow> state \<Rightarrow> state" where
  "exec Skip s = s"
| "exec (Assign x e) s = s(x := eval e s)"
| "exec (Seq c1 c2) s = exec c2 (exec c1 s)"
| "exec (If b c1 c2) s = (if eval b s \<noteq> 0 then exec c1 s else exec c2 s)"



section \<open>Secrets and observers\<close>

text \<open>\<open>S\<close> is the set of secret variables. An expression is public if it
  reads none of them. Two states are low-equivalent if they agree on all
  public variables.\<close>

fun public :: "vname set \<Rightarrow> exp \<Rightarrow> bool" where
  "public S (N n) = True"
| "public S (V x) = (x \<notin> S)"
| "public S (Plus e1 e2) = (public S e1 \<and> public S e2)"

definition low_eq :: "vname set \<Rightarrow> state \<Rightarrow> state \<Rightarrow> bool" where
  "low_eq S s t = (\<forall>x. x \<notin> S \<longrightarrow> s x = t x)"



subsection \<open>Task 1: public expressions do not depend on secrets\<close>

text \<open>Induction on the expression \<open>e\<close>. \<open>low_eq\<close> is a definition, so the
  simplifier needs to be told about it: \<open>apply (auto simp: low_eq_def)\<close>.\<close>

theorem noninterference_exp:
  "public S e \<Longrightarrow> low_eq S s t \<Longrightarrow> eval e s = eval e t"
  sorry



subsection \<open>Task 2: repair the checker\<close>

text \<open>This is the naive checker from the demo. It accepts \<open>leak\<close>, which
  copies the secret through the control flow. Change the equation for
  \<open>If\<close> so that \<open>leak\<close> is rejected.\<close>

fun secure :: "vname set \<Rightarrow> com \<Rightarrow> bool" where
  "secure S Skip = True"
| "secure S (Assign x e) = (x \<in> S \<or> public S e)"
| "secure S (Seq c1 c2) = (secure S c1 \<and> secure S c2)"
| "secure S (If b c1 c2) = (secure S c1 \<and> secure S c2)"   (* TODO *)

definition leak :: com where
  "leak = If (V ''key'') (Assign ''out'' (N 1)) (Assign ''out'' (N 0))"

text \<open>This should say \<open>False\<close> once your checker is repaired.\<close>

value "secure {''key''} leak"



subsection \<open>Task 3: accepted programs do not leak\<close>

text \<open>Replace each \<open>sorry\<close>. \<open>Skip\<close> and \<open>Seq\<close> are easy. For \<open>Assign\<close> and
  \<open>If\<close> you need the theorem from Task 1: let \<open>sledgehammer\<close> find out how.\<close>

theorem noninterference:
  "secure S c \<Longrightarrow> low_eq S s t \<Longrightarrow> low_eq S (exec c s) (exec c t)"
proof (induction c arbitrary: s t)
  case Skip
  then show ?case sorry
next
  case (Assign x e)
  then show ?case sorry
next
  case (Seq c1 c2)
  then show ?case sorry
next
  case (If b c1 c2)
  then show ?case sorry
qed



subsection \<open>Bonus: sound, but not complete\<close>

text \<open>This program writes the key to \<open>out\<close> and overwrites it at once.
  Does your checker accept it? Is it actually harmful? State and prove
  what you believe.\<close>

definition harmless :: com where
  "harmless = Seq (Assign ''out'' (V ''key'')) (Assign ''out'' (N 0))"

value "secure {''key''} harmless"

end
