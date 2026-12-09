(*  Isabelle for Security -- Hands-on 4: prove an analysis sound (solutions)  *)

theory Sol4_Infoflow
  imports Main
begin

section \<open>The language\<close>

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

theorem noninterference_exp:
  "public S e \<Longrightarrow> low_eq S s t \<Longrightarrow> eval e s = eval e t"
  apply (induction e)
    apply (auto simp: low_eq_def)
  done


subsection \<open>Task 2: repair the checker\<close>

text \<open>The naive checker only looks at assignments. It accepts the program
  \<open>leak\<close> from the demo, which copies the secret through the control flow.
  The repair: the condition of an \<open>If\<close> must be public. Constant-time
  code follows the same rule: no branching on secrets.\<close>

fun secure :: "vname set \<Rightarrow> com \<Rightarrow> bool" where
  "secure S Skip = True"
| "secure S (Assign x e) = (x \<in> S \<or> public S e)"
| "secure S (Seq c1 c2) = (secure S c1 \<and> secure S c2)"
| "secure S (If b c1 c2) = (public S b \<and> secure S c1 \<and> secure S c2)"

definition leak :: com where
  "leak = If (V ''key'') (Assign ''out'' (N 1)) (Assign ''out'' (N 0))"

value "secure {''key''} leak"


subsection \<open>Task 3: accepted programs do not leak\<close>

theorem noninterference:
  "secure S c \<Longrightarrow> low_eq S s t \<Longrightarrow> low_eq S (exec c s) (exec c t)"
proof (induction c arbitrary: s t)
  case Skip
  then show ?case by simp
next
  case (Assign x e)
  then show ?case
    using low_eq_def noninterference_exp by auto
next
  case (Seq c1 c2)
  then show ?case by simp
next
  case (If b c1 c2)
  then show ?case
    using noninterference_exp by auto
qed

text \<open>The two one-line proofs for \<open>Assign\<close> and \<open>If\<close> are what \<open>sledgehammer\<close>
  suggests. Both use the theorem about expressions: the assigned value,
  and the branch taken, are the same in both runs.\<close>

text \<open>The same proof as a script. Shorter, but it does not show the cases.\<close>

theorem "secure S c \<Longrightarrow> low_eq S s t \<Longrightarrow> low_eq S (exec c s) (exec c t)"
  apply (induction c arbitrary: s t)
     apply (auto dest: noninterference_exp simp: low_eq_def)
  done


subsection \<open>Bonus: sound, but not complete\<close>

text \<open>This program overwrites the leaked value at once, so it is harmless.
  The checker rejects it all the same: a static analysis errs on the safe
  side.\<close>

definition harmless :: com where
  "harmless = Seq (Assign ''out'' (V ''key'')) (Assign ''out'' (N 0))"

value "secure {''key''} harmless"

lemma "low_eq S s t \<Longrightarrow> low_eq S (exec harmless s) (exec harmless t)"
  by (auto simp: low_eq_def harmless_def)

end
