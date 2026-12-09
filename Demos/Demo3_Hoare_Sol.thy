theory Demo3_Hoare_Sol
  imports "HOL-Hoare.Hoare_Logic"
begin

section \<open>1. Hoare triples\<close>

text \<open>\<open>{P} c {Q}\<close>: if \<open>P\<close> holds before \<open>c\<close> runs, then \<open>Q\<close> holds afterwards.
  \<open>VARS\<close> lists the program variables; everything else is a fixed parameter.

  The method \<open>vcg\<close> (verification condition generator) turns the annotated
  program into formulas without program text, the verification
  conditions. They are proved with \<open>simp\<close> or \<open>auto\<close>, as before.\<close>

lemma swap: "VARS (x::nat) (y::nat) (t::nat)
  {x = a \<and> y = b}
  t := x; x := y; y := t
  {x = b \<and> y = a}"
  apply vcg
  apply simp
  done



section \<open>2. The specification: the functional model from Hands-on 2\<close>

definition heartbeat_fixed :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "heartbeat_fixed n payload secret =
     (if n \<le> length payload then take n (payload @ secret) else [])"

theorem fixed_secure: "heartbeat_fixed n payload s1 = heartbeat_fixed n payload s2"
  by (simp add: heartbeat_fixed_def)



section \<open>3. The implementation: a copy loop\<close>

text \<open>The handler copies \<open>n\<close> bytes, one at a time, out of the memory
  \<open>payload @ secret\<close>. A loop needs an invariant: a formula that holds
  before the loop and is preserved by every iteration.

  Here the invariant says that \<open>out\<close> holds the first \<open>i\<close> payload bytes.

  \<open>vcg\<close> produces three proof obligations: the invariant holds initially,
  the loop body preserves it, and at loop exit it implies the
  postcondition.\<close>

lemma heartbeat_imp: "VARS (i::nat) (out::'a list)
  {True}
  out := [];
  IF n \<le> length payload THEN
    i := 0;
    WHILE i < n
    INV {i \<le> n \<and> n \<le> length payload \<and> out = take i payload}
    DO out := out @ [(payload @ secret) ! i]; i := i + 1 OD
  ELSE SKIP FI
  {out = heartbeat_fixed n payload secret}"
  apply vcg
    apply (auto simp: heartbeat_fixed_def)
  apply (simp add: nth_append_left take_Suc_conv_app_nth)
  done

text \<open>The loop computes \<open>heartbeat_fixed\<close>, and \<open>heartbeat_fixed\<close> does not
  depend on the secret (\<open>fixed_secure\<close>). So the loop does not depend on it
  either: the security proof of the model transfers to the loop. This is
  refinement, the structure of the seL4 proofs.\<close>



section \<open>4. Without the bounds check\<close>

lemma "VARS (i::nat) (out::'a list)
  {True}
  out := []; i := 0;
  WHILE i < n
  INV {i \<le> n \<and> out = take i payload}
  DO out := out @ [(payload @ secret) ! i]; i := i + 1 OD
  {out = take n payload}"
  apply vcg
    apply auto
  txt \<open>The loop body does not preserve the invariant.\<close>
  quickcheck
  oops

end
