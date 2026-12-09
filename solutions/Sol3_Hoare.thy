(*  Isabelle for Security -- Hands-on 3: loop invariants (solutions)  *)

theory Sol3_Hoare
  imports "HOL-Hoare.Hoare_Logic"
begin

subsection \<open>Task 1 (warm-up): a checksum\<close>

text \<open>The invariant describes the result so far in terms of the part of
  the array that has been processed, \<open>take i xs\<close>. The library lemma
  \<open>take_Suc_conv_app_nth\<close> says what one more element does to it:
  \<open>i < length xs \<Longrightarrow> take (Suc i) xs = take i xs @ [xs ! i]\<close>.\<close>

lemma checksum: "VARS (i::nat) (s::nat)
  {True}
  i := 0; s := 0;
  WHILE i < length xs
  INV {i \<le> length xs \<and> s = sum_list (take i xs)}
  DO s := s + xs ! i; i := i + 1 OD
  {s = sum_list xs}"
  apply vcg
    apply (auto simp: take_Suc_conv_app_nth)
  done



subsection \<open>Task 2: a comparison without early exit\<close>

text \<open>The same idea: after \<open>i\<close> rounds, \<open>diff\<close> says whether the first \<open>i\<close>
  elements differ.\<close>

lemma ct_compare: "VARS (i::nat) (diff::bool)
  {length a = length b}
  i := 0; diff := False;
  WHILE i < length a
  INV {i \<le> length a \<and> length a = length b \<and> diff = (take i a \<noteq> take i b)}
  DO diff := (diff \<or> a ! i \<noteq> b ! i); i := i + 1 OD
  {diff = (a \<noteq> b)}"
  apply vcg
    apply (auto simp: take_Suc_conv_app_nth)
  done



subsection \<open>Bonus A: the comparison with early exit\<close>

text \<open>The usual loop stops at the first difference. It satisfies the
  same specification, with the same invariant.\<close>

lemma early_exit: "VARS (i::nat) (diff::bool)
  {length a = length b}
  i := 0; diff := False;
  WHILE i < length a \<and> \<not> diff
  INV {i \<le> length a \<and> length a = length b \<and> diff = (take i a \<noteq> take i b)}
  DO diff := (a ! i \<noteq> b ! i); i := i + 1 OD
  {diff = (a \<noteq> b)}"
  apply vcg
    apply (auto simp: take_Suc_conv_app_nth)
  done

text \<open>Functional correctness does not distinguish the two loops. The
  running time of the second one depends on the data: a timing side
  channel. A proof can show this only once time is part of the model.\<close>



subsection \<open>Bonus B: time as a ghost variable\<close>

text \<open>Count loop iterations in an extra variable \<open>t\<close>. For the loop without
  early exit, \<open>t\<close> depends on the length only, never on the contents.\<close>

lemma ct_compare_time: "VARS (i::nat) (diff::bool) (t::nat)
  {length a = length b}
  i := 0; diff := False; t := 0;
  WHILE i < length a
  INV {i \<le> length a \<and> length a = length b \<and> diff = (take i a \<noteq> take i b) \<and> t = i}
  DO diff := (diff \<or> a ! i \<noteq> b ! i); i := i + 1; t := t + 1 OD
  {diff = (a \<noteq> b) \<and> t = length a}"
  apply vcg
    apply (auto simp: take_Suc_conv_app_nth)
  done

text \<open>With early exit, the time reveals where the first mismatch is: if
  the inputs differ, then they agree on the first \<open>t - 1\<close> positions and
  differ at position \<open>t - 1\<close>. An attacker who can measure \<open>t\<close> can guess a
  secret MAC or password one position at a time.\<close>

lemma early_exit_time: "VARS (i::nat) (diff::bool) (t::nat)
  {length a = length b}
  i := 0; diff := False; t := 0;
  WHILE i < length a \<and> \<not> diff
  INV {i \<le> length a \<and> length a = length b \<and> t = i \<and>
       (if diff then 0 < i \<and> take (i - 1) a = take (i - 1) b \<and> a ! (i - 1) \<noteq> b ! (i - 1)
        else take i a = take i b)}
  DO diff := (a ! i \<noteq> b ! i); i := i + 1; t := t + 1 OD
  {diff \<longrightarrow> take (t - 1) a = take (t - 1) b \<and> a ! (t - 1) \<noteq> b ! (t - 1)}"
  apply vcg
    apply (auto simp: take_Suc_conv_app_nth)
  done

end
