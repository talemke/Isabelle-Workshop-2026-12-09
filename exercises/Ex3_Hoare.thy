(*  Isabelle for Security -- Hands-on 3: loop invariants

    The recipe for an annotated program:

        apply vcg        -- generates the verification conditions
        apply auto       -- solves the easy ones

    For a loop, \<open>vcg\<close> leaves three conditions: the invariant holds before
    the loop, the body preserves it, and at exit it implies the
    postcondition. If one is left over, read it. Either the invariant is
    too weak, or a library fact is missing: then try \<open>sledgehammer\<close>.
*)

theory Ex3_Hoare
  imports "HOL-Hoare.Hoare_Logic"
begin

subsection \<open>Task 1 (warm-up): a checksum\<close>

text \<open>The invariant is given: after \<open>i\<close> rounds, \<open>s\<close> is the sum of the first
  \<open>i\<close> elements, \<open>take i xs\<close>. Run \<open>vcg\<close>, read the three conditions, and
  prove them.

  Hint: \<open>auto\<close> leaves a goal with \<open>take (Suc i) xs\<close>. To find a library
  lemma about it, type \<open>find_theorems "take (Suc _) _"\<close> and look for one
  that turns it into \<open>take i xs @ [xs ! i]\<close>. Then use
  \<open>apply (auto simp: lemma_name)\<close>. You will need it again in Task 2.\<close>

lemma checksum: "VARS (i::nat) (s::nat)
  {True}
  i := 0; s := 0;
  WHILE i < length xs
  INV {i \<le> length xs \<and> s = sum_list (take i xs)}
  DO s := s + xs ! i; i := i + 1 OD
  {s = sum_list xs}"
  sorry



subsection \<open>Task 2: a comparison without early exit\<close>

text \<open>Cryptographic code compares MACs and password hashes like this: the
  loop always runs to the end, whatever the data.

  The invariant below is too weak. Replace \<open>True\<close> by a statement about the
  value of \<open>diff\<close> after \<open>i\<close> rounds (compare Task 1).\<close>

lemma ct_compare: "VARS (i::nat) (diff::bool)
  {length a = length b}
  i := 0; diff := False;
  WHILE i < length a
  INV {i \<le> length a \<and> length a = length b \<and> True}
  DO diff := (diff \<or> a ! i \<noteq> b ! i); i := i + 1 OD
  {diff = (a \<noteq> b)}"
  sorry



subsection \<open>Bonus A: the comparison with early exit\<close>

text \<open>The usual loop stops at the first difference. Find an invariant
  and prove the same specification.\<close>

lemma early_exit: "VARS (i::nat) (diff::bool)
  {length a = length b}
  i := 0; diff := False;
  WHILE i < length a \<and> \<not> diff
  INV {True}
  DO diff := (a ! i \<noteq> b ! i); i := i + 1 OD
  {diff = (a \<noteq> b)}"
  sorry

text \<open>Both loops satisfy the same Hoare triple. What is the difference
  between them that an attacker cares about, and why does the triple not
  see it?\<close>



subsection \<open>Bonus B: time as a ghost variable\<close>

text \<open>\<open>t\<close> counts the loop iterations. Extend your invariant from Task 2
  and prove that the running time depends on the length only.

  Then add \<open>t\<close> to the early-exit loop. What is the strongest statement
  about \<open>t\<close> that you can prove there?\<close>

lemma ct_compare_time: "VARS (i::nat) (diff::bool) (t::nat)
  {length a = length b}
  i := 0; diff := False; t := 0;
  WHILE i < length a
  INV {True}
  DO diff := (diff \<or> a ! i \<noteq> b ! i); i := i + 1; t := t + 1 OD
  {diff = (a \<noteq> b) \<and> t = length a}"
  sorry

end
