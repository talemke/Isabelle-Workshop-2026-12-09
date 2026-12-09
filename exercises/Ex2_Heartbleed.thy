(*  Isabelle for Security -- Hands-on 2: fixing Heartbleed

    New in this exercise:

      * A constant introduced with \<open>definition\<close> is not unfolded
        automatically. Start a proof with

            unfolding heartbeat_fixed_def

        or pass the definition to the simplifier:

            apply (simp add: heartbeat_fixed_def)

      * \<open>sledgehammer\<close> searches for a proof with external provers. Type it
        where the proof should go, wait a few seconds, click a suggestion.
*)

theory Ex2_Heartbleed
  imports Main
begin

text \<open>The vulnerable handler from the demo: the server's memory is
  \<open>payload @ secret\<close>, and it answers with the first \<open>n\<close> bytes.\<close>

definition heartbeat :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "heartbeat n payload secret = take n (payload @ secret)"

value "heartbeat 11 ''bird'' ''MySecretKey''"



subsection \<open>Task 1: fix the bug\<close>

text \<open>Change the definition so that a wrong length \<open>n\<close> can no longer reach
  the secret. (\<open>if c then a else b\<close> and \<open>length xs\<close> may be useful.)
  Test your fix with the \<open>value\<close> command below.\<close>

definition heartbeat_fixed :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "heartbeat_fixed n payload secret = take n (payload @ secret)"   (* TODO *)

value "heartbeat_fixed 11 ''bird'' ''MySecretKey''"



subsection \<open>Task 2: prove that your fix is secure\<close>

text \<open>The answer does not depend on the secret. Until you fix the
  definition, Isabelle shows a counterexample here.\<close>

theorem fixed_secure: "heartbeat_fixed n payload s1 = heartbeat_fixed n payload s2"
  sorry



subsection \<open>Task 3: honest requests\<close>

text \<open>A server that always answers \<open>[]\<close> would be secure as well. Show that
  an honest request still gets its payload back.\<close>

lemma fixed_works: "heartbeat_fixed (length payload) payload secret = payload"
  sorry



subsection \<open>Task 4: ask Sledgehammer\<close>

text \<open>A second property: the answer contains payload bytes only. \<open>simp\<close>
  alone does not prove it.\<close>

lemma fixed_only_payload: "set (heartbeat_fixed n payload secret) \<subseteq> set payload"
  sorry



subsection \<open>Bonus: find the missing bounds check\<close>

text \<open>A general read of \<open>n\<close> bytes at offset \<open>off\<close>. The buffer \<open>buf\<close> sits in
  memory between other data, \<open>pre\<close> and \<open>post\<close>.\<close>

definition read :: "'a list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a list" where
  "read mem off n = take n (drop off mem)"

text \<open>Claim: a read inside \<open>buf\<close> does not depend on what lies behind it.
  This is false as stated. Which assumption about \<open>off\<close>, \<open>n\<close> and \<open>buf\<close> is
  missing? Add it and prove the lemma.\<close>

lemma "read (pre @ buf @ post) (length pre + off) n
     = read (pre @ buf @ post') (length pre + off) n"
  sorry

end
