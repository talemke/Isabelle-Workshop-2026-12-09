theory Demo2_Heartbleed_Sol
  imports Main
begin

section \<open>1. The model\<close>

text \<open>A TLS heartbeat request carries a payload and a claimed length \<open>n\<close>.
  The server answers with \<open>n\<close> bytes, read from where the payload sits in
  its memory. Behind the payload lies whatever else the server keeps
  there, for example private keys:

      memory  =  payload @ secret
\<close>

definition heartbeat :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "heartbeat n payload secret = take n (payload @ secret)"

text \<open>A request with the correct length, and one whose length is too large.\<close>

value "heartbeat 4 ''bird'' ''MySecretKey''"
value "heartbeat 11 ''bird'' ''MySecretKey''"



section \<open>2. The security property\<close>

text \<open>Confidentiality as noninterference: two runs that differ only in the
  secret give the same answer.

  With the cursor on the lemma, the Output panel shows the counterexample
  that Auto Quickcheck found.\<close>

lemma "heartbeat n payload s1 = heartbeat n payload s2"
  quickcheck
  oops

text \<open>The proof attempt: after simplification the remaining goal is the
  over-read, the \<open>n - length payload\<close> bytes behind the payload.\<close>

lemma "heartbeat n payload s1 = heartbeat n payload s2"
  unfolding heartbeat_def
  apply simp
  oops



section \<open>3. Sledgehammer\<close>

text \<open>If the claimed length is correct, the answer contains payload bytes
  only. \<open>simp\<close> alone fails: the library fact it needs is not a simp rule.
  Sledgehammer sends the goal with selected library facts to external
  provers; Isabelle replays the proof they find with its own methods.\<close>

lemma "n \<le> length payload \<Longrightarrow> set (heartbeat n payload secret) \<subseteq> set payload"
  unfolding heartbeat_def
  by (simp add: set_take_subset)

end
