(*  Isabelle for Security -- Hands-on 2: fixing Heartbleed (solutions)  *)

theory Sol2_Heartbleed
  imports Main
begin

definition heartbeat :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "heartbeat n payload secret = take n (payload @ secret)"

value "heartbeat 11 ''bird'' ''MySecretKey''"



subsection \<open>Task 1: fix the bug\<close>

text \<open>The bounds check that OpenSSL was missing: discard requests whose
  claimed length exceeds the payload.\<close>

definition heartbeat_fixed :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "heartbeat_fixed n payload secret =
     (if n \<le> length payload then take n (payload @ secret) else [])"

value "heartbeat_fixed 11 ''bird'' ''MySecretKey''"
value "heartbeat_fixed 4 ''bird'' ''MySecretKey''"



subsection \<open>Task 2: prove that your fix is secure\<close>

theorem fixed_secure: "heartbeat_fixed n payload s1 = heartbeat_fixed n payload s2"
  unfolding heartbeat_fixed_def
  apply simp
  done

text \<open>This holds for every length, every payload and every pair of
  secrets.\<close>



subsection \<open>Task 3: honest requests\<close>

lemma fixed_works: "heartbeat_fixed (length payload) payload secret = payload"
  unfolding heartbeat_fixed_def
  apply simp
  done

text \<open>More generally: for a correct length the answer is the first \<open>n\<close>
  payload bytes.\<close>

lemma fixed_spec: "n \<le> length payload \<Longrightarrow> heartbeat_fixed n payload secret = take n payload"
  by (simp add: heartbeat_fixed_def)



subsection \<open>Task 4: ask Sledgehammer\<close>

text \<open>\<open>simp\<close> reduces the goal to \<open>set (take n payload) \<subseteq> set payload\<close> and
  stops. Sledgehammer finds the library lemma \<open>set_take_subset\<close>.\<close>

lemma fixed_only_payload: "set (heartbeat_fixed n payload secret) \<subseteq> set payload"
  unfolding heartbeat_fixed_def
  using set_take_subset by fastforce

text \<open>This property is weaker than Task 2: if the secret consists of
  bytes that also occur in the payload, a leak does not violate it.\<close>



subsection \<open>A different fix\<close>

text \<open>Truncating instead of rejecting is secure as well. Whether to
  reject or truncate is a question about the protocol.\<close>

definition heartbeat_trunc :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "heartbeat_trunc n payload secret = take (min n (length payload)) (payload @ secret)"

theorem trunc_secure: "heartbeat_trunc n payload s1 = heartbeat_trunc n payload s2"
  by (simp add: heartbeat_trunc_def)



subsection \<open>Bonus: find the missing bounds check\<close>

definition read :: "'a list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a list" where
  "read mem off n = take n (drop off mem)"

text \<open>Quickcheck's counterexample reads one byte from an empty buffer.
  The read has to end inside the buffer: \<open>off + n \<le> length buf\<close>.\<close>

lemma read_isolated:
  "off + n \<le> length buf \<Longrightarrow>
     read (pre @ buf @ post) (length pre + off) n
   = read (pre @ buf @ post') (length pre + off) n"
  by (simp add: read_def)

text \<open>Such a read returns bytes of \<open>buf\<close> only.\<close>

lemma read_in_bounds:
  "off + n \<le> length buf \<Longrightarrow>
     read (pre @ buf @ post) (length pre + off) n = take n (drop off buf)"
  by (simp add: read_def)

end
