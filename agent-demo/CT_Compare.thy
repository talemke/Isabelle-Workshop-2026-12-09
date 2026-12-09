theory CT_Compare
  imports "HOL-Library.Word"
begin

unbundle bit_operations_syntax  (* makes the infix OR and XOR available *)

type_synonym byte = "8 word"

section \<open>Constant-time comparison\<close>

text \<open>OpenSSL's CRYPTO_memcmp accumulates the differences of all byte pairs:
      unsigned char x = 0;
      for (i = 0; i < len; i++) x |= a[i] ^ b[i];
      return x;
  One loop iteration, with a step counter as a model of time:\<close>

definition step :: "byte \<times> byte \<Rightarrow> byte \<times> nat \<Rightarrow> byte \<times> nat" where
  "step = (\<lambda>(x, y) (acc, t). (acc OR (x XOR y), t + 1))"

definition ct_memcmp :: "byte list \<Rightarrow> byte list \<Rightarrow> byte \<times> nat" where
  "ct_memcmp a b = fold step (zip a b) (0, 0)"

text \<open>Correct: the result is 0 exactly for equal inputs.\<close>
theorem ct_correct:
  assumes "length a = length b"
  shows "fst (ct_memcmp a b) = 0 \<longleftrightarrow> a = b"
  sorry

text \<open>Constant time: the number of steps depends on the lengths only.\<close>
theorem ct_time:
  assumes "length a = length a'" and "length b = length b'"
  shows "snd (ct_memcmp a b) = snd (ct_memcmp a' b')"
  sorry

section \<open>Early exit\<close>

text \<open>memcmp stops at the first difference. We count the comparisons.\<close>
fun memcmp_steps :: "byte list \<Rightarrow> byte list \<Rightarrow> nat" where
  "memcmp_steps (x # xs) (y # ys) = (if x = y then Suc (memcmp_steps xs ys) else 1)"
| "memcmp_steps _ _ = 0"

text \<open>The running time reveals the position of the first mismatch.\<close>
theorem memcmp_time_leaks:
  assumes "k < length a" and "k < length b"
    and "take k a = take k b" and "a ! k \<noteq> b ! k"
  shows "memcmp_steps a b = Suc k"
  sorry

end
