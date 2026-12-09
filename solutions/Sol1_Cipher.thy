(*  Isabelle for Security -- Hands-on 1: a stream cipher (solutions)  *)

theory Sol1_Cipher
  imports Main
begin

type_synonym bits = "bool list"

fun otp :: "bits \<Rightarrow> bits \<Rightarrow> bits" where
  "otp (k # ks) (m # ms) = (k \<noteq> m) # otp ks ms"
| "otp _ _ = []"

value "otp [True, False, True] [True, True, False]"


subsection \<open>Task 1: XOR is symmetric\<close>

lemma otp_commute: "otp k m = otp m k"
  apply (induction k m rule: otp.induct)
    apply auto
  done


subsection \<open>Task 2: decryption\<close>

text \<open>Quickcheck reports \<open>k = []\<close>, \<open>m = [True]\<close>: with a key that is too
  short, the cipher truncates the message. The key must be at least as
  long as the message.\<close>

lemma otp_decrypt: "length m \<le> length k \<Longrightarrow> otp k (otp k m) = m"
  apply (induction k m rule: otp.induct)
    apply auto
  done


subsection \<open>Task 3: a weak key\<close>

fun zeros :: "nat \<Rightarrow> bits" where
  "zeros 0 = []"
| "zeros (Suc n) = False # zeros n"

lemma weak_key: "otp (zeros (length m)) m = m"
  apply (induction m)
   apply auto
  done

text \<open>\<open>otp_decrypt\<close> holds for this key as well, but the ciphertext is the
  message: correctness does not imply secrecy.\<close>


subsection \<open>Bonus A: the two-time pad\<close>

lemma two_time_pad:
  "length m1 \<le> length k \<Longrightarrow> otp (otp k m1) (otp k m2) = otp m1 m2"
  apply (induction k m1 arbitrary: m2 rule: otp.induct)
    apply auto
  apply (case_tac m2)
   apply auto
  done

text \<open>The key \<open>k\<close> does not occur on the right-hand side: the attacker
  learns \<open>m1 XOR m2\<close> without knowing the key.\<close>


subsection \<open>Bonus B: perfect secrecy\<close>

lemma otp_length: "length (otp k m) = min (length k) (length m)"
  apply (induction k m rule: otp.induct)
    apply auto
  done

lemma key_exists: "length m = length c \<Longrightarrow> otp (otp m c) m = c"
  apply (induction m c rule: otp.induct)
    apply auto
  done

text \<open>The key that maps \<open>m\<close> to \<open>c\<close> is \<open>otp m c\<close>, and it is the only one.
  The proof below was found by \<open>sledgehammer\<close>.\<close>

theorem perfect_secrecy:
  "length m = length c \<Longrightarrow> \<exists>!k. length k = length m \<and> otp k m = c"
  by (metis key_exists otp_length min.idem)

end
