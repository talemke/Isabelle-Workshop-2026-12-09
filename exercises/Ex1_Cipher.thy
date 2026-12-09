(*  Isabelle for Security -- Hands-on 1: a stream cipher

    Replace every \<open>sorry\<close> by a proof. A proof is finished when the Output
    panel says "No subgoals!" and you close it with \<open>done\<close>.

    The proof pattern from the demo:

        apply (induction xs)                    -- induction on a list
        apply (induction k m rule: otp.induct)  -- induction following otp
        apply auto                              -- simplify and solve

    ASCII input works: ==> for \<Longrightarrow>, ~= for \<noteq>, <= for \<le>, ~ for \<not>.
*)

theory Ex1_Cipher
  imports Main
begin

type_synonym bits = "bool list"

text \<open>The cipher from the demo: XOR key and message, bit by bit.\<close>

fun otp :: "bits \<Rightarrow> bits \<Rightarrow> bits" where
  "otp (k # ks) (m # ms) = (k \<noteq> m) # otp ks ms"
| "otp _ _ = []"

value "otp [True, False, True] [True, True, False]"



subsection \<open>Task 1: XOR is symmetric\<close>

lemma otp_commute: "otp k m = otp m k"
  sorry



subsection \<open>Task 2: decryption\<close>

text \<open>The lemma below is false as stated. Put the cursor on it and read the
  Output panel: Isabelle has already found a counterexample.

  Repair the statement by adding an assumption in front,
  \<open>lemma "your assumption \<Longrightarrow> otp k (otp k m) = m"\<close>, and then prove it.\<close>

lemma "otp k (otp k m) = m"
  sorry



subsection \<open>Task 3: a weak key\<close>

text \<open>Complete the definition of the all-zero key of length \<open>n\<close>, then prove
  that encrypting with it changes nothing.
  (Induction on \<open>m\<close> this time: \<open>apply (induction m)\<close>.)\<close>

fun zeros :: "nat \<Rightarrow> bits" where
  "zeros 0 = []"
| "zeros (Suc n) = undefined"   (* TODO: replace undefined *)

lemma weak_key: "otp (zeros (length m)) m = m"
  sorry



subsection \<open>Bonus A: the two-time pad\<close>

text \<open>Two messages encrypted with the same key: the XOR of the two
  ciphertexts is the XOR of the two messages; the key cancels out.

  Hints: \<open>m2\<close> must stay arbitrary in the induction hypothesis,
  \<open>apply (induction k m1 arbitrary: m2 rule: otp.induct)\<close>. For the goal that
  \<open>auto\<close> leaves open, split on the shape of \<open>m2\<close> with \<open>apply (case_tac m2)\<close>.\<close>

lemma two_time_pad:
  "length m1 \<le> length k \<Longrightarrow> otp (otp k m1) (otp k m2) = otp m1 m2"
  sorry



subsection \<open>Bonus B: perfect secrecy\<close>

text \<open>For every message and every ciphertext of the same length there is
  exactly one key that maps one to the other. So every message is
  consistent with a given ciphertext, and the ciphertext alone tells an
  attacker nothing about the message.

  Hints: prove the helper lemma \<open>key_exists\<close> first, by induction
  following \<open>otp\<close>. Then type \<open>sledgehammer\<close>
  below the theorem, wait a few seconds, and click on a proof it suggests.\<close>

lemma otp_length: "length (otp k m) = min (length k) (length m)"
  apply (induction k m rule: otp.induct)
    apply auto
  done

lemma key_exists: "length m = length c \<Longrightarrow> otp (otp m c) m = c"
  sorry

theorem perfect_secrecy:
  "length m = length c \<Longrightarrow> \<exists>!k. length k = length m \<and> otp k m = c"
  sorry

end
