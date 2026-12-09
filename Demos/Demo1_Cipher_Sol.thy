theory Demo1_Cipher_Sol
  imports Main
begin

section \<open>1. Terms, types, evaluation\<close>

text \<open>Every term has a type, and Isabelle infers it.
  (Ctrl/Cmd + hover shows types, Ctrl/Cmd + click jumps to definitions.)\<close>

term "True \<and> False"
term "[1, 2, 3 :: nat]"
term "\<lambda>x. x + (1::nat)"

value "[1, 2, 3 :: nat] @ [4, 5]"
value "rev ''secret''"
value "take 3 ''secret''"



section \<open>2. Functional programs\<close>

text \<open>A bit string is a list of booleans. Lists are either empty, \<open>[]\<close>,
  or have a head and a tail, \<open>x # xs\<close>.\<close>

type_synonym bits = "bool list"

fun flip :: "bits \<Rightarrow> bits" where
  "flip [] = []"
| "flip (b # bs) = (\<not> b) # flip bs"

value "flip [True, False, False]"

text \<open>The same program in Python (3.10 or later):

      def flip(bs: list[bool]) -> list[bool]:
          match bs:
              case []:
                  return []
              case [b, *rest]:
                  return [not b] + flip(rest)

  Python can run \<open>flip\<close> and test it on chosen inputs. In Isabelle, \<open>flip\<close> is
  also a term of the logic: we can state a property of it and prove it for
  all inputs.\<close>



section \<open>3. A first theorem\<close>

text \<open>A lemma is a formula plus a proof. Put the cursor after each \<open>apply\<close>
  and watch the proof state.\<close>

lemma flip_flip: "flip (flip bs) = bs"
  apply (induction bs)
   apply auto
  done



section \<open>4. A stream cipher\<close>

text \<open>XOR the message with a key stream, bit by bit.
  On booleans, \<open>\<noteq>\<close> is XOR. Encryption stops when key or message runs out.\<close>

fun otp :: "bits \<Rightarrow> bits \<Rightarrow> bits" where
  "otp (k # ks) (m # ms) = (k \<noteq> m) # otp ks ms"
| "otp _ _ = []"

value "otp [True, False, True] [True, True, False]"
value "otp [True, False, True] (otp [True, False, True] [True, True, False])"

text \<open>\<open>otp\<close> recurses over two lists at once. Isabelle derives an induction
  rule that follows this recursion, with three cases: both lists non-empty,
  key empty, message empty.\<close>

thm otp.induct

lemma otp_length: "length (otp k m) = min (length k) (length m)"
  apply (induction k m rule: otp.induct)
    apply auto
  done



section \<open>5. Perfect secrecy, checked by computation\<close>

text \<open>Shannon's condition for perfect secrecy: for every message and every
  ciphertext there is exactly one key that maps the one to the other. Here
  for messages of five bits. \<open>keys n\<close> lists all bit strings of length \<open>n\<close>;
  the library function behind it is \<open>List.n_lists\<close>.\<close>

abbreviation keys :: "nat \<Rightarrow> bits list" where
  "keys n \<equiv> List.n_lists n [False, True]"

value "keys 3"

text \<open>The proof needs the library fact that says which lists
  \<open>List.n_lists\<close> contains. \<open>find_theorems\<close> finds it; \<open>_\<close> is a wildcard.\<close>

find_theorems "set (List.n_lists _ _)"

theorem otp_perfect_secrecy_5:
  assumes m: "length m = 5" and c: "length c = 5"
  shows "length (filter (\<lambda>k. otp k m = c) (keys 5)) = 1"
proof -
  txt \<open>For all 32 messages and all 32 ciphertexts, count the keys: 32 768
    encryptions, which \<open>eval\<close> runs as generated code.\<close>
  have all: "\<forall>m' \<in> set (keys 5). \<forall>c' \<in> set (keys 5).
      length (filter (\<lambda>k. otp k m' = c') (keys 5)) = 1"
    by eval
  txt \<open>\<open>m\<close> and \<open>c\<close> are among them, by the lemma found above, instantiated
    with \<open>where\<close>.\<close>
  have m_in: "m \<in> set (keys 5)"
    using m by (auto simp: set_n_lists[where xs = "[False, True]"])
  have c_in: "c \<in> set (keys 5)"
    using c by (auto simp: set_n_lists[where xs = "[False, True]"])
  txt \<open>Instantiate the computed fact with \<open>m\<close> and \<open>c\<close>: \<open>OF\<close> supplies facts
    for the premises of a rule, here \<open>bspec\<close>.\<close>
  show ?thesis
    by (rule bspec[OF bspec[OF all m_in] c_in])
qed

end
