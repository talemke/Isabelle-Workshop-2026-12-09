theory Demo4_AutoCorres_Sol
  imports AutoCorres2_Main.AutoCorres_Main
begin

section \<open>1. From C to HOL\<close>

text \<open>\<open>install_C_file\<close> runs the C parser (from the seL4 project). It turns
  every C function into a program in Simpl, an imperative language
  defined in HOL, with a precise model of C memory, integer types and
  undefined behaviour.

  \<open>autocorres\<close> then turns these programs into readable monadic HOL
  functions, and proves that each abstraction is correct. Options:
  \<^item> \<open>heap_abs_syntax\<close>: write memory accesses as \<open>s[p]\<close>, \<open>s[p]\<rightarrow>rrec\<close>.
  \<^item> \<open>unsigned_word_abs\<close>: \<open>unsigned int\<close> becomes \<open>nat\<close>, where it is safe.
    Where an arithmetic overflow could happen, AutoCorres adds a check.

  heartbleed.c has three versions of \<open>tls1_process_heartbeat\<close>:
  OpenSSL 1.0.1f (vulnerable), 1.0.1g (fixed), and a wrong fix (section 5).\<close>

install_C_file "heartbleed.c"

autocorres [heap_abs_syntax, unsigned_word_abs =
    tls1_process_heartbeat
    tls1_process_heartbeat2
    tls1_process_heartbeat_fixed
] "heartbleed.c"



section \<open>2. AutoCorres output for the vulnerable handler\<close>

text \<open>A monadic HOL function: \<open>gets\<close> reads memory, \<open>modify\<close> writes it,
  \<open>whileLoop\<close> is the \<open>for\<close> loop. Wherever C has undefined behaviour, there
  is a \<open>guard\<close>. A program whose guard is false has \<^emph>\<open>failed\<close>.

  \<^item> \<open>IS_VALID(ssl_C) s p\<close>: \<open>p\<close> points to a valid \<open>struct ssl\<close>.
  \<^item> \<open>IS_VALID(8 word) s (buffer +\<^sub>p (3 + int i))\<close>: the byte we write to exists.
  \<^item> \<open>i < 4093\<close>: the read \<open>s->rrec.data[3 + i]\<close> stays inside the
    4096-byte array \<open>data\<close>. This is the guard Heartbleed violates.
  \<^item> \<open>payload \<le> 4294967276\<close>: \<open>3 + payload + 16\<close> does not overflow.

  The payload length is the attacker's two bytes \<open>data[1]\<close>, \<open>data[2]\<close>
  (\<open>n2s\<close>). Nothing relates it to \<open>rrec.length\<close>, the number of bytes that
  actually arrived.\<close>

thm tls1_process_heartbeat'_def
thm tls1_process_heartbeat2'_def
thm tls1_process_heartbeat_fixed'_def



section \<open>3. Facts about bytes\<close>

text \<open>Word arithmetic that the proofs below need: \<open>n2s\<close> computes
  \<open>256 * hi + lo\<close>, which is less than 65536.\<close>

lemma unat_byte_bound [simp]: "unat (b :: 8 word) < 256"
  using unat_lt2p[of b] by simp

lemma shift_byte: "unat (UCAST(8 \<rightarrow> 32) hi << 8) = unat hi * 256"
proof -
  have u: "unat (UCAST(8 \<rightarrow> 32) hi) = unat hi"
    by (simp add: unat_ucast_up_simp)
  have "unat (0x100 :: 32 word) * unat (UCAST(8 \<rightarrow> 32) hi) < 2 ^ LENGTH(32)"
    using unat_byte_bound[of hi] u by (simp del: unat_byte_bound)
  then have "unat (0x100 * UCAST(8 \<rightarrow> 32) hi) = unat (0x100 :: 32 word) * unat (UCAST(8 \<rightarrow> 32) hi)"
    by (rule unat_mult_lem[THEN iffD1])
  then show ?thesis
    using u by (simp add: shiftl_t2n)
qed

lemma or_byte: "(n :: nat) * 256 OR unat (lo :: 8 word) = n * 256 + unat lo"
proof -
  have "push_bit 8 n AND unat lo = 0"
    by (rule bit_eqI) (auto dest: bit_imp_le_length)
  then show ?thesis
    by (simp add: push_bit_eq_mult disjunctive_add_eq_or)
qed

text \<open>The C macro \<open>n2s\<close> (network byte order to short), as arithmetic.\<close>

lemma n2s: "unat (UCAST(8 \<rightarrow> 32) hi << 8) OR unat (lo :: 8 word) = unat hi * 256 + unat lo"
  by (simp add: shift_byte or_byte)

lemma payload_le [simp]: "65535 \<le> c \<Longrightarrow> unat (hi :: 8 word) * 256 + unat (lo :: 8 word) \<le> c"
  using unat_byte_bound[of hi] unat_byte_bound[of lo] by linarith

lemma payload_less [dest]: "i < unat (hi :: 8 word) * 256 + unat (lo :: 8 word) \<Longrightarrow> i < 65535"
  using unat_byte_bound[of hi] unat_byte_bound[of lo] by linarith

lemma hbtype_eq [simp]: "uint (UCAST(8 \<rightarrow> 16) b) = 1 \<longleftrightarrow> b = 1"
  by (simp add: uint_up_ucast word_uint_eq_iff)

lemma heap_typing_update_w8 [simp]: "heap_typing (update_w8 s q v) = heap_typing s"
  by (simp add: update_w8_def)

lemma byte_ptr_add_eq:
  fixes q :: "8 word ptr"
  assumes "i < 65536" "k < 65536"
  shows "q +\<^sub>p (3 + int i) = q +\<^sub>p (3 + int k) \<longleftrightarrow> i = k"
  using assms by (auto simp: CTypesDefs.ptr_add_def word_of_nat_eq_iff take_bit_nat_eq_self)

text \<open>The payload length the attacker claims, as it shows up in proof goals.\<close>

abbreviation claimed_length :: "lifted_globals \<Rightarrow> ssl_C ptr \<Rightarrow> nat" where
  "claimed_length s p \<equiv> unat (data_C s[p]\<rightarrow>rrec.[1]) * 256 + unat (data_C s[p]\<rightarrow>rrec.[2])"



section \<open>4. Memory safety: vulnerable vs. fixed\<close>

text \<open>\<open>f \<bullet> s \<lbrace>Q\<rbrace>\<close> (\<open>runs_to\<close>): run from state \<open>s\<close>, \<open>f\<close> terminates, never
  fails a guard, and ends in a state satisfying \<open>Q\<close>. With \<open>Q = True\<close> this
  is plain memory safety (and absence of all other undefined behaviour).

  Precondition, i.e. what the caller of the handler guarantees:
  \<^item> \<open>valid\<close>: \<open>s\<close> points to a \<open>struct ssl\<close>;
  \<^item> \<open>wf_rrec\<close>: the record is well formed, \<open>rrec.length \<le> 4096\<close>
    (no more bytes received than fit into the buffer);
  \<^item> \<open>room\<close>: the response buffer has room for the largest possible
    response, 1 + 2 + 65535 + 16 bytes. (OpenSSL allocates it with
    \<open>OPENSSL_malloc(1 + 2 + payload + padding)\<close>.)

  The proof: unfold the definition, give the loop an invariant (the loop
  does not change which memory is valid) and a termination measure,
  generate the verification conditions with \<open>runs_to_vcg\<close>, and let \<open>auto\<close>
  solve them.\<close>

subsection \<open>OpenSSL 1.0.1f\<close>

lemma heartbeat_vulnerable_safe:
  assumes valid: "IS_VALID(ssl_C) s p"
      and wf_rrec: "unat (length_C (s[p]\<rightarrow>rrec)) \<le> 4096"
      and room: "\<And>k. 0 \<le> k \<Longrightarrow> k < 1 + 2 + 65535 + 16 \<Longrightarrow> IS_VALID(8 word) s (buffer +\<^sub>p k)"
  shows "tls1_process_heartbeat' p buffer \<bullet> s \<lbrace>\<lambda>_ _. True\<rbrace>"
  unfolding tls1_process_heartbeat'_def n2s
  supply runs_to_whileLoop_res' [where
      I = "\<lambda>i t. heap_typing t = heap_typing s" and
      R = "measure' (\<lambda>(i, _). 65536 - i)", runs_to_vcg]
  apply runs_to_vcg
  using wf_rrec
  apply (auto simp: valid room room[of 0, simplified])
  apply (rename_tac i t)
  apply (simp only: One_nat_def [symmetric])
  txt \<open>This is the bounds check of \<open>s->rrec.data[3 + i]\<close> in the loop. All we
    know about \<open>i\<close> is \<open>i < claimed_length s p\<close>, and the attacker chooses
    \<open>claimed_length\<close> up to 65535. \<open>rrec.length \<le> 4096\<close> does not help:
    nothing in the code compares it with the claimed length.

    Concretely: the request \<open>01 FF FF\<close> plus 16 bytes of padding, so
    \<open>rrec.length = 19\<close> and \<open>claimed_length = 65535\<close>. At \<open>i = 16\<close> the loop
    starts copying bytes that were never received (old data in the
    buffer); at \<open>i = 4093\<close> it reads \<open>data[4096]\<close>, past the end of the
    array, into whatever lies behind it in memory.\<close>
  oops

subsection \<open>OpenSSL 1.0.1g\<close>

text \<open>Same statement, same proof script.\<close>

lemma heartbeat_fixed_safe:
  assumes valid: "IS_VALID(ssl_C) s p"
      and wf_rrec: "unat (length_C (s[p]\<rightarrow>rrec)) \<le> 4096"
      and room: "\<And>k. 0 \<le> k \<Longrightarrow> k < 1 + 2 + 65535 + 16 \<Longrightarrow> IS_VALID(8 word) s (buffer +\<^sub>p k)"
  shows "tls1_process_heartbeat_fixed' p buffer \<bullet> s \<lbrace>\<lambda>_ _. True\<rbrace>"
  unfolding tls1_process_heartbeat_fixed'_def n2s
  supply runs_to_whileLoop_res' [where
      I = "\<lambda>i t. heap_typing t = heap_typing s" and
      R = "measure' (\<lambda>(i, _). 65536 - i)", runs_to_vcg]
  apply runs_to_vcg
  using assms room[of 0]
  by auto

text \<open>Past the check, \<open>19 + claimed_length s p \<le> rrec.length\<close>. With
  \<open>rrec.length \<le> 4096\<close>, every \<open>i < claimed_length s p\<close> is below 4093.\<close>



section \<open>5. Memory safety and functional correctness\<close>

text \<open>A wrong fix checks the claimed length against the capacity of the
  buffer instead of the number of bytes received:

      if (1 + 2 + payload + 16 > RECORD_BUFFER) return 0;

  It never reads outside the array, so it is memory safe, by the same proof.
  But it still answers with up to 4077 bytes that were never sent to it:
  old data in the record buffer.\<close>

lemma heartbeat_capacity_safe:
  assumes valid: "IS_VALID(ssl_C) s p"
      and wf_rrec: "unat (length_C (s[p]\<rightarrow>rrec)) \<le> 4096"
      and room: "\<And>k. 0 \<le> k \<Longrightarrow> k < 1 + 2 + 65535 + 16 \<Longrightarrow> IS_VALID(8 word) s (buffer +\<^sub>p k)"
  shows "tls1_process_heartbeat2' p buffer \<bullet> s \<lbrace>\<lambda>_ _. True\<rbrace>"
  unfolding tls1_process_heartbeat2'_def n2s
  supply runs_to_whileLoop_res' [where
      I = "\<lambda>i t. heap_typing t = heap_typing s" and
      R = "measure' (\<lambda>(i, _). 65536 - i)", runs_to_vcg]
  apply runs_to_vcg
  using assms room[of 0, simplified]
  by auto

text \<open>The property that separates the two fixes is functional: if the
  handler answers (\<open>r \<noteq> 0\<close>),
  \<^item> the answer is \<open>19 + claimed_length\<close> bytes long,
  \<^item> the echoed bytes lie inside the received record, and
  \<^item> they are the payload bytes of the request.
  This is the C-level counterpart of \<open>heartbeat_fixed\<close> from Demo 3: the
  response depends only on bytes that were actually received.

  The loop invariant now also says what has been copied so far.\<close>

lemma heartbeat_fixed_correct:
  assumes valid: "IS_VALID(ssl_C) s p"
      and wf_rrec: "unat (length_C (s[p]\<rightarrow>rrec)) \<le> 4096"
      and room: "\<And>k. 0 \<le> k \<Longrightarrow> k < 1 + 2 + 65535 + 16 \<Longrightarrow> IS_VALID(8 word) s (buffer +\<^sub>p k)"
  shows "tls1_process_heartbeat_fixed' p buffer \<bullet> s
           \<lbrace>\<lambda>Res r t. r \<noteq> 0 \<longrightarrow>
              r = 19 + claimed_length s p \<and>
              19 + claimed_length s p \<le> unat (length_C (s[p]\<rightarrow>rrec)) \<and>
              (\<forall>k < claimed_length s p. heap_w8 t (buffer +\<^sub>p (3 + int k)) = data_C s[p]\<rightarrow>rrec.[3 + k])\<rbrace>"
  unfolding tls1_process_heartbeat_fixed'_def n2s
  supply runs_to_whileLoop_res' [where
      I = "\<lambda>i t. heap_typing t = heap_typing s \<and> t[p]\<rightarrow>rrec = s[p]\<rightarrow>rrec \<and>
                 i \<le> claimed_length s p \<and>
                 (\<forall>k < i. heap_w8 t (buffer +\<^sub>p (3 + int k)) = data_C s[p]\<rightarrow>rrec.[3 + k])" and
      R = "measure' (\<lambda>(i, _). 65536 - i)", runs_to_vcg]
  apply runs_to_vcg
  using wf_rrec
  apply (auto simp: valid room room[of 0, simplified] less_Suc_eq)
  apply (auto simp: fun_upd_apply byte_ptr_add_eq)
  done

text \<open>For the capacity check the same statement cannot be proved. The proof
  stops at the bound against \<open>rrec.length\<close>: the check only gives
  \<open>19 + claimed_length s p \<le> 4096\<close>.\<close>

lemma heartbeat_capacity_correct:
  assumes valid: "IS_VALID(ssl_C) s p"
      and wf_rrec: "unat (length_C (s[p]\<rightarrow>rrec)) \<le> 4096"
      and room: "\<And>k. 0 \<le> k \<Longrightarrow> k < 1 + 2 + 65535 + 16 \<Longrightarrow> IS_VALID(8 word) s (buffer +\<^sub>p k)"
  shows "tls1_process_heartbeat2' p buffer \<bullet> s
           \<lbrace>\<lambda>Res r t. r \<noteq> 0 \<longrightarrow>
              r = 19 + claimed_length s p \<and>
              19 + claimed_length s p \<le> unat (length_C (s[p]\<rightarrow>rrec)) \<and>
              (\<forall>k < claimed_length s p. heap_w8 t (buffer +\<^sub>p (3 + int k)) = data_C s[p]\<rightarrow>rrec.[3 + k])\<rbrace>"
  unfolding tls1_process_heartbeat2'_def n2s
  supply runs_to_whileLoop_res' [where
      I = "\<lambda>i t. heap_typing t = heap_typing s \<and> t[p]\<rightarrow>rrec = s[p]\<rightarrow>rrec \<and>
                 i \<le> claimed_length s p \<and>
                 (\<forall>k < i. heap_w8 t (buffer +\<^sub>p (3 + int k)) = data_C s[p]\<rightarrow>rrec.[3 + k])" and
      R = "measure' (\<lambda>(i, _). 65536 - i)", runs_to_vcg]
  apply runs_to_vcg
  using wf_rrec
  apply (auto simp: valid room room[of 0, simplified] less_Suc_eq)
  apply (auto simp: fun_upd_apply byte_ptr_add_eq)
  apply (rename_tac t)
  apply (simp only: One_nat_def [symmetric] not_less)
  txt \<open>Nothing relates the claimed length to \<open>rrec.length\<close>.\<close>
  oops



section \<open>6. Proved and assumed\<close>

text \<open>Proved, for every state satisfying the precondition: OpenSSL 1.0.1g's
  handler terminates, has no undefined behaviour (no out-of-bounds array
  access, no invalid pointer) and no unsigned overflow, and echoes exactly
  the payload bytes of the request, all of which lie inside the received
  record. AutoCorres has proved that its HOL functions are faithful
  abstractions of the parser's semantics, so these results hold for that
  semantics of the C code.

  Assumed, not proved:
  \<^item> the C parser: that its semantics of this C code is the one the
    compiler implements (the seL4 project closes this gap with a
    translation validation down to the binary);
  \<^item> the memory model: 32-bit ARM, byte-addressed, typed heap (a \<open>struct ssl\<close>
    and the response bytes cannot overlap);
  \<^item> the precondition: the caller must establish it;
  \<^item> the model of OpenSSL: we verified a simplified handler (fixed-size
    record buffer, no \<open>malloc\<close>, no \<open>memcpy\<close>, no random padding).\<close>

end
