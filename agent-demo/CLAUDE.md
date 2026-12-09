# Agent demo: constant-time comparison in Isabelle/HOL

A small Isabelle project for a live demo. `CT_Compare.thy` defines a
constant-time comparison of byte strings (after OpenSSL's `CRYPTO_memcmp`) and a
comparison with early exit, and states three theorems about them. The proofs
are `sorry`.

## Task

Unless the user asks for something else: replace the three `sorry`s in
`CT_Compare.thy` by proofs that Isabelle accepts.

## Rules

- Do not change a definition or a theorem statement (`assumes`, `shows`). If you
  think a statement is false, stop and report the counterexample.
- The finished file contains no `sorry`, no `oops` and no `axiomatization`.
- Auxiliary lemmas are welcome. Put each one directly above the theorem that
  uses it.
- Edit `CT_Compare.thy` only. Leave `ROOT` as it is.
- Work only inside this directory. Do not read files outside it.
- Never edit `CT_Compare.thy` on disk (no shell, no file-writing tools): it
  is open in jEdit, and a change on disk races with the editor buffer. All
  edits go through I/Q. When jEdit saves, it writes Isabelle's ASCII symbol
  notation (`\<Longrightarrow>`, `\<open>...\<close>`) itself.
- Proof style: short and readable. Structured Isar (`proof (induction ...)`,
  `case`, `show`) where an induction or a case distinction carries the
  argument; a one-line `by` where automation is enough.

## Working with Isabelle: I/Q in jEdit

The audience watches jEdit while you work. Every edit must appear there live,
so use only the I/Q MCP server (tools `mcp__isabelle-iq__...`), which works
inside the running Isabelle/jEdit. Do not use the Isabelle PIDE MCP server,
IC2 or `isabelle build` while developing proofs.

- Isabelle/jEdit is already running with I/Q. First call `authenticate`. The
  token is printed by `isabelle getenv -b IQ_AUTH_TOKEN`; do not repeat it in
  your messages.
- Then `open_file` with the absolute path of `CT_Compare.thy` (in this
  directory), so that it is the visible buffer in jEdit.
- Edit with `write_file` (`str_replace`), one lemma or one proof step at a
  time. Its result lists errors and the remaining status of the affected
  commands; read it after every edit.
- Read goals with `get_proof_context` or `explore` with `query: "state"`;
  errors of the whole file with `get_diagnostics`.
- Search with `explore`: `query: "find_theorems"` (for example facts about
  `XOR` and `OR` on words) and `query: "sledgehammer"`. Do not guess the names
  of library facts.
- When a step fails, read the goal before you try something else. Order of
  attack: `simp` or `auto` with the definitions unfolded, then
  `sledgehammer`.
- A general hint: if an induction is stuck because a value in the statement is
  fixed (a start value, a counter), prove a more general lemma first and use
  `arbitrary:`.
- When all proofs are accepted, `save_file` for `CT_Compare.thy`.

## Done

- After `save_file`, run `isabelle build -D .` in this directory once, at
  the end. It must succeed. The session does not set `quick_and_dirty`, so
  the build fails as long as a `sorry` is left.
- Report: the auxiliary lemmas you added, the idea of each proof in one
  sentence, and the last line of the build output.
