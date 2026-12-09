(*  Isabelle for Security -- setup check

    Open this file in Isabelle/jEdit before the workshop and wait a few
    seconds. Your setup is fine if

      * there are no red marks in this file, and
      * with the cursor on the last \<open>value\<close> line, the Output panel at the
        bottom shows "''Setup OK''".

    If the Output panel is missing: Plugins > Isabelle > Output panel.
*)

theory Setup_Check
  imports Main "HOL-Hoare.Hoare_Logic"
begin

lemma "rev (rev xs) = xs"
  by simp

lemma "VARS (x::nat) {True} x := 1 {x = 1}"
  by vcg_simp

value "''Setup '' @ ''OK''"

end
