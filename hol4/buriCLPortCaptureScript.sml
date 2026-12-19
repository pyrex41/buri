open HolKernel Parse boolLib bossLib stringTheory buriCLPortGuardTheory;
val _ = new_theory "buriCLPortCapture";

(* Preserve the independently captured literal, including its error text. *)
Definition captured_guard_def:
  captured_guard = (Pair (Sym "COMMON-LISP:DEFUN") (Pair (Sym "SHEN:shen-cl.true?") (Pair (Pair (Sym "SHEN:X") Nil) (Pair (Pair (Sym "COMMON-LISP:COND") (Pair (Pair (Pair (Sym "COMMON-LISP:EQ") (Pair (Pair (Sym "COMMON-LISP:QUOTE") (Pair (Sym "SHEN:true") Nil)) (Pair (Sym "SHEN:X") Nil))) (Pair (Pair (Sym "COMMON-LISP:QUOTE") (Pair (Sym "COMMON-LISP:T") Nil)) Nil)) (Pair (Pair (Pair (Sym "COMMON-LISP:EQ") (Pair (Pair (Sym "COMMON-LISP:QUOTE") (Pair (Sym "SHEN:false") Nil)) (Pair (Sym "SHEN:X") Nil))) (Pair Nil Nil)) (Pair (Pair (Sym "COMMON-LISP:T") (Pair (Pair (Sym "SHEN:simple-error") (Pair (Pair (Sym "COMMON-LISP:FORMAT") (Pair Nil (Pair (Text "boolean expected: not ~A~%") (Pair (Sym "SHEN:X") Nil)))) Nil)) Nil)) Nil)))) Nil))))
End
val goals = [
 ("CLPortCapture.captured_guard_admitted", ``admitted captured_guard = T``),
 ("CLPortCapture.captured_guard_correct", ``!x. run captured_guard x = strict_guard x``)
];
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm)
  then print ("BURI_GOAL " ^ id ^ " UNKNOWN\n") else raise Fail id) goals;
val _ = buriTerm.emit "" goals;
val _ = export_theory();
