open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory;
val _ = new_theory "buriBindingVersions";

(* Abstract version vectors. No native procedure-identity claim. *)
Definition current_def:
  current (sealed:num list) live = (sealed = live)
End
Definition nth_error_def:
  nth_error (xs:num list) i = if i < LENGTH xs then SOME (EL i xs) else NONE
End
val goals = [
 ("current_exact", ``!sealed live. current sealed live = T <=> sealed = live``),
 ("current_covers", ``!sealed live. current sealed live = T ==>
      !i. nth_error sealed i = nth_error live i``),
 ("changed_rejected", ``!sealed live i a b.
      nth_error sealed i = SOME a ==> nth_error live i = SOME b ==>
      a <> b ==> current sealed live = F``)]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL BindingVersions.BindingVersions." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "BindingVersions.BindingVersions." goals;
val _ = export_theory();
