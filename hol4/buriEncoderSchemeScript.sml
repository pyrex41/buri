open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     buriWireTheory buriEncoderTheory;
val _ = new_theory "buriEncoderScheme";

Type table = “:efunction -> expr”

(* Successful executions only. Calls replace the caller's environment. *)
Inductive exec:
  (!p env v. exec (p:table) env (ELit v) v) /\
  (!p env i v. lookup env i = SOME v ==> exec p env (EVar i) v) /\
  (!p env c a b v. exec p env c (EBoolean T) /\ exec p env a v ==>
    exec p env (EIf c a b) v) /\
  (!p env c a b v. exec p env c (EBoolean F) /\ exec p env b v ==>
    exec p env (EIf c a b) v) /\
  (!p env a b x v. exec p env a x /\ exec p (x::env) b v ==>
    exec p env (ELet a b) v) /\
  (!p env opr a b x y v. exec p env a x /\ exec p env b y /\
    primitive opr x y = SOME v ==> exec p env (EOp opr a b) v) /\
  (!p env f a b x y v. exec p env a x /\ exec p env b y /\
    exec p [x;y] (p f) v ==> exec p env (ECall f a b) v)
End

Definition up_def:
 (up (r:num -> num) 0 = 0) /\
 (up r (SUC n) = SUC (r n))
End
Definition rename_def:
 (rename r (ELit v) = ELit v) /\
 (rename r (EFail s) = EFail s) /\
 (rename r (EVar i) = EVar (r i)) /\
 (rename r (EIf c a b) = EIf (rename r c) (rename r a) (rename r b)) /\
 (rename r (ELet a b) = ELet (rename r a) (rename (up r) b)) /\
 (rename r (EOp opr a b) = EOp opr (rename r a) (rename r b)) /\
 (rename r (ECall f a b) = ECall f (rename r a) (rename r b))
End

Definition computation_def:
 (computation (ELit _) = F) /\
 (computation (EVar _) = F) /\
 (computation _ = T)
End
Definition anf_def:
 (anf (ELit v) = ELit v) /\
 (anf (EFail s) = EFail s) /\
 (anf (EVar i) = EVar i) /\
 (anf (EIf c a b) = EIf (anf c) (anf a) (anf b)) /\
 (anf (ELet a b) = ELet (anf a) (anf b)) /\
 (anf (EOp opr a b) =
    if opr = Cat /\ computation a /\ computation b
    then ELet (anf a) (EOp Cat (EVar 0) (rename SUC (anf b)))
    else EOp opr (anf a) (anf b)) /\
 (anf (ECall f a b) = ECall f (anf a) (anf b))
End
Definition target_def:
 target f = anf (encbody f)
End

val goals = [
 ("rename_exec", “!p env e v. exec p env e v ==> !r env'.
   (!i. lookup env i = lookup env' (r i)) ==> exec p env' (rename r e) v”),
 ("anf_preserves", “!p env e v. exec p env e v ==>
   exec (\f. anf (p f)) env (anf e) v”),
 ("exec_deterministic", “!p env e v. exec p env e v ==>
   !w. exec p env e w ==> v = w”),
 ("evaluator_exec", “!n env e v. eval n env e = Returned v ==>
   exec encbody env e v”),
 ("encoder_target_total", “!d.
   exec target [EData d;ENumber 0] (target EDatum) (EText (capture d))”),
 ("encoder_target_unique", “!d v.
   exec target [EData d;ENumber 0] (target EDatum) v ==> v = EText (capture d)”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EncoderScheme.EncoderScheme." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EncoderScheme.EncoderScheme." goals;
val _ = export_theory();
