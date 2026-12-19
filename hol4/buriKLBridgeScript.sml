open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory relationTheory buriLambdaTheory
     buriObservationTheory buriKLSyntaxTheory buriKLValueTheory
     buriKLParseTheory buriKLPrimitivesTheory buriKLControlTheory;
val _ = new_theory "buriKLBridge";
Definition lvl_def:
 lvl (n:num) = [n]
End
Definition unbound_name_def:
 unbound_name = ([]:num list)
End
Definition plus_name_def:
 plus_name = of_string "+"
End
Definition tr_def:
 (tr d (Lit z) = ENum (NInt z)) /\
 (tr d (Bool b) = EBool b) /\
 (tr d (Var i) = if i < d then EVar (lvl (d - 1 - i)) else EVar unbound_name) /\
 (tr d (Lam b) = ELam (lvl d) (tr (SUC d) b)) /\
 (tr d (App f a) = EApp (tr d f) [tr d a]) /\
 (tr d (LetIn a b) = ELet (lvl d) (tr d a) (tr (SUC d) b)) /\
 (tr d (If c a b) = EIf (tr d c) (tr d a) (tr d b)) /\
 (tr d (Add a b) = ECall plus_name [tr d a;tr d b])
End

(* A single mutual definition traverses a lexical value and its captured
   environment. Names are levels computed from the remaining suffix. *)
Definition tr_val_def:
 (tr_val (buriLambda$Int z) = VNum (NInt z)) /\
 (tr_val (Boolean b) = VBool b) /\
 (tr_val (Closure b env) =
    VLam (lvl (LENGTH env)) (tr (SUC (LENGTH env)) b) (tr_env env)) /\
 (tr_env [] = []) /\
 (tr_env (w::rest) = (lvl (LENGTH rest),tr_val w)::tr_env rest)
End
Definition tr_err_def:
 (tr_err Unbound = XUnboundVar unbound_name) /\
 (tr_err NotCallable = XNotCallable) /\
 (tr_err NotBoolean = XNotBoolean) /\
 (tr_err NotInteger = XPrim PAdd)
End
Definition tr_out_def:
 (tr_out (Returned v) = Ret (tr_val v)) /\
 (tr_out (Raised e) = Throw (tr_err e))
End
Definition tau_def:
 tau P = RTC (\a b. next P a = MTau b)
End
val goals = [
 ("tr_val_closure", ``!b env. tr_val (Closure b env) =
   VLam (lvl (LENGTH env)) (tr (SUC (LENGTH env)) b) (tr_env env)``),
 ("lvl_eqb", ``!n m. text_eqb (lvl n) (lvl m) = (n = m)``),
 ("lookup_unbound", ``!env. lookup unbound_name (tr_env env) = NONE``),
 ("lookup_level", ``!env i v. nth_opt env i = SOME v ==>
   lookup (lvl (LENGTH env - 1 - i)) (tr_env env) = SOME (tr_val v)``),
 ("tau_step", ``!P a b c. next P a = MTau b ==> tau P b c ==> tau P a c``),
 ("tau_trans", ``!P a b c. tau P a b ==> tau P b c ==> tau P a c``),
 ("push_free", ``!P. P.stack_limit = NONE ==> !f k c s.
   push P f k c s = <|ctl := c; kont := f::k; mem := s|>``),
 ("throw_unwind", ``!P x f k s. (!h r. f <> KTrap h r) ==>
   next P <|ctl := Throw x; kont := f::k; mem := s|> =
   MTau <|ctl := Throw x; kont := k; mem := s|>``),
 ("embed", ``!P. P.stack_limit = NONE ==>
   !n env e r. buriLambda$eval n env e = SOME r ==>
    !k s. lookup plus_name s.gfuns = SOME (FPrim PAdd) ==>
     tau P <|ctl := Eval (tr_env env) (tr (LENGTH env) e); kont := k; mem := s|>
           <|ctl := tr_out r; kont := k; mem := s|>``),
 ("embed_final", ``!P. P.stack_limit = NONE ==>
   !e r s. buriLambda$evaluates [] e r ==>
    lookup plus_name s.gfuns = SOME (FPrim PAdd) ==>
     ?c. tau P <|ctl := Eval [] (tr 0 e); kont := []; mem := s|> c /\
       final P c (case r of Returned v => Normal (tr_val v) | Raised x => Error (tr_err x))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLBridge.KLBridge." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLBridge.KLBridge." goals;
val _ = export_theory();
