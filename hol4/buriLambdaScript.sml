open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory integerTheory;
val _ = new_theory "buriLambda";

Datatype:
  lexterm = Lit int | Bool bool | Var num | Lam lexterm | App lexterm lexterm
          | LetIn lexterm lexterm | If lexterm lexterm lexterm | Add lexterm lexterm
End
Datatype:
  value = Int int | Boolean bool | Closure lexterm (value list)
End
Datatype:
  error = Unbound | NotCallable | NotBoolean | NotInteger
End
Datatype:
  outcome = Returned value | Raised error
End
Definition eval_def:
  (eval 0 env e = NONE) /\
  (eval (SUC n) env e =
    case e of
      Lit z => SOME (Returned (Int z))
    | Bool b => SOME (Returned (Boolean b))
    | Var i => if i < LENGTH env then SOME (Returned (EL i env)) else SOME (Raised Unbound)
    | Lam b => SOME (Returned (Closure b env))
    | App f a =>
        (case eval n env f of
           SOME (Returned vf) =>
             (case eval n env a of
                SOME (Returned va) =>
                  (case vf of Closure body captured => eval n (va::captured) body
                            | _ => SOME (Raised NotCallable))
              | other => other)
         | other => other)
    | LetIn a b =>
        (case eval n env a of SOME (Returned v) => eval n (v::env) b | other => other)
    | If c a b =>
        (case eval n env c of
           SOME (Returned (Boolean flag)) => if flag then eval n env a else eval n env b
         | SOME (Returned _) => SOME (Raised NotBoolean)
         | other => other)
    | Add a b =>
        (case eval n env a of
           SOME (Returned va) =>
             (case eval n env b of
                SOME (Returned vb) =>
                  (case (va,vb) of (Int x,Int y) => SOME (Returned (Int (x+y)))
                                 | _ => SOME (Raised NotInteger))
              | other => other)
         | other => other))
End
Definition evaluates_def:
  evaluates env e r <=> ?fuel. eval fuel env e = SOME r
End
val goals = [
 ("fuel_step", ``!n env e r. eval n env e = SOME r ==> eval (SUC n) env e = SOME r``),
 ("fuel_monotone", ``!n m. n <= m ==> !env e r. eval n env e = SOME r ==> eval m env e = SOME r``),
 ("evaluation_deterministic", ``!env e r1 r2. evaluates env e r1 ==> evaluates env e r2 ==> r1 = r2``),
 ("let_lowering_fuel", ``!n env a b. eval (SUC (SUC n)) env (LetIn a b) =
                                    eval (SUC (SUC n)) env (App (Lam b) a)``),
 ("let_lowering", ``!env a b r. evaluates env (LetIn a b) r <=> evaluates env (App (Lam b) a) r``)]
val examples = [
 ("lexical_capture", ``eval 20 []
   (LetIn (Lit 10) (LetIn (Lam (Add (Var 1) (Var 0)))
     (LetIn (Lit 99) (App (Var 1) (Lit 2))))) = SOME (Returned (Int 12))``),
 ("exhausted_is_not_error", ``eval 0 [] (Lit 1) = NONE``),
 ("wrong_type_is_error", ``eval 10 [] (App (Lit 1) (Lit 2)) = SOME (Raised NotCallable)``)]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL Lambda.Lexical." ^ id ^ " UNKNOWN\n")
  else raise Fail id) (goals @ examples)
val _ = buriTerm.emit "Lambda.Lexical." (goals @ examples);
val _ = export_theory();
