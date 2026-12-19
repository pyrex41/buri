open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory listTheory
     buriWireTheory optionTheory buriNativeArithmeticTheory;
val _ = new_theory "buriResolve";

Datatype:
  named = RNum int | Name wstr | Plus named named | Minus named named
        | Times named named | RLet wstr named named
End
Definition update_def:
  update (env:wstr -> int) x v y = if y = x then v else env y
End
Definition meaning_def:
  (meaning env (RNum z) = z) /\
  (meaning env (Name x) = env x) /\
  (meaning env (Plus a b) = meaning env a + meaning env b) /\
  (meaning env (Minus a b) = meaning env a - meaning env b) /\
  (meaning env (Times a b) = meaning env a * meaning env b) /\
  (meaning env (RLet x a b) = meaning (update env x (meaning env a)) b)
End
Definition lookup_def:
  (lookup (x:wstr) [] = NONE) /\
  (lookup x (y::rest) = if x = y then SOME 0 else OPTION_MAP SUC (lookup x rest))
End
Definition lift_pair_def:
  lift_pair f a b = case (a,b) of (SOME x,SOME y) => SOME (f x y) | _ => NONE
End
Definition resolve_def:
  (resolve scope (RNum z) = SOME (KLit z)) /\
  (resolve scope (Name x) = OPTION_MAP KVar (lookup x scope)) /\
  (resolve scope (Plus a b) = lift_pair KAdd (resolve scope a) (resolve scope b)) /\
  (resolve scope (Minus a b) = lift_pair KSub (resolve scope a) (resolve scope b)) /\
  (resolve scope (Times a b) = lift_pair KMul (resolve scope a) (resolve scope b)) /\
  (resolve scope (RLet x a b) = lift_pair KLet (resolve scope a) (resolve (x::scope) b))
End
Definition corresponds_def:
  corresponds scope (env:wstr -> int) (rho:num -> int) <=>
    !x i. lookup x scope = SOME i ==> rho i = env x
End
Definition nth_error_def:
  nth_error scope i = if i < LENGTH scope then SOME (EL i scope) else NONE
End
Definition valuation_def:
  valuation scope (env:wstr -> int) i =
    case nth_error scope i of SOME x => env x | NONE => 0
End
val goals = [
 ("extend_corresponds", ``!scope env rho x v. corresponds scope env rho ==>
      corresponds (x::scope) (update env x v) (extend rho v)``),
 ("resolve_preserves", ``!n scope e. resolve scope n = SOME e ==>
      !env rho. corresponds scope env rho ==> keval rho e = meaning env n``),
 ("lookup_nth", ``!scope x i. lookup x scope = SOME i ==> nth_error scope i = SOME x``),
 ("valuation_corresponds", ``!scope env. corresponds scope env (valuation scope env)``),
 ("resolve_named_meaning", ``!n scope e env. resolve scope n = SOME e ==>
      keval (valuation scope env) e = meaning env n``),
 ("resolved_equal_sound", ``!scope a b e. resolve scope a = SOME e ==>
      resolve scope b = SOME e ==> !env. meaning env a = meaning env b``)]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL Resolve.Resolve." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "Resolve.Resolve." goals;
val _ = export_theory();
