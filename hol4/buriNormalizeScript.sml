open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory buriNativeArithmeticTheory;
val _ = new_theory "buriNormalize";

Datatype:
  aexpr = Lit int | Var num | Add aexpr aexpr | Sub aexpr aexpr | Mul aexpr aexpr
End
Definition denote_def:
  (denote rho (Lit z) = z) /\
  (denote rho (Var i) = rho i) /\
  (denote rho (Add a b) = denote rho a + denote rho b) /\
  (denote rho (Sub a b) = denote rho a - denote rho b) /\
  (denote rho (Mul a b) = denote rho a * denote rho b)
End
Definition bind_def:
  (bind (rho:num -> aexpr) v 0 = v) /\
  (bind rho v (SUC i) = rho i)
End
Definition symbolic_def:
  (symbolic rho (KLit z) = Lit z) /\
  (symbolic rho (KVar i) = rho i) /\
  (symbolic rho (KAdd a b) = Add (symbolic rho a) (symbolic rho b)) /\
  (symbolic rho (KSub a b) = Sub (symbolic rho a) (symbolic rho b)) /\
  (symbolic rho (KMul a b) = Mul (symbolic rho a) (symbolic rho b)) /\
  (symbolic rho (KLet a b) = symbolic (bind rho (symbolic rho a)) b)
End
Definition normalize_def:
  normalize e = symbolic Var e
End
Definition arithmetic_eq_dec_def:
  arithmetic_eq_dec (a:aexpr) b = (a = b)
End
val decision_spec = ``!a b. (arithmetic_eq_dec a b ==> a = b) /\
                             (~arithmetic_eq_dec a b ==> a <> b)``
val _ = if type_of decision_spec = bool andalso null (free_vars decision_spec)
        then print "BURI_OBLIGATION Normalize.Normalize.arithmetic_eq_dec UNKNOWN\n"
        else raise Fail "arithmetic_eq_dec"
val goals = [
 ("symbolic_preserves", ``!e valuation symbolic_env concrete_env.
    (!i. denote valuation (symbolic_env i) = concrete_env i) ==>
    denote valuation (symbolic symbolic_env e) = keval concrete_env e``),
 ("normalize_preserves", ``!e rho. denote rho (normalize e) = keval rho e``),
 ("arithmetic_eq_dec", decision_spec),
 ("normal_equal_sound", ``!a b. normalize a = normalize b ==>
    !rho. keval rho a = keval rho b``)]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL Normalize.Normalize." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "Normalize.Normalize." goals;
val _ = export_theory();
