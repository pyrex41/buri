open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory listTheory;
val _ = new_theory "buriNativeArithmetic";

Datatype:
  kexpr = KLit int | KVar num
         | KAdd kexpr kexpr | KSub kexpr kexpr
         | KMul kexpr kexpr | KLet kexpr kexpr
End
Datatype:
  sexpr = SLit int | SVar num
         | SAdd sexpr sexpr | SSub sexpr sexpr
         | SMul sexpr sexpr | SLet sexpr sexpr
End

Definition extend_def:
  (extend (rho:num -> int) v 0 = v) /\
  (extend rho v (SUC i) = rho i)
End
Definition keval_def:
  (keval rho (KLit n) = n) /\
  (keval rho (KVar i) = rho i) /\
  (keval rho (KAdd a b) = keval rho a + keval rho b) /\
  (keval rho (KSub a b) = keval rho a - keval rho b) /\
  (keval rho (KMul a b) = keval rho a * keval rho b) /\
  (keval rho (KLet a b) = keval (extend rho (keval rho a)) b)
End
Definition seval_def:
  (seval rho (SLit n) = n) /\
  (seval rho (SVar i) = rho i) /\
  (seval rho (SAdd a b) = seval rho a + seval rho b) /\
  (seval rho (SSub a b) = seval rho a - seval rho b) /\
  (seval rho (SMul a b) = seval rho a * seval rho b) /\
  (seval rho (SLet a b) = seval (extend rho (seval rho a)) b)
End
Definition lower_def:
  (lower (KLit n) = SLit n) /\
  (lower (KVar i) = SVar i) /\
  (lower (KAdd a b) = SAdd (lower a) (lower b)) /\
  (lower (KSub a b) = SSub (lower a) (lower b)) /\
  (lower (KMul a b) = SMul (lower a) (lower b)) /\
  (lower (KLet a b) = SLet (lower a) (lower b))
End

val goals = [
 ("lower_preserves",
  ``!e rho. seval rho (lower e) = keval rho e``)
]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso
     null (type_vars_in_term tm)
  then print ("BURI_GOAL NativeArithmetic." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "NativeArithmetic." goals;
val _ = export_theory();
