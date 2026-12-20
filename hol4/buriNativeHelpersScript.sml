open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     optionTheory stringTheory buriEncoderFrontendTheory buriSealedTheory
     buriNativeTheory buriNativeRuntimeTheory;
val _ = new_theory "buriNativeHelpers";

Definition lift_def:
 (lift FNil = Nil) /\
 (lift (FSym s) = Symbol (native_string s)) /\
 (lift (FText s) = Text (native_string s)) /\
 (lift (FNum n) = Integer (&n)) /\
 (lift (FPair a b) = Pair (lift a) (lift b))
End
Definition helper_definition_def:
 helper_definition v = case elements v of
   SOME [Symbol name;lam] =>
     (case elements lam of
        SOME [Symbol k;args;b] =>
          if k = "lambda" then
            (case (elements args,decode 100 b) of
               (SOME ps,SOME e) => OPTION_MAP (\ns. (name,Def ns e)) (names ps)
             | _ => NONE)
          else NONE
      | _ => NONE)
 | _ => NONE
End
Definition helper_definitions_def:
 (helper_definitions [] = SOME []) /\
 (helper_definitions (x::xs) =
   case (helper_definition x,helper_definitions xs) of
     (SOME d,SOME ds) => SOME (d::ds)
   | _ => NONE)
End
Definition helpers_def:
 helpers = case elements (lift sealed_helper_template) of
   SOME xs => (case helper_definitions xs of SOME ds => ds | NONE => [])
 | NONE => []
End
Definition invoke_def:
 invoke name args = run 30 helpers name args
End
Definition machine_invoke_def:
 machine_invoke name args = buriNativeRuntime$invoke 20 helpers name args
End

val goals = [
 ("helpers_exact", ``(case elements (lift sealed_helper_template) of
   SOME xs => helper_definitions xs | NONE => NONE) = SOME helpers``),
 ("boolean_identity", ``!b.
   buriNativeHelpers$invoke "kl:_scm.assert-boolean" [Boolean b] = Returned (Boolean b)``),
 ("boolean_type_error", ``!v.
   (case v of Boolean _ => F | _ => T) = T ==>
 buriNativeHelpers$invoke "kl:_scm.assert-boolean" [v] = Raised (Symbol "sealed-encoder") (Text "Expected boolean")``),
 ("exact_integer_classification", ``!z.
   buriNativeHelpers$invoke "kl:buri.exact-integer?" [Integer z] = Returned (Boolean T)``),
 ("inexact_classification", ``!z.
   buriNativeHelpers$invoke "kl:buri.exact-integer?" [Inexact z] = Returned (Boolean F)``),
 ("fraction_classification", ``!n d.
   buriNativeHelpers$invoke "kl:buri.exact-integer?" [Fraction n d] = Returned (Boolean (n % denominator d = 0))``),
 ("symbol_classification", ``!v.
   buriNativeHelpers$invoke "kl:symbol?" [v] = Returned (Boolean (case v of Symbol _ => T | _ => F))``),
 ("integer_spelling", ``!z.
   buriNativeHelpers$invoke "kl:str" [Integer z] = Returned (Text (spelling z))``),
 ("symbol_spelling", ``!s.
   buriNativeHelpers$invoke "kl:str" [Symbol s] = Returned (Text s)``),
 ("exact_division", ``!n d.
   buriNativeHelpers$invoke "non-rational-/" [Integer n;Integer d] =
 case ratio n d of SOME v => Returned v | _ => Unsupported``),
 ("exact_floor", ``!n.
   buriNativeHelpers$invoke "kl:floor" [Integer n] = Returned (Integer n)``),
 ("fractional_floor", ``!n d.
   buriNativeHelpers$invoke "kl:floor" [Fraction n d] = Returned (Integer (n / denominator d))``),
 ("exact_halving", ``!n. (0 <= n) ==>
 (case buriNativeHelpers$invoke "non-rational-/" [Integer n;Integer 2] of
     Returned v => buriNativeHelpers$invoke "kl:floor" [v] | r => r) =
 Returned (Integer (n / 2))``),
 ("natural_halving", ``!n.
   (case buriNativeHelpers$invoke "non-rational-/" [Integer (&n);Integer 2] of
     Returned v => buriNativeHelpers$invoke "kl:floor" [v] | r => r) =
 Returned (Integer (&(n DIV 2)))``),
 ("integer_equality", ``!n m.
   buriNativeHelpers$invoke "kl:=" [Integer n;Integer m] = Returned (Boolean (n = m))``),
 ("machine_boolean_identity", ``!b.
   machine_invoke "kl:_scm.assert-boolean" [Boolean b] = Returned (Boolean b)``),
 ("machine_boolean_error", ``!v.
   (case v of Boolean _ => F | _ => T) = T ==>
 machine_invoke "kl:_scm.assert-boolean" [v] = Raised (Symbol "sealed-encoder") (Text "Expected boolean")``),
 ("machine_integer_classification", ``!z.
   machine_invoke "kl:buri.exact-integer?" [Integer z] = Returned (Boolean T)``),
 ("machine_inexact_classification", ``!z.
   machine_invoke "kl:buri.exact-integer?" [Inexact z] = Returned (Boolean F)``),
 ("machine_symbol_classification", ``!v.
   machine_invoke "kl:symbol?" [v] = Returned (Boolean (case v of Symbol _ => T | _ => F))``),
 ("machine_integer_spelling", ``!z.
   machine_invoke "kl:str" [Integer z] = Returned (Text (spelling z))``),
 ("machine_symbol_spelling", ``!s.
   machine_invoke "kl:str" [Symbol s] = Returned (Text s)``),
 ("machine_integer_equality", ``!n m.
   machine_invoke "kl:=" [Integer n;Integer m] = Returned (Boolean (n = m))``),
 ("machine_floor", ``!z.
   machine_invoke "kl:floor" [Integer z] = Returned (Integer z)``),
 ("machine_fractional_floor", ``!n d.
   machine_invoke "kl:floor" [Fraction n d] = Returned (Integer (n / denominator d))``),
 ("machine_division", ``!n d.
   machine_invoke "non-rational-/" [Integer n;Integer d] =
 case ratio n d of SOME v => Returned v | _ => Unsupported``),
 ("helper_execution_ignores_rebinding", ``!name args v start w w' observed.
   machine_invoke name args = Returned v ==>
 lookup helpers name = SOME start ==>
 concurrent_reaches (lookup helpers)
  ((Enter (arguments (params start) args) (body start),[]),w)
  ((Deliver observed,[]),w') ==> observed = v``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL NativeHelpers.NativeHelpers." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "NativeHelpers.NativeHelpers." goals;
val _ = export_theory();
