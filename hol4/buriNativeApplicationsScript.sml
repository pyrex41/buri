open HolKernel Parse boolLib bossLib arithmeticTheory listTheory stringTheory optionTheory
     buriSealedTheory buriConstructorInputTheory buriNativeTheory buriNativeRuntimeTheory
     buriNativeSimulationTheory buriNativeHelpersTheory;
val _ = new_theory "buriNativeApplications";
val _ = numLib.prefer_num();

val goals = [
("constructor_machine_program", ``!sa sb sc na nb nc aa ab ac ba bb bc.
 ?steps. buriNativeRuntime$invoke steps constructor_program "kl:buri.sealed-program"
 [L [record sa na aa ba;record sb nb ab bb;record sc nc ac bc]] =
 Returned (L [Symbol "letrec";
   append_values
    (case elements (buriNativeHelpers$lift sealed_helper_template) of SOME xs => xs | NONE => [])
    (L [native_binding na aa ba;native_binding nb ab bb;native_binding nc ac bc]);
   Symbol "kl:buri.wire"])``),
 ("constructor_machine_request", ``!program.
 ?steps. buriNativeRuntime$invoke steps constructor_program "kl:buri.sealed-request" [program] =
 Returned (L [Symbol "eval";L [Symbol "quote";program];
  L [Symbol "environment";L [Symbol "quote";
    Pair (Symbol "only") (Pair (L [Symbol "chezscheme"]) (buriNativeHelpers$lift sealed_imports))]]])``),
 ("constructor_machine_rejects_missing", ``?steps. buriNativeRuntime$invoke steps constructor_program "kl:buri.sealed-program" [Nil] =
 Raised (Symbol "buri.sealed-targets") (Text "Sealed encoder requires exactly three observed pairs")``),
 ("constructor_machine_rejects_bad_definition", ``?steps. buriNativeRuntime$invoke steps constructor_program "kl:buri.sealed-definition" [Nil] =
 Raised (Symbol "buri.sealed-definition") (Text "Sealed encoder requires a procedure definition")``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL NativeApplications." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "NativeApplications." goals;
val _ = export_theory();
