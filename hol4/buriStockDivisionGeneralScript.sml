open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObserverEffectsTheory buriStockDivisionTheory buriCheckedFileIOTheory buriNativeTheory;
val _ = new_theory "buriStockDivisionGeneral";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["operation", "P", "rho", "invoke", "expected", "signed_ratio", "exact_divide"];

Definition operation_def:
 operation divide is_integer round name args =
   buriObserverEffects$return_result
     (case (name,args) of
        ("/",[x;y]) => divide x y
      | ("integer?",[v]) => buriNative$Returned (buriNative$Boolean (is_integer v))
      | ("inexact",[v]) => round v
      | _ => buriNative$external name args)
End

Definition P_def:
 P = buriNative$lookup buriStockDivision$program
End

Definition rho_def:
 rho x y = buriNative$arguments ["x";"y"] [x;y]
End

Definition invoke_def:
 invoke divide classify round x y =
   case P "non-rational-/" of
     SOME d => buriObserverEffects$eval_with 5 P (operation divide classify round)
       (buriNative$arguments (buriNative$params d) [x;y]) (buriNative$body d) buriNative$Nil
   | NONE => buriObserverEffects$Out buriNative$Unsupported buriNative$Nil []
End

Definition expected_def:
 expected divide classify round (x:buriNative$value) (y:buriNative$value) =
   case divide x y of
     buriNative$Returned v => if classify v then buriNative$Returned v else round v
   | r => r
End

Definition signed_ratio_def:
 signed_ratio (n:int) (d:int) =
   if 0 < d then buriNative$ratio n d
   else if d < 0 then buriNative$ratio (-n) (-d)
   else NONE
End

Definition exact_divide_def:
 exact_divide zero_failure x y =
   case (x,y) of
     (buriNative$Integer n,buriNative$Integer d) =>
       (case signed_ratio n d of SOME v => buriNative$Returned v | NONE => zero_failure)
   | _ => buriNative$Unsupported
End

val goals = [
("divide_stage", ``!divide classify round x y.
    buriObserverEffects$eval_with 4 P (operation divide classify round) (rho x y)
      (Call "/" [Var "x";Var "y"]) Nil =
    Out (divide x y) Nil []``),
 ("continuation", ``!divide classify round x y v.
    buriObserverEffects$eval_with 4 P (operation divide classify round)
      (buriNative$bind (rho x y) "result" v)
      (If (Call "integer?" [Var "result"]) (Var "result") (Call "inexact" [Var "result"])) Nil =
    Out (if classify v then Returned v else round v) Nil []``),
 ("all_value_wrapper_contract", ``!divide classify round x y.
    invoke divide classify round x y = Out (expected divide classify round x y) Nil []``),
 ("division_failure_is_not_rounded", ``!divide classify round x y failure.
    divide x y = failure ==> buriObserverEffects$failed failure ==>
    invoke divide classify round x y = Out failure Nil []``),
 ("positive_profile_preserved", ``!n p.
    signed_ratio n (buriNative$denominator p) = buriNative$ratio n (buriNative$denominator p)``),
 ("negative_denominator_normalized", ``!n p.
    signed_ratio n (-(buriNative$denominator p)) = buriNative$ratio (-n) (buriNative$denominator p)``),
 ("signed_exact_wrapper", ``!zero_failure round n d.
    buriObserverEffects$failed zero_failure ==>
    invoke (exact_divide zero_failure) buriNative$integral round (Integer n) (Integer d) =
    Out (case signed_ratio n d of
           SOME v => if buriNative$integral v then Returned v else round v
         | NONE => zero_failure) Nil []``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL StockDivisionGeneral.StockDivisionGeneral." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "StockDivisionGeneral.StockDivisionGeneral." goals;
val _ = export_theory();
