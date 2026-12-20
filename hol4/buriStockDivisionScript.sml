open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeHelpersTheory buriSourceReaderTheory buriStockDivisionInputTheory buriObserverEffectsTheory buriNativeTheory;
val _ = new_theory "buriStockDivision";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["source_nodes", "decoded", "program", "operation", "invoke", "rho"];

Definition source_nodes_def:
 source_nodes = OPTION_MAP (MAP buriNativeHelpers$lift)
   (buriSourceReader$read (buriEncoder$ws buriStockDivisionInput$stock_division_source))
End

Definition decoded_def:
 decoded = case source_nodes of SOME xs => buriNative$definitions 20 xs | NONE => NONE
End

Definition program_def:
 program = case decoded of SOME ds => ds | NONE => []
End

Definition operation_def:
 operation rounding name args st =
   buriObserverEffects$Out
     (case (name,args) of ("inexact",[v]) => rounding v
                         | _ => buriNative$external name args) st []
End

Definition invoke_def:
 invoke rounding x y =
   case buriNative$lookup program "non-rational-/" of
     SOME d => buriObserverEffects$eval_with 5 (buriNative$lookup program) (operation rounding)
       (buriNative$arguments (buriNative$params d) [buriNative$Integer x;buriNative$Integer y])
       (buriNative$body d) buriNative$Nil
   | NONE => buriObserverEffects$Out buriNative$Unsupported buriNative$Nil []
End

Definition rho_def:
 rho n d = buriNative$arguments ["x";"y"] [buriNative$Integer n;buriNative$Integer d]
End

val goals = [
("source_decoded", ``decoded = SOME program /\ MAP FST program = ["non-rational-/"]``),
 ("wrapper_shape", ``buriNative$lookup program "non-rational-/" =
   SOME (Def ["x";"y"]
     (Let "result" (Call "/" [Var "x"; Var "y"])
       (If (Call "integer?" [Var "result"]) (Var "result")
           (Call "inexact" [Var "result"]))))``),
 ("division_step", ``!round n d.
   buriObserverEffects$eval_with 4 (buriNative$lookup program) (operation round) (rho n d)
     (Call "/" [Var "x"; Var "y"]) Nil =
   Out (case buriNative$ratio n d of SOME v => Returned v | NONE => Unsupported) Nil []``),
 ("continuation", ``!round n d v.
   buriObserverEffects$eval_with 4 (buriNative$lookup program) (operation round)
     (buriNative$bind (rho n d) "result" v)
     (If (Call "integer?" [Var "result"]) (Var "result") (Call "inexact" [Var "result"])) Nil =
   Out (if buriNative$integral v then Returned v else round v) Nil []``),
("wrapper_contract", ``!round n d.
    invoke round n d = Out
      (case buriNative$ratio n d of
         SOME v => if buriNative$integral v then Returned v else round v
       | NONE => Unsupported) Nil []``),
 ("integral_quotient_is_exact", ``!round n d q.
    buriNative$ratio n d = SOME (Integer q) ==>
    invoke round n d = Out (Returned (Integer q)) Nil []``),
 ("fractional_quotient_delegates", ``!round n d a b.
    buriNative$ratio n d = SOME (Fraction a b) ==>
    a % buriNative$denominator b <> 0 ==>
    invoke round n d = Out (round (Fraction a b)) Nil []``),
 ("precision_loss_permitted_by_wrapper", ``!round.
    invoke round 9007199254740995 2 =
    Out (round (Fraction 9007199254740995 1)) Nil []``),
("rounding_failure_propagates", ``!round n d a b failure.
   buriNative$ratio n d = SOME (Fraction a b) ==>
   a % buriNative$denominator b <> 0 ==>
   round (Fraction a b) = failure ==>
   buriStockDivision$invoke round n d = Out failure Nil []``),
 ("replacement_floor_division", ``!n d.
   (case buriNativeHelpers$invoke "non-rational-/" [Integer n;Integer (buriNative$denominator d)] of
      Returned v => buriNativeHelpers$invoke "kl:floor" [v]
    | r => r) = Returned (Integer (n / buriNative$denominator d))``),
 ("replacement_signed_halving", ``!n.
   (case buriNativeHelpers$invoke "non-rational-/" [Integer n;Integer 2] of
      Returned v => buriNativeHelpers$invoke "kl:floor" [v]
    | r => r) = Returned (Integer (n / 2))``),
 ("unsupported_denominator_profile", ``!round n d.
   d <= 0 ==> buriStockDivision$invoke round n d = Out Unsupported Nil []``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL StockDivision.StockDivision." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "StockDivision.StockDivision." goals;
val _ = export_theory();
