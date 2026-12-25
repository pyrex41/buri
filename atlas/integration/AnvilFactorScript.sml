open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AtlasSourceTheory AtlasSourceParseTheory;
val _ = new_theory "AnvilFactor";

(* Parse unsigned and signed decimal literals before calling Buri's KLambda parser. *)
Definition decimal_def:
  decimal (ds:num list) =
    FOLDL (λn d. 10*n+(d-48)) 0 ds
End

Definition numbers_def:
  (numbers (VCons a b) = VCons (numbers a) (numbers b)) ∧
  (numbers (VSym s) =
    case s of
      [] => VSym []
    | c::cs =>
        if c = 45 ∧ cs ≠ [] ∧ EVERY (λd. 48 ≤ d ∧ d ≤ 57) cs
        then VNum (NInt (-( &(decimal cs) )))
        else if EVERY (λd. 48 ≤ d ∧ d ≤ 57) (c::cs)
        then VNum (NInt (&(decimal (c::cs))))
        else VSym (c::cs)) ∧
  (numbers v = v)
End

Definition factorRun_def:
  factorRun bytes x =
    OPTION_MAP (λe. go 60 (ELet (t "installed") e
       (call "factor-fold" [example_int x])) w0)
     (OPTION_BIND (OPTION_MAP numbers (formsN bytes)) (buriKLParse$parse []))
End

fun bytes path =
  let val f = BinIO.openIn path
  in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;

val spec = bytes "spec.kl";
val res = bytes "residual.kl";

val _ = save_thm ("anvil_factor_fold", prove(
  “∀x. (case factorRun ^spec x of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F) ∧
       factorRun ^res x = factorRun ^spec x”,
  gen_tac >> EVAL_TAC >> simp []));

val _ = export_theory();
