open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AtlasSourceTheory AtlasSourceParseTheory;
val _ = new_theory "AtlasAffine";

Definition affine_def:
 affine a b x = go 60
   (ELet (t "installed")
    (EDefun (t "atlas.main") [t "x"]
       (call "+" [call "*" [example_int a; var "x"];example_int b]))
    (call "atlas.main" [example_int x])) w0
End

Theorem affine_run:
 !a b x. affine a b x = VDone [] (Normal (VNum (NInt (a * x + b))))
Proof
 rpt gen_tac >> EVAL_TAC
QED

(* Atlas formsN treats every non-Boolean atom as a symbol. Interpret
   decimal literals before calling Búri's KLambda parser. *)
Definition decimal_def:
 decimal (ds:num list) =
   FOLDL (λn d. 10*n+(d-48)) 0 ds
End
Definition numbers_def:
 (numbers (VCons a b) = VCons (numbers a) (numbers b)) ∧
 (numbers (VSym s) =
   if s ≠ [] ∧ EVERY (λc. 48 ≤ c ∧ c ≤ 57) s
   then VNum (NInt (&(decimal s))) else VSym s) ∧
 (numbers v = v)
End
Definition sourceRun_def:
 sourceRun bytes x =
   case OPTION_MAP numbers (formsN bytes) of
     SOME (VCons (VCons d VNil)
       (VCons (VCons (VNum (NInt a)) (VCons (VNum (NInt b)) VNil)) VNil)) =>
       OPTION_MAP (λe. go 100 (ELet (t "installed") e
         (call "main" [call "cons" [example_int a;call "cons" [example_int b;ENil]];
                       example_int x])) w0)
         (buriKLParse$parse [] (VCons (VSym (t "defun")) d))
   | _ => NONE
End
Definition targetRun_def:
 targetRun bytes x =
   OPTION_MAP (λe. go 60 (ELet (t "installed") e
      (call "atlas.main" [example_int x])) w0)
    (OPTION_BIND (OPTION_MAP numbers (formsN bytes)) (buriKLParse$parse []))
End

fun bytes path =
 let val f = BinIO.openIn path
 in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;
val src = bytes "input.atlas";
val dst = bytes "program.kl";
val _ = save_thm ("generated_program", prove(
 “∀x. (case sourceRun ^src x of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F) ∧
      targetRun ^dst x = sourceRun ^src x”,
 gen_tac >> EVAL_TAC >> simp []));
val _ = export_theory();
