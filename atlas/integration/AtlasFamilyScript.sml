open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AtlasSourceTheory AtlasSourceParseTheory;
open AtlasAffineTheory AtlasTreeTheory AtlasRowsTheory AtlasProgramTheory;
val _ = new_theory "AtlasFamily";

(* A structural validation rule for the complete affine template. *)
Definition sourceTemplate_def:
 sourceTemplate =
   [(t "main",[t "program";t "x"],
      call "+" [call "*" [call "hd" [var "program"];var "x"];
                call "hd" [call "tl" [var "program"]]])]
End
Definition targetTemplate_def:
 targetTemplate a b =
   [(t "atlas.main",[t "x"],
      call "+" [call "*" [example_int a;var "x"];example_int b])]
End
Definition coeffs_def:
 coeffs a b = VCons (VNum (NInt a)) (VCons (VNum (NInt b)) VNil)
End
Definition affineShape_def:
 affineShape src ir cert a b ⇔
    entryMatches src ir ∧
    (∃ds. OPTION_MAP numbers (formsN src) =
          SOME (VCons ds (VCons (coeffs a b) VNil)) ∧
          treeDefs ds = SOME sourceTemplate) ∧
    certifiedRows ir cert = SOME (targetTemplate a b)
End

Theorem template_spec:
 ∀a b x. executeDefs sourceTemplate
     (call "main" [datum (coeffs a b);example_int x]) =
   SOME (VDone [] (Normal (VNum (NInt (a*x+b)))))
Proof rpt gen_tac >> EVAL_TAC
QED

Theorem template_target:
 ∀a b x. invokeRows (SOME (targetTemplate a b)) x =
   SOME (VDone [] (Normal (VNum (NInt (a*x+b)))))
Proof rpt gen_tac >> EVAL_TAC
QED

Theorem shape_specializes:
 ∀src ir cert a b. affineShape src ir cert a b ⇒ specializes src ir cert
Proof
 PURE_REWRITE_TAC [affineShape_def,specializes_def] >> rpt gen_tac >> strip_tac >>
 simp [interpretSpec_def,template_spec,template_target,integerResult_def]
QED

Theorem affine_family:
 ∀src ir cert dst a b.
   affineShape src ir cert a b ∧ validatesRows ir cert dst ⇒
   ∀x. interpretSpec src x = SOME (VDone [] (Normal (VNum (NInt (a*x+b))))) ∧
       invokeRows (wireDefs dst) x = interpretSpec src x
Proof
 rpt gen_tac >> strip_tac >>
 ‘specializes src ir cert’ by metis_tac [shape_specializes] >>
 ‘∀x. integerResult (interpretSpec src x) ∧
      invokeRows (wireDefs dst) x = interpretSpec src x’ by metis_tac [specialization_sound] >>
 qpat_x_assum ‘affineShape _ _ _ _ _’ mp_tac >> PURE_REWRITE_TAC [affineShape_def] >> strip_tac >>
 gen_tac >> conj_tac >- simp [interpretSpec_def,template_spec] >> metis_tac []
QED

fun bytes path =
 let val f = BinIO.openIn ("artifact/" ^ path)
 in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;
val src = bytes "input.atlas";
val ir = bytes "program.ir";
val cert = bytes "program.cert";
val dst = bytes "program.kl";
val _ = save_thm ("affine_witness",prove(
 “affineShape ^src ^ir ^cert 3 2 ∧ validatesRows ^ir ^cert ^dst”,
 REWRITE_TAC [affineShape_def] >> EVAL_TAC >> simp [] >> EVAL_TAC >> simp []));
val _ = export_theory();
