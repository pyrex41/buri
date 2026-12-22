open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AtlasSourceTheory AtlasSourceParseTheory;
open AtlasArgumentsTheory AtlasAffineTheory AtlasTreeTheory AtlasRowsTheory;
val _ = new_theory "AtlasProgram";

(* Reject atoms whose Shen and wire classifications could diverge. *)
Definition dataAtom_def:
 dataAtom (cs:num list) ⇔
   case cs of [] => F | c::rest =>
     if 48 ≤ c ∧ c ≤ 57 then
       LENGTH cs ≤ 9 ∧ EVERY (λd. 48 ≤ d ∧ d ≤ 57) cs
     else (97 ≤ c ∧ c ≤ 122 ∨ MEM c [42;43;60;61;63;95]) ∧
       EVERY (λd. 97 ≤ d ∧ d ≤ 122 ∨ 48 ≤ d ∧ d ≤ 57 ∨
                  MEM d [42;43;45;46;60;61;63;95]) rest
End
Definition dataForm_def:
 (dataForm (VCons a b) ⇔ dataForm a ∧ dataForm b) ∧
 (dataForm (VSym s) ⇔ dataAtom s) ∧
 (dataForm VNil ⇔ T) ∧
 (dataForm _ ⇔ F)
End
Definition canonicalForm_def:
 canonicalForm bytes ⇔ case formsN bytes of SOME v => dataForm v | NONE => F
End
(* This checks key alignment and proof count. Derivation validity still
   requires the Shen checker and its separate semantic link. *)
Definition alignedTape_def:
 (alignedTape VNil VNil VNil ⇔ T) ∧
 (alignedTape (VCons row rs) (VCons proof ps) (VCons record ws) ⇔
    (case (row,record) of
       (VCons key _,VCons k (VCons history VNil)) => key = k
     | _ => F) ∧ alignedTape rs ps ws) ∧
 (alignedTape _ _ _ ⇔ F)
End
Definition envelope_def:
 envelope ir pr tape ⇔
  case (formsN ir,formsN pr,formsN tape) of
   (SOME (VCons key (VCons rows VNil)),
    SOME (VCons (VSym tag) (VCons root (VCons proofs VNil))),SOME ws) =>
     tag = t "atlas-v3" ∧ root = key ∧ alignedTape rows proofs ws
  | _ => F
End

(* A proof-producing instance check. The source reader and the residual
   row reader are independent of the emitted program reader. *)
Definition interpretSpec_def:
 interpretSpec bytes x =
   case OPTION_MAP numbers (formsN bytes) of
     SOME (VCons ds (VCons data VNil)) =>
       OPTION_BIND (treeDefs ds) (λdefs.
         executeDefs defs (call "main" [datum data;example_int x]))
   | _ => NONE
End
Definition invokeRows_def:
 invokeRows ds x =
   OPTION_BIND ds (λdefs. executeDefs defs (call "atlas.main" [example_int x]))
End
Definition integerResult_def:
 integerResult result ⇔
  case result of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F
End
Definition specializes_def:
 specializes src ir cert ⇔ entryMatches src ir ∧
    ∀x. integerResult (interpretSpec src x) ∧
        invokeRows (certifiedRows ir cert) x = interpretSpec src x
End
Theorem specialization_sound:
 ∀src ir cert dst.
   specializes src ir cert ∧ validatesRows ir cert dst ⇒
   ∀x. integerResult (interpretSpec src x) ∧
       invokeRows (wireDefs dst) x = interpretSpec src x
Proof
 simp [specializes_def,validatesRows_def] >> metis_tac []
QED

(* The trace supplies only the binary argument shape. Decode the
   specialization key and the input datum independently. *)
Definition argumentPattern_def:
 argumentPattern ir =
   case OPTION_MAP numbers (formsN ir) of
    SOME (VCons (VCons (VSym f)
      (VCons (VCons (VCons (VSym q) (VCons s VNil))
                    (VCons (VSym h) VNil)) VNil)) _) =>
      if f = t "main" ∧ q = t "q" ∧ h = t "hole" then
        SOME (Both (Static s) (Both Hole (Static VNil))) else NONE
   | _ => NONE
End
Definition fixedInput_def:
 fixedInput src =
   case OPTION_MAP numbers (formsN src) of
     SOME (VCons ds (VCons s VNil)) => SOME s
   | _ => NONE
End
Definition argumentContract_def:
 argumentContract src ir ⇔
   case (fixedInput src,argumentPattern ir) of
     (SOME s,SOME pat) => ∀x. fitsArgs pat (VCons s (VCons x VNil))
   | _ => F
End

fun bytes path =
 let val f = BinIO.openIn path
 in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;
val src = bytes "candidate/input.atlas";
val ir = bytes "candidate/program.ir";
val cert = bytes "candidate/program.cert";
val dst = bytes "candidate/program.kl";
val pr = bytes "candidate/program.proof";
val tape = bytes "candidate/program.tape";
val _ = save_thm ("candidate_envelope",prove(
 “canonicalForm ^src ∧ canonicalForm ^ir ∧ canonicalForm ^cert ∧
   canonicalForm ("(" ++ ^dst ++ ")") ∧ envelope ^ir ^pr ^tape”, EVAL_TAC));
val fixed = EVAL “fixedInput ^src”;
val pattern = EVAL “argumentPattern ^ir”;
val _ = save_thm ("candidate_arguments",prove(
 “argumentContract ^src ^ir”,
 PURE_REWRITE_TAC [argumentContract_def,fixed,pattern] >>
 simp [static_dynamic_arguments]));
val sem = save_thm ("candidate_specializes",prove(
 “specializes ^src ^ir ^cert”, REWRITE_TAC [specializes_def] >> conj_tac
 >- EVAL_TAC >> gen_tac >> EVAL_TAC));
val emit = save_thm ("candidate_emits",prove(
 “validatesRows ^ir ^cert ^dst”, EVAL_TAC));
val _ = save_thm ("candidate_correct",MP (SPECL [src,ir,cert,dst] specialization_sound)
                                          (CONJ sem emit));
val _ = export_theory();
