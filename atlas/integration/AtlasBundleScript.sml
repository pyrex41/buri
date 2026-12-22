open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory AtlasSourceTheory AtlasSourceParseTheory
     AtlasAffineTheory AtlasTreeTheory AtlasRowsTheory AtlasProgramTheory
     AtlasHistoryTheory;
val _ = new_theory "AtlasBundle";

(* This validation rule applies when allocation preserved all definitions.
   Other lowerings need their own correspondence theorem. *)
Definition sameCore_def:
 sameCore src core ⇔
   ∃defs data. OPTION_MAP numbers (formsN src) =
      SOME (VCons defs (VCons data VNil)) ∧
      OPTION_MAP numbers (formsN core) = SOME defs
End
Definition invokeCore_def:
 invokeCore core input x =
   OPTION_BIND (OPTION_MAP numbers (formsN core)) (λds.
     OPTION_BIND (treeDefs ds) (λdefs.
       OPTION_BIND input (λs.
         executeDefs defs (call "main" [datum s;example_int x]))))
End
Theorem same_core_execution:
 ∀src core. sameCore src core ⇒
   ∀x. invokeCore core (fixedInput src) x = interpretSpec src x
Proof
 PURE_REWRITE_TAC [sameCore_def] >> rpt gen_tac >> strip_tac >>
 simp [invokeCore_def,fixedInput_def,interpretSpec_def]
QED
Theorem core_specialization:
 ∀src core ir cert dst.
   sameCore src core ∧ specializes src ir cert ∧ validatesRows ir cert dst ⇒
   ∀x. integerResult (interpretSpec src x) ∧
       invokeCore core (fixedInput src) x = interpretSpec src x ∧
       invokeRows (wireDefs dst) x = interpretSpec src x
Proof metis_tac [specialization_sound,same_core_execution]
QED
fun bytes path =
 let val f = BinIO.openIn ("candidate/" ^ path)
 in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;
val src = bytes "input.atlas";
val core = bytes "program.core";
val ir = bytes "program.ir";
val cert = bytes "program.cert";
val dst = bytes "program.kl";
val same = save_thm ("candidate_core",prove(“sameCore ^src ^core”,
 REWRITE_TAC [sameCore_def] >> EVAL_TAC >> simp []));
val execution = MP (SPECL [src,core,ir,cert,dst] core_specialization)
    (CONJ same (CONJ candidate_specializes candidate_emits));
val _ = save_thm ("candidate_bundle",
   CONJ candidate_envelope (CONJ candidate_arguments
       (CONJ candidate_history (CONJ same execution))));
val _ = export_theory();
