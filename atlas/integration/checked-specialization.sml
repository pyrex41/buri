open AtlasSourceTheory AtlasNativeTheory AtlasSourceLinkTheory;
val _ = new_theory "AtlasChecked";

Definition checkerAccepts_def:
 checkerAccepts P p s r d ⇔
  ∃m w fuel. sourceStore shenFile=SOME m ∧
    buriKLMetatheory$run P (λw q. (REof,())) (λw. NONE) I fuel
      <|ctl:=Eval (inputU p s r d w) (ECall (of_string "cc.verify")
       [EVar [0];EVar [1];EVar [2];EVar [3];EVar [4]]);kont:=[];mem:=m|> () =
      VDone [] (Normal (VBool T))
End

Theorem checked_specialization:
 ∀P p s. P.stack_limit=NONE ∧ allocationWF p ⇒
  ∃r d. (∀a b. specOnline p s a b ⇔ a=r ∧ b=d) ∧
    checkerAccepts P p s r d ∧
    ∀x. specObsEq (specRun p [s;x]) (specRun r [x])
Proof
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [‘p’,‘s’] universal_supercompiler_correctness) >>
 impl_tac >- simp [] >>
 disch_then (qx_choosel_then [‘r’,‘d’] strip_assume_tac) >>
 qexistsl_tac [‘r’,‘d’] >>
 simp [checkerAccepts_def,GSYM source_acceptance]
QED

Theorem online_correct:
 ∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ∧ specOnline p s r d ⇒
    checkerAccepts P p s r d ∧
    ∀x. specObsEq (specRun p [s;x]) (specRun r [x])
Proof
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [‘P’,‘p’,‘s’] checked_specialization) >>
 simp [] >> metis_tac []
QED
val _ = export_theory();
