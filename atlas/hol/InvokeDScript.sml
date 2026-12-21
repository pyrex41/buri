open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open CaptureDTheory;
val _=new_theory "InvokeD";
Definition semanticD_def:
 semanticD w ⇔ kr w.srcD w.dstD (SUC w.levelD) w.linksD w.leftHeap w.rightHeap
End
Definition specRelatedClosure_def:
 specRelatedClosure w f g ⇔ semanticD w ∧
 ∃i j. f = Proc i ∧ g = Proc j ∧ w.linksD i j
End
Definition specSameRef_def: specSameRef (x:datum) y ⇔ x=y
End
Definition specValueRel_def: specValueRel w x y ⇔ related w.linksD x y
End
Definition specApply_def: specApply f x = Invoke (Lit f) (Lit (Cell x Nil))
End
Definition specComputationRel_def:
 specComputationRel w a b ⇔ computation (kr w.srcD w.dstD w.levelD) w.linksD
   (λk. evalK w.srcD k [] a w.leftHeap) (λk. evalK w.dstD k [] b w.rightHeap)
End
Theorem closure_alias_preservation:
 ∀w a b c e. specRelatedClosure w a c ∧ specRelatedClosure w b e ⇒ (specSameRef a b ⇔ specSameRef c e)
Proof
 rw [specRelatedClosure_def,specSameRef_def,semanticD_def] >>
 metis_tac [kr_base,paired_def,bij_def]
QED
Theorem invoke_delayD:
 evalK p (SUC n) [] (Invoke (Lit f) (Lit xs)) h = evalK p n [] (Enter f xs) h
Proof Cases_on ‘n’ >> simp [evalK_def,nextK_def]
QED
Theorem invoke_enterD:
 computation rel R (λk. evalK p k [] (Enter f xs) h) (λk. evalK q k [] (Enter g ys) t) ⇒
 computation rel R (λk. evalK p k [] (Invoke (Lit f) (Lit xs)) h)
                   (λk. evalK q k [] (Invoke (Lit g) (Lit ys)) t)
Proof
 strip_tac >> irule kr_shift >> simp [CONJUNCT1 evalK_def] >>
 qexistsl_tac [‘λk. evalK p k [] (Enter f xs) h’,‘λk. evalK q k [] (Enter g ys) t’] >>
 simp [CONJUNCT1 evalK_def,invoke_delayD]
QED
Theorem wrong_arityD:
 kr p q (SUC n) R h t ∧ ALOOKUP h.heap i = SOME (NONE,a,l) ∧
 ALOOKUP t.heap j = SOME (NONE,b,r) ⇒
 computation (kr p q n) R (λk. evalK p k [] (Enter (Proc i) (Cell x Nil)) h)
                          (λk. evalK q k [] (Enter (Proc j) (Cell y Nil)) t)
Proof
 simp [computation_def,kr_def] >> rpt strip_tac >>
 rename1 ‘FST (evalK _ k _ _ _) ≠ Timeout’ >> Cases_on ‘k’ >> gvs [evalK_def,bad_def] >>
 qexists_tac ‘SUC 0’ >> simp [evalK_def,bad_def,finishR_def] >>
 qexists_tac ‘R’ >> simp [grows_def,statusR_def,related_nil]
QED
Theorem applyD:
 kr p q (SUC n) R h t ∧ related R (Proc i) (Proc j) ∧ related R x y ⇒
 computation (kr p q n) R (λk. evalK p k [] (Enter (Proc i) (Cell x Nil)) h)
                          (λk. evalK q k [] (Enter (Proc j) (Cell y Nil)) t)
Proof
 strip_tac >> drule_all kr_reentry >> strip_tac >>
 PairCases_on ‘a’ >> PairCases_on ‘b’ >> Cases_on ‘a0’ >> Cases_on ‘b0’ >>
 fs [future_def] >> metis_tac [client_apply,wrong_arityD]
QED
Theorem indirect_application_sound:
 ∀w f g x y. specRelatedClosure w f g ∧ specValueRel w x y ⇒ specComputationRel w (specApply f x) (specApply g y)
Proof
 rw [specRelatedClosure_def,specValueRel_def,specComputationRel_def,specApply_def,semanticD_def] >>
 irule invoke_enterD >> irule applyD >> simp [related_proc]
QED
val _=export_theory();

