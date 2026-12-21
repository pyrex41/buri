open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

val _=new_theory "CaptureD";
Datatype:
 dw = <| srcD : functions; dstD : functions; levelD : num; linksD : links;
         leftHeap : world; rightHeap : world;
         leftSites : datum -> num; rightSites : datum -> num |>
End
Definition bindingsD_def:
 bindingsD R (l:envK) (r:envK) ⇔
 LIST_REL (λx y. FST x = FST y ∧ related R (SND x) (SND y)) l r
End
Definition slotD_def:
 slotD R ((u,a,l):savedK) ((v,b,r):savedK) ⇔ u = v ∧ bindingsD R l r
End
Definition validD_def:
 validD w ⇔ paired slotD w.linksD w.leftHeap w.rightHeap ∧
 reserved w.leftSites w.rightSites w.linksD w.leftHeap w.rightHeap ∧
 uniqueSites w.leftSites ∧ uniqueSites w.rightSites
End
Definition specEnvRel_def:
 specEnvRel w env dst ⇔ validD w ∧ bindingsD w.linksD env dst
End
Definition specScoped_def:
 specScoped (env:envK) binder body ⇔
 ∀i. MEM i (used (Lam 0 binder body)) ⇒ IS_SOME (ALOOKUP env i)
End
Definition specCap_def:
 specCap binder body env = captures binder body env
End
Definition specTargetCap_def:
 specTargetCap binder body dst = captures binder body dst
End
Definition specCapturedRel_def:
 specCapturedRel w cap cap2 ⇔ validD w ∧ bindingsD w.linksD cap cap2
End
Theorem filter_related:
 ∀l r. bindingsD R l r ⇒ bindingsD R (FILTER (λz. P (FST z)) l) (FILTER (λz. P (FST z)) r)
Proof
 simp [bindingsD_def] >> Induct >> Cases_on ‘r’ >> simp [] >>
 rpt strip_tac >> IF_CASES_TAC >> gvs []
QED
Theorem capture_environment_related:
 ∀w env dst binder body. specEnvRel w env dst ∧ specScoped env binder body ⇒ specCapturedRel w (specCap binder body env) (specTargetCap binder body dst)
Proof
 rw [specEnvRel_def,specCapturedRel_def,specCap_def,specTargetCap_def,captures_def] >>
 irule (Q.INST [‘P’|->‘λi. MEM i (used (Lam 0 binder body))’] filter_related |> BETA_RULE) >> simp []
QED
Theorem visibleD:
 ∀l r. bindingsD R l r ⇒ ∀i x. ALOOKUP l i = SOME x ⇒
 ∃y. ALOOKUP r i = SOME y ∧ related R x y
Proof
 simp [bindingsD_def] >> Induct >> Cases_on ‘r’ >> simp [] >>
 gen_tac >> PairCases_on ‘h’ >> PairCases_on ‘h'’ >> simp [ALOOKUP_def] >>
 rpt strip_tac >> BasicProvers.every_case_tac >> gvs [] >> metis_tac []
QED
Theorem persistent_slot:
 persistent slotD
Proof
 rw [persistent_def] >> PairCases_on ‘x’ >> PairCases_on ‘y’ >>
 fs [slotD_def,bindingsD_def] >> irule LIST_REL_mono >>
 qexists_tac ‘λx y. FST x = FST y ∧ related R (SND x) (SND y)’ >>
 simp [] >> metis_tac [related_grows]
QED
val _=export_theory();

