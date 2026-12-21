open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open CaptureDTheory AllocateDTheory InvokeDTheory RegistryDTheory AutoEscapeTheory;
val _=new_theory "EscapesD";
Definition startD_def:
 startD p q n xs ys =
 <| srcD := p; dstD := q; levelD := n; linksD := (λi j. F);
 leftHeap := initial; rightHeap := initial; leftSites := idsD xs; rightSites := idsD ys |>
End
Theorem startsD:
 validD (startD p q n xs ys) ∧ semanticD (startD p q n xs ys)
Proof simp [startD_def,validD_def,semanticD_def,kr_empty,uniqueD,empty_world,initial_reservation]
QED
Theorem escapedD:
 validD w ∧ semanticD w ∧ slotD w.linksD a b ∧
 admissiblePair w.srcD w.dstD (SUC w.levelD) w.linksD a b ⇒
 validD (nextD w m a b) ∧ specExtends w (nextD w m a b) ∧
 specRelatedClosure (nextD w m a b)
  (Proc (handleOf w.leftSites m w.leftHeap)) (Proc (handleOf w.rightSites m w.rightHeap))
Proof
 rw [specRelatedClosure_def,semanticD_def,stepD,extendD]
 >- (drule_all semantic_extension >> simp [nextD_def])
 >> simp [nextD_def,join_def]
QED
Theorem captured_valueD:
 u ≠ i ∧ ALOOKUP l i = SOME z ∧ ALOOKUP r i = SOME z' ∧ related R z z' ⇒
 admissiblePair p q n R (SOME u,Var i,l) (SOME u,Var i,r)
Proof
 simp [admissiblePair_def,future_def,computation_def,resumeK_def] >>
 rpt strip_tac >> rename1 ‘FST (evalK _ k _ _ _) ≠ Timeout’ >>
 Cases_on ‘k’ >> gvs [evalK_def,ALOOKUP_def] >> qexists_tac ‘SUC 0’ >>
 simp [finishR_def,evalK_def,ALOOKUP_def] >> qexists_tac ‘S'’ >>
 simp [statusR_def,grows_def] >> metis_tac [related_grows]
QED
Theorem capture_and_apply:
 specEnvRel w l r ∧ semanticD w ∧ u ≠ i ∧ ALOOKUP l i = SOME z ⇒
 let a = (SOME u,Var i,captures (SOME u) (Var i) l);
     b = (SOME u,Var i,captures (SOME u) (Var i) r);
     t = nextD w (Fresh site) a b;
     f = Proc (2*w.leftHeap.supply+1); g = Proc (2*w.rightHeap.supply+1)
 in validD t ∧ specExtends w t ∧ specRelatedClosure t f g ∧
    ∀x y. specValueRel t x y ⇒ specComputationRel t (specApply f x) (specApply g y)
Proof
 simp [LET_THM,specEnvRel_def] >> strip_tac >>
 drule_all visibleD >> strip_tac >>
 ‘bindingsD w.linksD (captures (SOME u) (Var i) l) (captures (SOME u) (Var i) r)’ by
 (simp [captures_def] >> irule (Q.INST [‘P’|->‘λj. MEM j (used (Lam 0 (SOME u) (Var i)))’] filter_related |> BETA_RULE) >> simp []) >>
 mp_tac (Q.INST [‘m’|->‘Fresh site’,‘w’|->‘w’,
 ‘a’|->‘(SOME u,Var i,captures (SOME u) (Var i) l)’,
 ‘b’|->‘(SOME u,Var i,captures (SOME u) (Var i) r)’] escapedD) >>
 simp [slotD_def,handleOf_def] >> impl_tac
 >- (irule captured_valueD >> simp [filtered_slot,used_def] >> metis_tac [filtered_slot,used_def]) >>
 metis_tac [indirect_application_sound]
QED
val _=export_theory();

