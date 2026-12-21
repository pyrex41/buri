open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open CaptureDTheory;
val _=new_theory "AllocateD";
Definition specAlloc_def:
 specAlloc w (mode,u,a,b:expr) l = allocate w.leftSites mode (u,a,l) w.leftHeap
End
Definition specAllocTarget_def:
 specAllocTarget w (mode,u,a:expr,b) r = allocate w.rightSites mode (u,b,r) w.rightHeap
End
Definition specExtends_def:
 specExtends w z ⇔ grows w.linksD z.linksD ∧
 z.srcD = w.srcD ∧ z.dstD = w.dstD ∧ z.levelD = w.levelD ∧
 z.leftSites = w.leftSites ∧ z.rightSites = w.rightSites ∧
 w.leftHeap.supply ≤ z.leftHeap.supply ∧ w.rightHeap.supply ≤ z.rightHeap.supply
End
Definition specRelatedAlloc_def:
 specRelatedAlloc z x y ⇔ validD z ∧ z.leftHeap = SND x ∧ z.rightHeap = SND y ∧
 ∃i j. FST x = OK (Proc i) ∧ FST y = OK (Proc j) ∧ z.linksD i j
End
Definition nextD_def:
 nextD w m a b =
 w with <| linksD := join w.linksD (handleOf w.leftSites m w.leftHeap) (handleOf w.rightSites m w.rightHeap);
 leftHeap := SND (allocate w.leftSites m a w.leftHeap);
 rightHeap := SND (allocate w.rightSites m b w.rightHeap) |>
End
Theorem supplyD:
 w.supply ≤ (SND (allocate f m a w)).supply
Proof Cases_on ‘m’ >> simp [allocate_def,advance_def]
QED
Theorem stepD:
 validD w ∧ slotD w.linksD a b ⇒ validD (nextD w m a b)
Proof
 simp [nextD_def,validD_def,reservation_grows] >> strip_tac >>
 simp [allocate_def] >> irule install >> simp [persistent_slot,address_compatible] >>
  metis_tac [persistent_slot,persistent_def,join_extends]
QED
Theorem extendD:
 specExtends w (nextD w m a b)
Proof simp [specExtends_def,nextD_def,supplyD,join_extends]
QED
Theorem allocation_world_extension:
 ∀w site cap cap2. specCapturedRel w cap cap2 ⇒ ∃w2. specExtends w w2 ∧ specRelatedAlloc w2 (specAlloc w site cap) (specAllocTarget w site cap2)
Proof
 rpt gen_tac >> PairCases_on ‘site’ >> simp [specCapturedRel_def] >> strip_tac >>
 qexists_tac ‘nextD w site0 (site1,site2,cap) (site1,site3,cap2)’ >>
 simp [extendD,specRelatedAlloc_def,specAlloc_def,specAllocTarget_def] >>
 conj_tac >- (irule stepD >> simp [slotD_def]) >>
 simp [nextD_def,allocate_def,join_def]
QED
Theorem semantic_extension:
 validD w ∧ kr w.srcD w.dstD n w.linksD w.leftHeap w.rightHeap ∧
 admissiblePair w.srcD w.dstD n w.linksD a b ⇒
 kr w.srcD w.dstD n (nextD w mode a b).linksD (nextD w mode a b).leftHeap (nextD w mode a b).rightHeap
Proof
 simp [nextD_def,allocate_def,validD_def,admissiblePair_def] >> strip_tac >>
 irule kr_install >> simp [address_compatible] >>
 metis_tac [future_monotone,persistent_def,join_extends]
QED
val _=export_theory();

