open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open CaptureDTheory AllocateDTheory InvokeDTheory EscapesDTheory RegistryDTheory ContractGraphTheory RetimingTheory DialogTheory;
val _=new_theory "ClientsD";
Theorem shared_applyD:
 validD w ∧ semanticD w ⇒
 let a = (SOME i,Var i,[]);
     t = nextD w (Shared z) a a;
     f = Proc (2*w.leftSites z); g = Proc (2*w.rightSites z)
 in validD t ∧ specExtends w t ∧ specRelatedClosure t f g ∧
    ∀x y. specValueRel t x y ⇒ specComputationRel t (specApply f x) (specApply g y)
Proof
 strip_tac >>
 mp_tac (Q.INST [‘m’|->‘Shared z’,‘w’|->‘w’,‘a’|->‘(SOME i,Var i,[])’,‘b’|->‘(SOME i,Var i,[])’] escapedD) >>
 simp [LET_THM,slotD_def,bindingsD_def,identity_pair,handleOf_def] >>
 metis_tac [indirect_application_sound]
QED
Theorem reindexedD:
 z ≠ h ⇒
 let a = (SOME i,Var i,[]);
     t = nextD (startD p q n [z;h] [h;z]) (Shared z) a a
 in specRelatedClosure t (Proc 0) (Proc 2) ∧
    ∀x y. specValueRel t x y ⇒ specComputationRel t (specApply (Proc 0) x) (specApply (Proc 2) y)
Proof
 strip_tac >>
 mp_tac (Q.INST [‘w’|->‘startD p q n [z;h] [h;z]’] shared_applyD) >>
 simp [startsD,LET_THM] >>
 simp [startD_def,idsD_def,Sites5Theory.site5_def,INDEX_OF_def,INDEX_FIND_def]
QED
Theorem client_replayD:
 closedB p q N ∧ worlds (certB p q N) w t ⇒
 ∀ks out. replay p (λk. evalK p k [] (Invoke (Lit f) (Lit xs)) w) ks out ⇔
           replay q (λk. evalK q k [] (Invoke (Lit f) (Lit xs)) t) ks out
Proof
 strip_tac >> irule clientsB >> qexists_tac ‘N’ >> simp [] >>
 irule certB_invoke >> conj_tac >> irule certB_value >> simp [leaf_def]
QED
val _=export_theory();
