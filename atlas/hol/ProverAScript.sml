open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

open GenerateContractTheory;

val _=new_theory "ProverA";
open SearchATheory;
Theorem cross_member:
 MEM a xs ∧ MEM b ys ⇒ MEM (BuildC f a b) (crossA f xs ys)
Proof simp [crossA_def,MEM_FLAT,MEM_MAP] >> strip_tac >> qexists_tac ‘MAP (BuildC f a) ys’ >> simp [MEM_MAP] >> metis_tac []
QED
Theorem select_member:
 MEM a xs ∧ resultC a = PairV p q ⇒ MEM (ProjectC f p q a) (FLAT (MAP (projectA f) xs))
Proof
 simp [MEM_FLAT,MEM_MAP] >> strip_tac >> qexists_tac ‘projectA f a’ >>
 conj_tac >- metis_tac [] >> simp [projectA_def]
QED
Theorem weaken_member:
 ∀ctx e k u. derivesC ctx e k u ⇒ ∃xs. proofsA ctx e = choicesA xs
Proof
 gen_tac >> ho_match_mp_tac (Q.SPEC ‘ctx’ derivesC_ind) >> rpt strip_tac >>
 simp [proofsA_def] >> metis_tac []
QED
Theorem weaker:
 ∀ctx e k u. derivesC ctx e k u ∧ (∃pf. MEM pf (proofsA ctx e) ∧ checkC ctx e k pf) ⇒
 ∃pf. MEM pf (proofsA ctx e) ∧ checkC ctx e AnyV pf
Proof
 rpt strip_tac >> drule weaken_member >> strip_tac >> fs [choicesA_def,MEM_MAP,checkC_def] >>
 Cases_on ‘MEM pf xs’ >- (qexists_tac ‘WeakenC pf’ >> simp [validC_def,codeC_def,resultC_def]) >>
 gvs [] >> qexists_tac ‘WeakenC y’ >> simp [validC_def,codeC_def,resultC_def]
QED
Theorem choices_intro:
 MEM a xs ⇒ MEM a (choicesA xs)
Proof simp [choicesA_def]
QED
Theorem synth_complete:
 ∀ctx e k u. derivesC ctx e k u ⇒ ∃pf. MEM pf (proofsA ctx e) ∧ checkC ctx e k pf
Proof
 gen_tac >> ho_match_mp_tac (Q.SPEC ‘ctx’ derivesC_strongind) >> rpt strip_tac
 >| [qexists_tac ‘UseC i k’, qexists_tac ‘GiveC x’, qexists_tac ‘BuildC T pf pf'’,
 qexists_tac ‘BuildC F pf pf'’, qexists_tac ‘EventC pf’, qexists_tac ‘ProjectC T k q pf’,
 qexists_tac ‘ProjectC F p k pf’, metis_tac [weaker]] >>
 fs [checkC_def] >> simp [proofsA_def,validC_def,codeC_def,resultC_def] >>
 irule choices_intro >> simp [variableA_def,MEM_MAP] >> metis_tac [select_member,cross_member]
QED



Theorem findA:
 ∀xs. ((∃x. MEM x xs ∧ P x) ⇒ ∃x. FIND P xs = SOME x) ∧
 (∀x. FIND P xs = SOME x ⇒ P x ∧ MEM x xs)
Proof Induct >> simp [FIND_thm] >> rw [] >> metis_tac []
QED
Definition silentA_def:
 (silentA (More a b) ⇔ silentA a ∧ silentA b) ∧
 (silentA (Prim opn a) ⇔ opn ≠ PerformK ∧ silentA a) ∧
 (silentA e ⇔ T)
End
Theorem silent_proof:
 ∀pf. silentA (codeC pf) ⇔ quietC pf
Proof Induct >> simp [codeC_def,quietC_def,silentA_def] >> rw [silentA_def]
QED
Theorem contract_synthesis_total:
 ∀ctx e k u. derivesC ctx e k u ⇒ ∃pf. specProve ctx e k = SOME pf
Proof rw [specProve_def] >> metis_tac [synth_complete,findA]
QED
Theorem contract_synthesis_correct:
 ∀ctx e k u pf. derivesC ctx e k u ∧ specProve ctx e k = SOME pf ⇒ checkC ctx e k pf ∧ (quietC pf ⇔ u)
Proof
 simp [specProve_def] >> rpt gen_tac >> strip_tac >>
 ‘checkC ctx e k pf’ by metis_tac [findA] >>
 drule proof_exists >> strip_tac >> fs [checkC_def] >> metis_tac [silent_proof]
QED
Definition specTypedArgs_def:
 specTypedArgs ctx args ⇔ ∃k u. derivesC ctx args k u
End
Definition specInfer_def:
 specInfer ctx args = resultC (THE (FIND (λa. validC ctx a ∧ codeC a = args) (proofsA ctx args)))
End
Theorem inferredA:
 specTypedArgs ctx args ⇒ ∃pf. checkC ctx args (specInfer ctx args) pf
Proof
 rw [specTypedArgs_def] >> drule synth_complete >> strip_tac >>
 mp_tac (Q.ISPECL [‘λa. validC ctx a ∧ codeC a = args’,‘proofsA ctx args’] (GEN_ALL findA)) >>
 simp [] >> strip_tac >>
 ‘∃x. FIND (λa. validC ctx a ∧ codeC a = args) (proofsA ctx args) = SOME x’ by
 metis_tac [checkC_def] >>
 qexists_tac ‘x’ >> simp [specInfer_def,checkC_def] >> metis_tac []
QED
Theorem argument_shape_sound:
 ∀p env args ctx w n z t. specTypedArgs ctx args ∧ contextC ctx env ∧ evalK p n env args w = (OK z,t) ⇒ satC (specInfer ctx args) z
Proof metis_tac [inferredA,checker_sound]
QED
val _=export_theory();

