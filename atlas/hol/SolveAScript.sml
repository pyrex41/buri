open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

open GenerateContractTheory;

open SearchATheory ProverATheory;
open ShenSearchTheory; val _=new_theory "SolveA";
Theorem cross_source:
 ∀xs. srcCross f xs ys = crossA f xs ys
Proof Induct >> simp [srcCross_def,crossA_def] >> gen_tac >> AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM]
QED
Theorem proj_source:
 ∀xs. srcProj f xs = FLAT (MAP (projectA f) xs)
Proof Induct >> simp [srcProj_def] >> gen_tac >> simp [projectA_def] >> Cases_on ‘resultC h’ >> simp [srcSelect_def,projectA_def]
QED
Theorem fetch_source:
 ∀ctx. srcFetch ctx i = variableA ctx i
Proof
 Induct >> simp [srcFetch_def,variableA_def,ALOOKUP_def] >>
 Cases_on ‘h’ >> rw [srcFetch_def,ALOOKUP_def] >> gvs [variableA_def]
QED
Theorem pick_source:
 ∀xs. srcPick ctx e k xs = FIND (checkC ctx e k) xs
Proof Induct >> simp [srcPick_def,FIND_thm]
QED
Theorem search_source:
 ∀ctx e k u. derivesC ctx e k u ⇒ srcSearch ctx e = proofsA ctx e
Proof
 ‘(λp. WeakenC p) = WeakenC’ by simp [FUN_EQ_THM] >> gen_tac >> ho_match_mp_tac (Q.SPEC ‘ctx’ derivesC_ind) >>
 simp [srcSearch_def,proofsA_def,srcChoices_def,choicesA_def,cross_source,proj_source,fetch_source,ETA_THM]
QED
Theorem solve_source:
 derivesC ctx e k u ⇒ srcSolve ctx e k = specProve ctx e k
Proof simp [srcSolve_def,specProve_def,pick_source] >> metis_tac [search_source]
QED
Theorem executable_synthesis:
 derivesC ctx e k u ⇒ ∃pf. srcSolve ctx e k = SOME pf ∧ checkC ctx e k pf ∧ (quietC pf ⇔ u)
Proof metis_tac [solve_source,contract_synthesis_total,contract_synthesis_correct]
QED
val _=export_theory();


