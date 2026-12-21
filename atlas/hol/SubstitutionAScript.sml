open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

open GenerateContractTheory;

val _=new_theory "SubstitutionA";
(* The contract grammar has no binders. Lookup uses the first visible entry. *)
Definition specCaptureAvoid_def:
 (specCaptureAvoid sub (Var i) = sub i) ∧
 (specCaptureAvoid sub (Prim k a) = Prim k (specCaptureAvoid sub a)) ∧
 (specCaptureAvoid sub (More a b) = More (specCaptureAvoid sub a) (specCaptureAvoid sub b)) ∧
 (specCaptureAvoid sub e = e)
End
Definition specScopedSub_def:
 specScopedSub ctx dst sub ⇔ ∀i k. ALOOKUP ctx i = SOME k ⇒
 ∃pf. checkC dst (sub i) k pf
End
Theorem map_evidence:
 ∀pf. validC ctx pf ∧ specScopedSub ctx dst sub ⇒
 ∃pf2. checkC dst (specCaptureAvoid sub (codeC pf)) (resultC pf) pf2
Proof
 Induct >> simp [validC_def] >> rpt strip_tac
 >- metis_tac [specScopedSub_def,codeC_def,specCaptureAvoid_def,resultC_def]
 >- (qexists_tac ‘GiveC d’ >> simp [checkC_def,validC_def,codeC_def,specCaptureAvoid_def,resultC_def])
 >> res_tac
 >- (qexists_tac ‘BuildC b pf2'' pf2’ >> Cases_on ‘b’ >>
     fs [checkC_def] >> simp [checkC_def,validC_def,codeC_def,specCaptureAvoid_def,resultC_def])
 >- (qexists_tac ‘EventC pf2’ >> fs [checkC_def] >> simp [checkC_def,validC_def,codeC_def,specCaptureAvoid_def,resultC_def])
 >- (qexists_tac ‘ProjectC b c0 c pf2’ >> fs [checkC_def] >>
     simp [checkC_def,validC_def,codeC_def,specCaptureAvoid_def,resultC_def])
 >> qexists_tac ‘WeakenC pf2’ >> fs [checkC_def] >> simp [checkC_def,validC_def,codeC_def,specCaptureAvoid_def,resultC_def]
QED
Theorem proof_context_sound:
 ∀ctx e k pf sub dst. checkC ctx e k pf ∧ specScopedSub ctx dst sub ⇒ ∃pf2. checkC dst (specCaptureAvoid sub e) k pf2
Proof metis_tac [checkC_def,map_evidence]
QED
val _=export_theory();

