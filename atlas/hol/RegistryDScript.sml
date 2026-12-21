open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open numpairTheory Sites5Theory Link6Theory RawTheory;
val _=new_theory "RegistryD";
Definition codeD_def:
 (codeD Nil = npair 0 0) ∧
 (codeD (Proc i) = npair 1 i) ∧
 (codeD (Sym i) = npair 2 i) ∧
 (codeD (Num i) = npair 3 (npair (if i < 0 then 1 else 0) (integer$Num i))) ∧
 (codeD (Cell x y) = npair 4 (npair (codeD x) (codeD y)))
End
Theorem code_distinct:
 ∀a b. codeD a = codeD b ⇒ a = b
Proof
 Induct >> Cases_on ‘b’ >> simp [codeD_def,integerTheory.Num_EQ] >>
 rpt strip_tac >> gvs [] >> TRY (metis_tac [] >> NO_TAC) >>
 BasicProvers.every_case_tac >> gvs [] >> intLib.ARITH_TAC
QED
(* Extend the finite registry to a total injection. On every registered
   path the number is exactly the linker's first index. *)
Definition idsD_def:
 idsD reg path = if MEM path reg then site5 reg path else LENGTH reg + codeD path
End
Theorem registeredD:
 MEM path reg ⇒ INDEX_OF path reg = SOME (idsD reg path) ∧ idsD reg path < LENGTH reg
Proof
 strip_tac >> drule site_lookup >> simp [idsD_def,INDEX_OF_eq_SOME]
QED
Theorem uniqueD:
 uniqueSites (idsD reg)
Proof
 rw [uniqueSites_def] >> Cases_on ‘MEM s reg’ >> Cases_on ‘MEM z reg’
 >- metis_tac [registeredD,INDEX_OF_eq_SOME]
 >> TRY (drule registeredD >> strip_tac) >> gvs [idsD_def] >> TRY decide_tac >> metis_tac [code_distinct]
QED
Theorem shared_across_keys:
 MEM (k,h) out ∧ MEM path (sites6 (g k h)) ∧
 MEM (j,t) out ∧ MEM other (sites6 (g j t)) ⇒
 (FST (allocate (idsD (registry6 g out)) (Shared path) a w) =
  FST (allocate (idsD (registry6 g out)) (Shared other) b u) ⇔ path = other) ∧
 INDEX_OF path (registry6 g out) = SOME (idsD (registry6 g out) path) ∧
 INDEX_OF other (registry6 g out) = SOME (idsD (registry6 g out) other)
Proof
 strip_tac >> metis_tac [shared_stable,shared_separate,uniqueD,registeredD,member6]
QED
val _=export_theory();

