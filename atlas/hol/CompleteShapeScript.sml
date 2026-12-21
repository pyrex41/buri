open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open AgendaTheory Work5Theory Sites5Theory Link6Theory IssuedTheory LocalShapeTheory pred_setTheory;

open RowsShapeTheory GraphShapeTheory;
val _=new_theory "CompleteShape";
Definition formS_def:
 formS k (h:datum list) = outputS (idS k)
End
Definition declaredS_def:
 declaredS p out path ⇔
 ∃k h. MEM (k,h) out ∧ MEM path (pathsS (enc [Sym (idS k)]) (THE (ALOOKUP p (idS k))))
End
Theorem localS:
 wfS p ∧ (∀k h. (k,h) ∈ allowedS p s ⇒ rowS p s k h (g k h) (d k h)) ⇒
 local5 (programS p) (linksS p) (allowedS p s) formS g d
Proof
 strip_tac >> simp [local5_def,closedS,formS_def] >> rpt gen_tac >> strip_tac >>
 first_x_assum drule >> simp [rowS_def,historyS_def] >> rw [enc_def]
QED
Theorem root_validS:
 wfS p ⇒ (rootKey s,[]) ∈ allowedS p s
Proof
 simp [wfS_def,allowedS_def,validS_def] >> metis_tac [rootS]
QED
Theorem registersS:
 (∀k h. (k,h) ∈ allowedS p s ⇒ rowS p s k h (g k h) (d k h)) ∧
 set out ⊆ allowedS p s ∧ declaredS p out path ⇒ MEM path (registry6 g out)
Proof
 simp [declaredS_def,SUBSET_DEF,rowS_def] >> metis_tac [member6]
QED
Theorem actual_graphS:
 wfS p ⇒ ∃g d out.
  (∀z. acalls [F;F;F;F;F] [enc (programS p);s] z ⇔
    z = enc [rootKey s;recordsD formS g out;certs5 d out]) ∧
  ALL_DISTINCT (MAP FST out) ∧ set out ⊆ allowedS p s ∧
  (∃h. ALOOKUP out (rootKey s) = SOME h) ∧
  (∀k h. MEM (k,h) out ⇒ rowS p s k h (g k h) (d k h)) ∧
  (∀k h j. MEM (k,h) out ∧ MEM j (linksS p k h) ⇒ ∃t. ALOOKUP out j = SOME t) ∧
  (∀path. declaredS p out path ⇒
   INDEX_OF path (registry6 g out) = SOME (site5 (registry6 g out) path)) ∧
  (∀path other. declaredS p out path ∧ declaredS p out other ⇒
    (site5 (registry6 g out) path = site5 (registry6 g out) other ⇔ path = other))
Proof
 strip_tac >> drule witnessesS >> disch_then (qspec_then ‘s’ strip_assume_tac) >>
 ‘local5 (programS p) (linksS p) (allowedS p s) formS g d’ by metis_tac [localS] >>
 ‘(rootKey s,[]) ∈ allowedS p s’ by metis_tac [root_validS] >>
 drule frontierS >> strip_tac >> drule_all linked6 >> strip_tac >>
 qexistsl_tac [‘g’,‘d’,‘out’] >> simp [] >>
 ‘∀path. declaredS p out path ⇒ MEM path (registry6 g out)’ by metis_tac [registersS] >>
 fs [SUBSET_DEF] >> metis_tac [site_lookup,site_unique]
QED
val _=export_theory();
