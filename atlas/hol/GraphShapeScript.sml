open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open AgendaTheory Work5Theory Sites5Theory Link6Theory IssuedTheory LocalShapeTheory pred_setTheory;

open RowsShapeTheory;
val _=new_theory "GraphShape";
Definition wfS_def:
 wfS p ⇔ ALL_DISTINCT (MAP FST p) ∧ (∃u. ALOOKUP p 2 = SOME u) ∧
 ∀i u j. ALOOKUP p i = SOME u ∧ MEM j (jumpsS u) ⇒
 j ≠ 2 ∧ ∃v. ALOOKUP p j = SOME v
End
Definition idS_def:
 (idS (Cell (Sym i) rest) = i) ∧ (idS _ = 0)
End
Definition validS_def:
 validS p s k ⇔ ∃i u. k = labelS s i ∧ ALOOKUP p i = SOME (u:syntaxS)
End
Definition allowedS_def:
 allowedS p s = {(k,h) | validS p s k ∧ EVERY (validS p s) h}
End
Definition linksS_def:
 linksS p k (h:datum list) = case ALOOKUP p (idS k) of
  NONE => [] | SOME u => MAP keyS (jumpsS u)
End
Theorem rootS:
 labelS s 2 = rootKey s
Proof simp [labelS_def,rootKey_def,patternsS_def,quoteD_def,enc_def]
QED
Theorem getS[simp]:
 idS (labelS s i) = i
Proof simp [idS_def,labelS_def,enc_def]
QED
Theorem idKey[simp]:
 idS (keyS i) = i
Proof simp [idS_def,keyS_def,enc_def]
QED
Theorem helperS:
 i ≠ 2 ⇒ labelS s i = keyS i
Proof simp [labelS_def,patternsS_def,keyS_def,enc_def]
QED
Theorem readyS:
 i ≠ 2 ∧ EVERY (validS p s) h ⇒
 EVERY (ActiveKeys$ancestor (Sym i) ([]:datum list)) h
Proof
 simp [EVERY_MEM,validS_def,ActiveKeysTheory.ancestor_def] >> rpt strip_tac >>
 first_x_assum drule >> strip_tac >> qexistsl_tac [‘Sym i'’,‘patternsS s i'’] >>
 simp [labelS_def] >> strip_tac >> gvs [patternsS_def]
QED
Theorem closedS:
 wfS p ⇒ closed (linksS p) (allowedS p s)
Proof
 simp [wfS_def,closed_def,allowedS_def,validS_def,linksS_def] >>
 rpt strip_tac >> gvs [MEM_MAP] >> metis_tac [helperS]
QED
Theorem frontierS:
 wfS p ⇒ frontier_keys (programS p) (linksS p) (MAP (λ(i,u). (Sym i,0)) p)
Proof
 simp [frontier_keys_def,linksS_def] >> rpt strip_tac >>
 Cases_on ‘ALOOKUP p (idS k)’ >> gvs [MEM_MAP,wfS_def] >>
 res_tac >> simp [MAP_MAP_o,combinTheory.o_DEF,MEM_MAP] >>
 qexists_tac ‘(Sym y,0)’ >> conj_tac >- simp [RawTheory.canonical_def,blanks_def,keyS_def] >> qexists_tac ‘(y,v)’ >> simp [RawTheory.canonical_def,blanks_def,keyS_def] >>
 metis_tac [ALOOKUP_MEM]
QED


Definition historyS_def:
 historyS p k h = if LENGTH h < LENGTH (programS p) then k::h else []
End
Definition rowS_def:
 rowS p s k h y c ⇔
 acalls [F;F;F;T;T;F] [enc (programS p);k;enc (historyS p k h)]
   (item k (outputS (idS k)) y c) ∧ scan F y (linksS p k h) ∧
 surfaceS (enc [Sym (idS k)]) (THE (ALOOKUP p (idS k))) y c ∧
 set (pathsS (enc [Sym (idS k)]) (THE (ALOOKUP p (idS k)))) ⊆ set (sites6 y)
End
Theorem totalS:
 wfS p ∧ (k,h) ∈ allowedS p s ⇒ ∃y c. rowS p s k h y c
Proof
 simp [allowedS_def] >> strip_tac >>
 ‘EVERY (validS p s) (historyS p k h)’ by rw [historyS_def] >>
 qpat_x_assum ‘validS _ _ _’ (strip_assume_tac o REWRITE_RULE [validS_def]) >> gvs [] >>
 mp_tac (Q.SPECL [‘u’,‘enc (formalsS i)’,‘enc (patternsS s i)’,
    ‘historyS p (labelS s i) h’,‘enc [Sym i]’] drivesS) >>
 impl_tac >- (rpt strip_tac >> irule readyS >> fs [wfS_def] >> metis_tac []) >>
 strip_tac >> qexistsl_tac [‘y’,‘c’] >> simp [rowS_def,linksS_def] >>
 irule selectS >> metis_tac []
QED
Theorem witnessesS:
 wfS p ⇒ ∃g d. ∀k h. (k,h) ∈ allowedS p s ⇒ rowS p s k h (g k h) (d k h)
Proof
 strip_tac >>
 ‘∀k h. ∃y c. (k,h) ∈ allowedS p s ⇒ rowS p s k h y c’ by metis_tac [totalS] >>
 pop_assum mp_tac >> simp [SKOLEM_THM]
QED
val _=export_theory();
