open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open AgendaTheory Work5Theory Sites5Theory Link6Theory IssuedTheory LocalShapeTheory pred_setTheory;

open RowsShapeTheory GraphShapeTheory Checked6Theory;
val _=new_theory "IssueShape";
Definition machineS_def:
 (machineS reg z (DoneS v) = Lit v) ∧
 (machineS reg z (SendS u) = Prim PerformK (More (machineS reg (Cell (Num 0) z) u) (Lit Nil))) ∧
 (machineS reg z (BindS pol n u) = Lam (site5 reg z) (SOME n)
      (machineS reg (Cell (Num 0) z) u)) ∧
 (machineS reg z (JumpS i) = Named i (Lit Nil))
End
Definition codeS_def:
 codeS reg i u = machineS reg (enc [Sym i]) u
End
Definition sourceS_def:
 sourceS reg p : functions =
 MAP (λ(i,u). (i,(if i = 2 then [113;36] else []),codeS reg i u)) p
End
Definition targetS_def:
 targetS reg p s ks : functions =
 MAP (λ(i,u). (i,(if i = 2 then [36] else []),codeS reg i u))
   (FILTER (λa. MEM (labelS s (FST a)) ks) p)
End
Definition namedS_def:
 namedS reg p s ks (l:envK) x (r:envK) y ⇔
 ∃i u. ALOOKUP p i = SOME u ∧ MEM (labelS s i) ks ∧
       x = codeS reg i u ∧ y = x
End
Theorem cleanS:
 ∀u z. used (machineS reg z u) = []
Proof Induct >> simp [machineS_def,used_def]
QED
Theorem capturesS:
 captures a (machineS reg z u) l = []
Proof simp [captures_def,used_def,cleanS,FILTER_F]
QED
Theorem helper_lookupS:
 ∀p. ALOOKUP p i = SOME u ∧ MEM (labelS s i) ks ∧ i ≠ 2 ⇒
 ALOOKUP (sourceS reg p) i = SOME ([],codeS reg i u) ∧
 ALOOKUP (targetS reg p s ks) i = SOME ([],codeS reg i u)
Proof
 Induct >> simp [] >> qx_gen_tac ‘row’ >> PairCases_on ‘row’ >>
 rw [sourceS_def,targetS_def,ALOOKUP_def,FILTER] >> gvs [sourceS_def,targetS_def]
QED
Theorem certifyS:
 ∀u z l r.
 (∀i. MEM i (jumpsS u) ⇒ i ≠ 2 ∧ MEM (labelS s i) ks ∧ ∃v. ALOOKUP p i = SOME v) ⇒
 cert6 (sourceS reg p) (targetS reg p s ks) (namedS reg p s ks)
       l (machineS reg z u) r (machineS reg z u)
Proof
 Induct >> simp [jumpsS_def,machineS_def] >> rpt strip_tac
 >- (irule cert6_value >> simp [leaf_def])
 >- (irule cert6_prim >> irule cert6_pair >> simp [] >> irule cert6_value >> simp [leaf_def])
 >- (irule cert6_lambda >> simp [capturesS])
 >> irule cert6_call >> reverse conj_tac >- (irule cert6_value >> simp [leaf_def]) >>
 qexistsl_tac [‘codeS reg n v’,‘codeS reg n v’,‘[]’,‘[]’] >>
 simp [namedS_def] >> metis_tac [helper_lookupS]
QED

Theorem graph_edgesS:
 wfS p ∧
 (∀k h j. MEM (k,h) out ∧ MEM j (linksS p k h) ⇒ ∃t. ALOOKUP out j = SOME t) ∧
 ALOOKUP p i = SOME u ∧ MEM (labelS s i) (MAP FST out) ∧ MEM j (jumpsS u) ⇒
 j ≠ 2 ∧ MEM (labelS s j) (MAP FST out) ∧ ∃v. ALOOKUP p j = SOME v
Proof
 simp [wfS_def] >> rpt strip_tac >> TRY (metis_tac [] >> NO_TAC) >>
 ‘∃h. MEM (labelS s i,h) out’ by
   (fs [MEM_MAP,pairTheory.EXISTS_PROD] >> metis_tac []) >>
 ‘MEM (keyS j) (linksS p (labelS s i) h)’ by (simp [linksS_def,MEM_MAP] >> metis_tac []) >>
 ‘∃t. ALOOKUP out (keyS j) = SOME t’ by metis_tac [] >>
 ‘j ≠ 2’ by metis_tac [] >> simp [helperS,MEM_MAP] >>
 qexists_tac ‘(keyS j,t)’ >> simp [] >> metis_tac [ALOOKUP_MEM]
QED
Theorem close_graphS:
 wfS p ∧
 (∀k h j. MEM (k,h) out ∧ MEM j (linksS p k h) ⇒ ∃t. ALOOKUP out j = SOME t) ⇒
 closed6 (sourceS reg p) (targetS reg p s (MAP FST out)) (namedS reg p s (MAP FST out))
Proof
 rw [closed6_def,namedS_def,codeS_def] >> irule certifyS >>
 rpt strip_tac >> metis_tac [graph_edgesS]
QED
val _=export_theory();
