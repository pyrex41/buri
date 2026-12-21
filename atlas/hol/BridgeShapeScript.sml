open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open AgendaTheory Work5Theory Sites5Theory Link6Theory IssuedTheory LocalShapeTheory pred_setTheory;

open RowsShapeTheory GraphShapeTheory CompleteShapeTheory Checked6Theory IssueShapeTheory;
val _=new_theory "BridgeShape";
Theorem uniqueS:
 ∀z u y c. surfaceS z u y c ⇒ ∀v. surfaceS z v y c ⇒ v = u
Proof
 ho_match_mp_tac surfaceS_ind >> rpt strip_tac >> pop_assum mp_tac >>
 PURE_ONCE_REWRITE_TAC [surfaceS_cases] >> simp [quoteD_def,enc_def,keyS_def] >>
 rpt strip_tac >> gvs [] >> metis_tac []
QED
Definition readS_def:
 readS z y c = @u. surfaceS z u y c
End
Theorem roundS:
 surfaceS z u y c ⇒ readS z y c = u
Proof
 simp [readS_def] >> strip_tac >> SELECT_ELIM_TAC >> metis_tac [uniqueS]
QED
Definition decodeS_def:
 decodeS p s out g d : functions =
 MAP (λ(i,u). (i,(if i = 2 then [36] else []),
  codeS (registry6 g out) i
   (readS (enc [Sym i])
     (g (labelS s i) (THE (ALOOKUP out (labelS s i))))
     (d (labelS s i) (THE (ALOOKUP out (labelS s i)))))))
 (FILTER (λa. MEM (labelS s (FST a)) (MAP FST out)) p)
End
Theorem decode_exactS:
 wfS p ∧ (∀k h. MEM (k,h) out ⇒ rowS p s k h (g k h) (d k h)) ⇒
 decodeS p s out g d = targetS (registry6 g out) p s (MAP FST out)
Proof
 strip_tac >> simp [decodeS_def,targetS_def] >>
 irule MAP_CONG >> simp [pairTheory.FORALL_PROD,MEM_FILTER] >> rpt strip_tac >>
 ‘∃h. ALOOKUP out (labelS s p_1) = SOME h’ by metis_tac [resolve6] >>
 ‘ALOOKUP p p_1 = SOME p_2’ by metis_tac [ALOOKUP_ALL_DISTINCT_MEM,wfS_def] >>
 first_x_assum (qspecl_then [‘labelS s p_1’,‘h’] mp_tac) >>
 simp [rowS_def,ALOOKUP_MEM] >> metis_tac [roundS,ALOOKUP_MEM]
QED


Theorem issuanceS:
 wfS p ∧ ALOOKUP p 2 = SOME main ⇒ ∃g d out N.
  (∀z. acalls [F;F;F;F;F] [enc (programS p);s] z ⇔
    z = enc [rootKey s;recordsD formS g out;certs5 d out]) ∧
  ALL_DISTINCT (MAP FST out) ∧ set out ⊆ allowedS p s ∧
  (∀k h. MEM (k,h) out ⇒ rowS p s k h (g k h) (d k h)) ∧
  (∀k h j. MEM (k,h) out ∧ MEM j (linksS p k h) ⇒ ∃t. ALOOKUP out j = SOME t) ∧
  (∀path. declaredS p out path ⇒
   INDEX_OF path (registry6 g out) = SOME (site5 (registry6 g out) path)) ∧
  (∀path other. declaredS p out path ∧ declaredS p out other ⇒
    (site5 (registry6 g out) path = site5 (registry6 g out) other ⇔ path = other)) ∧
  closed6 (sourceS (registry6 g out) p) (decodeS p s out g d) N ∧
  (∀x. N [(113,s);(36,x)] (codeS (registry6 g out) 2 main)
         [(36,x)] (codeS (registry6 g out) 2 main))
Proof
 strip_tac >> drule actual_graphS >> disch_then (qspec_then ‘s’ strip_assume_tac) >>
 qexistsl_tac [‘g’,‘d’,‘out’,‘namedS (registry6 g out) p s (MAP FST out)’] >>
 ‘decodeS p s out g d = targetS (registry6 g out) p s (MAP FST out)’ by
  (irule decode_exactS >> simp []) >>
 simp [] >> conj_tac >- metis_tac [] >> conj_tac >- (irule close_graphS >> metis_tac []) >>
 gen_tac >> simp [namedS_def] >> qexistsl_tac [‘2’,‘main’] >>
 simp [rootS,MEM_MAP] >> qexists_tac ‘(rootKey s,h)’ >> simp [] >> metis_tac [ALOOKUP_MEM]
QED
Theorem mutualS:
 wfS [(2,JumpS 3);(3,BindS policy 60 (JumpS 4));(4,SendS (JumpS 3))]
Proof
 simp [wfS_def,ALOOKUP_def] >> rw [] >> gvs [jumpsS_def]
QED
Theorem observersS:
 closed6 p q N ∧ N l a r b ⇒
 ∀ks out. replay p (λk. evalK p k l a initial) ks out ⇔
           replay q (λk. evalK q k r b initial) ks out
Proof
 strip_tac >> irule clients6 >> qexists_tac ‘N’ >> metis_tac [closed6_def,initial_related]
QED
val _=export_theory();
