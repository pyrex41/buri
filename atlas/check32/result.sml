val checkExec=Define ‘checkExec p s r d ws n ⇔
 let out=MAP projectRow ws; rows=MAP stripRow ws; keys=MAP FST out in
 MEM (rootKey s,[]) out ∧ ALL_DISTINCT keys ∧
 r=bodiesI rows ∧ d=proofsI rows ∧ EVERY (testRow p keys n) ws’;
val liftRows=prove(
 “∀out. MAP stripRow (MAP (buildRow p) out)=tuplesF p out ∧
 MAP projectRow (MAP (buildRow p) out)=out”,
 Induct >> simp [tuplesF_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [stripRow,buildRow,projectRow,tuplesF_def]);
val liftSound=prove(
 “∀ws. specWF p ∧ EVERY (testRow p keys n) ws ⇒
 ws=MAP (buildRow p) (MAP projectRow ws) ∧
 EVERY (λz. z ∈ domainF p) (MAP projectRow ws) ∧
 ∀k h. MEM (k,h) (MAP projectRow ws) ⇒ set (nextF p k h) ⊆ set keys”,
 Induct >> simp [] >> gen_tac >> strip_tac >> drule_all soundRow >>
 strip_tac >> PairCases_on ‘h’ >> fs [projectRow] >> metis_tac [pairTheory.PAIR_EQ]);
val liftFull=prove(
 “∀out. specWF p ∧ EVERY (λz. z ∈ domainF p) out ∧
 (∀k h. MEM (k,h) out ⇒ set (nextF p k h) ⊆ set keys) ⇒
 ∃b. ∀n. b≤n ⇒ EVERY (testRow p keys n) (MAP (buildRow p) out)”,
 Induct >> simp [] >> gen_tac >> PairCases_on ‘h’ >> simp [] >> strip_tac >>
 ‘set (nextF p h0 h1) ⊆ set keys’ by metis_tac [] >>
 drule_all fullRow >> strip_tac >>
 ‘∃m. ∀n. m≤n ⇒ EVERY (testRow p keys n) (MAP (buildRow p) out)’ by metis_tac [] >>
 qexists_tac ‘MAX b m’ >> simp [MAX_LE]);
val execSound=prove(
 “∀p s r d ws n. allocationWF p ∧ checkExec p s r d ws n ⇒ specCheck p s r d”,
 rpt gen_tac >> simp [checkExec] >> strip_tac >>
 ‘specWF p’ by metis_tac [allocationWF_def] >>
 drule_all liftSound >> strip_tac >> drule characterization32 >> disch_then (fn th=>PURE_REWRITE_TAC [th]) >>
 qexists_tac ‘MAP projectRow ws’ >>
 ‘MAP stripRow ws=tuplesF p (MAP projectRow ws)’ by metis_tac [liftRows] >>
 simp [tape32,closed32,tuplesF]);
val execFull=prove(
 “∀p s r d. allocationWF p ∧ specCheck p s r d ⇒
 ∃ws b. ∀n. b ≤ n ⇒ checkExec p s r d ws n”,
 rpt gen_tac >> strip_tac >> drule characterization32 >> disch_then (qspecl_then [‘s’,‘r’,‘d’] mp_tac) >> simp [tape32,closed32] >>
 strip_tac >> ‘specWF p’ by metis_tac [allocationWF_def] >>
 drule_all liftFull >> strip_tac >> qexistsl_tac [‘MAP (buildRow p) out’,‘b’] >>
 simp [checkExec,liftRows,tuplesF]);
val equivalence=prove(
 “∀p s r d. allocationWF p ⇒ (specCheck p s r d ⇔ ∃ws n. checkExec p s r d ws n)”,
 metis_tac [execSound,execFull,LESS_EQ_REFL]);
