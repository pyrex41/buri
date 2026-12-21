val testRow=Define ‘testRow p keys n (k,h,v,y,c,es) ⇔
 key32 (sig32 p) k ∧ EVERY (key32 (sig32 p)) h ∧
 pick32 p k h n=ret (item k v y c) ∧
 collect32 y n=ret (pushes Nil es Nil) ∧ EVERY (λa. MEM a keys) es’;
val buildRow=Define ‘buildRow p (k,h)=(k,h,formF p k h,bodyF p k h,proofF p k h,nextF p k h)’;
val projectRow=Define ‘projectRow (k,h:datum list,v:datum,y:datum,c:datum,es:datum list)=(k:datum,h)’;
val stripRow=Define ‘stripRow (k,h:datum list,v:datum,y:datum,c:datum,es:datum list)=(k:datum,v,y,c)’;
val soundRow=prove(
 “specWF p ∧ testRow p keys n row ⇒
 row=buildRow p (projectRow row) ∧ projectRow row ∈ domainF p ∧
 set (nextF p (FST row) (SND (projectRow row))) ⊆ set keys”,
 PairCases_on ‘row’ >> strip_tac >> drule sigCorrect >> strip_tac >>
 fs [testRow,keysCorrect,EVERY_MEM] >>
 ‘(row0,row1) ∈ domainF p’ by (simp [domainF_def,EVERY_MEM] >> metis_tac [keysCorrect]) >>
 drule_all pickExact >> strip_tac >>
 ‘item row0 row2 row3 row4=item row0 (formF p row0 row1) (bodyF p row0 row1) (proofF p row0 row1)’ by metis_tac [] >>
 gvs [item_def,enc_def,projectRow,buildRow] >>
 drule_all colExact >> strip_tac >>
 ‘pushes Nil row5 Nil=pushes Nil (nextF p row0 row1) Nil’ by metis_tac [] >>
 fs [pushes_injE,EVERY_MEM,SUBSET_DEF] >> metis_tac []);
val fullRow=prove(
 “specWF p ∧ (k,h) ∈ domainF p ∧ set (nextF p k h) ⊆ set keys ⇒
 ∃b. ∀n. b≤n ⇒ testRow p keys n (buildRow p (k,h))”,
 strip_tac >> drule_all pickExact >> strip_tac >> drule_all colExact >> strip_tac >>
 drule sigCorrect >> strip_tac >> qexists_tac ‘MAX b b'’ >>
 fs [testRow,buildRow,domainF_def,keysCorrect,SUBSET_DEF,EVERY_MEM,MAX_LE] >> metis_tac []);
