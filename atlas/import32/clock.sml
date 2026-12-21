val checkReturn=prove(
 “(case a of ([],OK res) => sc_cover res keys | _ => F) ⇔
 ∃res. a=ret res ∧ sc_cover res keys”,
 Cases_on ‘a’ >> Cases_on ‘q’ >> Cases_on ‘r’ >> simp [ret_def]);
val finiteSh=prove(
 “specWF p ∧ sc_key p k ∧ sc_history p h ∧
 run onlineV3 n [F;F;F;T;T;F] [p;k;sc_path p k h] unused = ret (item k v y c) ∧
 exec_edges n y = ret res ⇒
 acalls [F;F;F;T;T;F] [p;k;sc_path p k h] (item k v y c) ∧ sc_edges y res”,
 strip_tac >> drule histInv >> strip_tac >>
 drule legalSh >> drule historySh >> strip_tac >> strip_tac >>
 gvs [pathSh,exec_edgesEq,sc_edgesEq] >>
 ‘sig32 p=signaturesE (defsE p)’ by metis_tac [sigCorrect] >>
 ‘(k,xs) ∈ domainF p’ by fs [domainF_def,EVERY_MEM,keysCorrect] >>
 drule_all pickExact >> PURE_REWRITE_TAC [pick32_def] >> strip_tac >>
 ‘item k v y c=item k (formF p k xs) (bodyF p k xs) (proofF p k xs)’ by metis_tac [] >>
 ‘y=bodyF p k xs’ by fs [item_def,enc_def] >>
 drule_all colExact >> PURE_REWRITE_TAC [collect32_def] >> strip_tac >>
 ‘res=pushes Nil (nextF p k xs) Nil’ by metis_tac [] >>
 drule size32 >> strip_tac >>
 drule_all chosenF >> PURE_REWRITE_TAC [goodF_def,pathF_def] >>
 strip_tac >> conj_tac >- metis_tac [] >>
 drule collect_exactE >> metis_tac []);
