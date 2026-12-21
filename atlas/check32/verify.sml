val ccRow=Define ‘ccRow p keys k h v y c ⇔
 key32 (sig32 p) k ∧ EVERY (key32 (sig32 p)) h ∧
 acalls [F;F;F;T;T;F] [p;k;enc (if LENGTH h < LENGTH (argsK p) then k::h else [])] (item k v y c) ∧
 ∃es. acalls [F;F;T;F;F] [y;Nil;Nil] (pushes Nil es Nil) ∧ EVERY (λa. MEM a keys) es’;
val ccRows=Define ‘
 (ccRows p root keys r d [] seen ⇔ r=Nil ∧ d=Nil ∧ seen) ∧
 (ccRows p root keys r d ((k,h)::ws) seen ⇔ ∃v y c rs ds.
 r=Cell (rowD k v y) rs ∧ d=Cell c ds ∧ ccRow p keys k h v y c ∧
 ccRows p root keys rs ds ws (seen ∨ k=root ∧ h=[]))’;
val verify32=Define ‘verify32 p s r d ws ⇔
 ALL_DISTINCT (MAP FST ws) ∧ ccRows p (rootKey s) (MAP FST ws) r d ws F’;
val exactSelect32=prove(
 “acalls path xs (item k u a b) ⇒
 (acalls path xs (item k v y c) ⇔ v=u ∧ y=a ∧ c=b)”,
 strip_tac >> eq_tac >> strip_tac >-
 (‘item k u a b=item k v y c’ by metis_tac [Work5Theory.w_unique_call] >> fs [item_def,enc_def]) >>
 gvs []);
val rowEq=prove(
 “specWF p ⇒ (ccRow p keys k h v y c ⇔
 (k,h) ∈ domainF p ∧ v=formF p k h ∧ y=bodyF p k h ∧ c=proofF p k h ∧
 set (nextF p k h) ⊆ set keys)”,
 strip_tac >> drule sigCorrect >> drule size32 >> rpt strip_tac >>
 simp [ccRow,keysCorrect,EVERY_MEM,GSYM pathF_def,SUBSET_DEF] >>
 Cases_on ‘(k,h) ∈ domainF p’ >| [
 drule_all chosenF >> simp [goodF_def] >> strip_tac >>
 drule exactSelect32 >> disch_then (qspecl_then [‘v’,‘y’,‘c’] (fn th=>PURE_REWRITE_TAC [th])) >>
 drule collect_exactE >> strip_tac >>
 ‘HelpersE$legal (signaturesE (defsE p)) k ∧ (∀a. MEM a h ⇒ HelpersE$legal (signaturesE (defsE p)) a)’ by fs [domainF_def,EVERY_MEM] >>
 eq_tac >> strip_tac >> gvs [pushes_injE] >> metis_tac [],
 fs [domainF_def,EVERY_MEM] >> metis_tac []]);
val rowsEq=prove(
 “specWF p ⇒ ∀ws r d seen. (ccRows p root keys r d ws seen ⇔
 (seen ∨ MEM (root,[]) ws) ∧ EVERY (λz. z ∈ domainF p) ws ∧
 r=recordsD (formF p) (bodyF p) ws ∧ d=certs5 (proofF p) ws ∧
 (∀k h. MEM (k,h) ws ⇒ set (nextF p k h) ⊆ set keys))”,
 strip_tac >> Induct >- (simp [ccRows,recordsD_def,certs5_def] >> metis_tac []) >>
 gen_tac >> PairCases_on ‘h’ >> simp [ccRows,rowEq,recordsD_def,certs5_def] >>
 metis_tac []);
val verifyEq=prove(
 “∀p s r d ws. allocationWF p ⇒
 (verify32 p s r d ws ⇔ tape32 p s r d ws ∧ closed32 p ws)”,
 simp [allocationWF_def,verify32,tape32,closed32] >> rpt strip_tac >>
 drule rowsEq >> disch_then (fn th=>simp [th]) >> metis_tac []);
val verifySpec=prove(
 “∀p s r d. allocationWF p ⇒ (specCheck p s r d ⇔ ∃ws. verify32 p s r d ws)”,
 metis_tac [verifyEq,characterization32]);
val verifySound=prove(
 “∀p s r d ws. allocationWF p ∧ verify32 p s r d ws ⇒
 let k=linkO p r d in closedBound k.srcH k.dstH (netH k)”,
 metis_tac [verifySpec,check_implies_closedBound]);
val verifyGenerated=prove(
 “∀p s r d. allocationWF p ∧ specOnline p s r d ⇒ ∃ws. verify32 p s r d ws”,
 metis_tac [unconditional_certificate_issuance,verifySpec]);
