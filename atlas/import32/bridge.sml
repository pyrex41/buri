fun inductionSh n=ho_match_mp_tac (DB.fetch "-" (n^"_ind"));
val patternSh=prove(
 “∀x. sc_pattern x ⇔ pat32 x”,
 inductionSh "sc_pattern" >> simp [sc_patternEq,pat32_def] >> metis_tac []);
val patsSh=prove(
 “∀ns ps. sc_pats (enc ns) ps ⇔
 ps=enc (argsK ps) ∧ LENGTH (argsK ps)=LENGTH ns ∧ EVERY pat32 (argsK ps)”,
 Induct >> Cases_on ‘ps’ >> simp [enc_def,argsK_def,sc_patsEq,patternSh] >> metis_tac []);
val sigAbsent=prove(
 “∀ds f n. ¬MEM f (MAP FST ds) ⇒ ¬MEM (Sym f,n) (signaturesE ds)”,
 Induct >> simp [signaturesE_def] >> gen_tac >> PairCases_on ‘h’ >>
 simp [signaturesE_def] >> fs [signaturesE_def] >> metis_tac []);
val keySh=prove(
 “∀ds. ALL_DISTINCT (MAP FST ds) ∧
 (∀i ns a. MEM (i,ns,a) ds ⇒ ∃vs. ns=enc (MAP Sym vs)) ⇒
 ∀k. sc_key (tableI ds) k ⇔ key32 (signaturesE ds) k”,
 Induct >- (simp [tableI_def,sc_keyEq,signaturesE_def] >>
 Cases >> simp [key32_def] >> Cases_on ‘d0’ >> simp [key32_def] >>
 Cases_on ‘d0'’ >> simp [key32_def]) >>
 gen_tac >> PairCases_on ‘h’ >> simp [] >> strip_tac >>
 ‘∃vs. h1=enc (MAP Sym vs)’ by metis_tac [] >>
 ‘∀k. sc_key (tableI ds) k ⇔ key32 (signaturesE ds) k’ by metis_tac [] >>
 ‘∀n. ¬MEM (Sym h0,n) (signaturesE ds)’ by metis_tac [sigAbsent] >>
 gvs [tableI_def,rowD_def,signaturesE_def] >>
 Cases >> simp [sc_keyEq,key32_def] >>
 Cases_on ‘d0’ >> simp [sc_keyEq,key32_def] >>
 Cases_on ‘d0'’ >> simp [sc_keyEq,key32_def,patsSh,unpack5] >>
 rw [] >> gvs [signaturesE_def] >> metis_tac []);
val sigSh=prove(
 “∀ds. sig32 (tableI ds)=signaturesE ds”,
 Induct >> simp [tableI_def,signaturesE_def,sig32_def,argsK_def] >>
 gen_tac >> PairCases_on ‘h’ >> fs [tableI_def,argsK_def,rowD_def,splitJ_def,sig32_def,signaturesE_def]);
val legalSh=prove(
 “specWF p ⇒ ∀k. sc_key p k ⇔ key32 (sig32 p) k”,
 simp [specWF_def] >> strip_tac >> gvs [sigSh] >> irule keySh >> metis_tac []);
val historySh=prove(
 “specWF p ⇒ ∀h. sc_history p (enc h) ⇔ EVERY (key32 (sig32 p)) h”,
 strip_tac >> drule legalSh >> strip_tac >> Induct >> simp [enc_def,sc_historyEq]);
val pathSh=prove(
 “∀p k h. sc_path p k (enc h)=enc (if LENGTH h < LENGTH (argsK p) then k::h else [])”,
 Cases >> Cases_on ‘h’ >> simp [enc_def,sc_pathEq,argsK_def,unpack5] >> rw [enc_def]);
val coveredSh=prove(
 “∀es. sc_cover (pushes Nil es Nil) (enc keys) ⇔ EVERY (λa. MEM a keys) es”,
 Induct >> simp [pushes_def,sc_coverEq,unpack5]);
val coveredInv=prove(
 “∀z keys. sc_cover z keys ⇒ ∃es. z=pushes Nil es Nil”,
 inductionSh "sc_cover" >> simp [sc_coverEq] >> rpt strip_tac
 >- (qexists_tac ‘[]’ >> simp [pushes_def]) >>
 res_tac >> qexists_tac ‘zK::es’ >> simp [pushes_def]);
val edgeSh=prove(
 “(∃res. sc_edges y res ∧ sc_cover res (enc keys)) ⇔
 ∃es. acalls [F;F;T;F;F] [y;Nil;Nil] (pushes Nil es Nil) ∧ EVERY (λa. MEM a keys) es”,
 simp [sc_edgesEq] >> metis_tac [coveredInv,coveredSh]);
val distinctSh=prove(
 “∀keys. sc_distinct (enc keys) ⇔ ALL_DISTINCT keys”,
 Induct >> simp [enc_def,sc_distinctEq,unpack5]);
val headsSh=prove(
 “∀ws. MAP shHead (argsK (tasks ws))=MAP FST ws”,
 Induct >> simp [tasks_def,argsK_def] >> gen_tac >> PairCases_on ‘h’ >>
 simp [tasks_def,argsK_def,shHeadEq]);
val histInv=prove(
 “∀p h. sc_history p h ⇒ ∃xs. h=enc xs”,
 inductionSh "sc_history" >> simp [sc_historyEq] >> rpt strip_tac
 >- (qexists_tac ‘[]’ >> simp [enc_def]) >>
 res_tac >> qexists_tac ‘zK::xs’ >> simp [enc_def]);
val wireInv=prove(
 “∀p root keys r d w seen. sc_rows p root keys r d w seen ⇒ ∃ws. w=tasks ws”,
 inductionSh "sc_rows" >> simp [sc_rowsEq] >> rpt strip_tac
 >- (qexists_tac ‘[]’ >> simp [tasks_def]) >>
 gvs [] >> drule histInv >> strip_tac >> res_tac >>
 qexists_tac ‘(zK,xs)::ws’ >> simp [tasks_def]);
val rowInv=prove(
 “∀p root keys r d w seen. sc_rows p root keys r d w seen ⇒
 (w=Nil ∧ r=Nil ∧ d=Nil ∧ seen) ∨
 ∃k h ws v y rs c ds. w=Cell (Cell k (Cell h Nil)) ws ∧
 r=Cell (rowD k v y) rs ∧ d=Cell c ds”,
 inductionSh "sc_rows" >> simp [sc_rowsEq,rowD_def] >> metis_tac []);
val emptySh=prove(
 “sc_rows p root keys r d Nil seen ⇔ r=Nil ∧ d=Nil ∧ seen”,
 eq_tac >- (strip_tac >> drule rowInv >> simp []) >>
 strip_tac >> gvs [sc_rowsEq]);
val encNilSh=prove(
 “∀h. enc h=Nil ⇔ h=[]”, Cases >> simp [enc_def]);
val rowsSh=prove(
 “specWF p ⇒ ∀ws r d seen.
 (sc_rows p root (enc keys) r d (tasks ws) seen ⇔ ccRows p root keys r d ws seen)”,
 strip_tac >> drule legalSh >> drule historySh >> rpt strip_tac >>
 qid_spec_tac ‘seen’ >> qid_spec_tac ‘d’ >> qid_spec_tac ‘r’ >> Induct_on ‘ws’
 >- simp [tasks_def,emptySh,ccRows_def] >>
 gen_tac >> PairCases_on ‘h’ >> rpt gen_tac >>
 simp [tasks_def,ccRows_def] >> eq_tac >> strip_tac
 >> TRY (drule rowInv >> simp [] >> strip_tac) >> gvs [rowD_def,sc_rowsEq,pathSh,edgeSh,ccRow_def,item_def,enc_def,encNilSh] >> metis_tac []);
val checkSh=prove(
 “∀p s r d ws. specWF p ⇒
 (sc_verify p s r d (tasks ws) ⇔ verify32 p s r d ws)”,
 rpt strip_tac >> drule (GEN_ALL rowsSh) >> simp [sc_verifyEq,headsSh,distinctSh,verify32_def,rootKey_def,enc_def]);
val rawSh=prove(
 “∀p s r d w. specWF p ⇒
 (sc_verify p s r d w ⇔ ∃ws. w=tasks ws ∧ verify32 p s r d ws)”,
 rpt strip_tac >> eq_tac >> strip_tac
 >- (‘∃ws. w=tasks ws’ by (fs [sc_verifyEq] >> metis_tac [wireInv]) >>
 metis_tac [checkSh]) >> metis_tac [checkSh]);
val exactSh=prove(
 “∀p s r d. allocationWF p ⇒ (specCheck p s r d ⇔ ∃w. sc_verify p s r d w)”,
 metis_tac [rawSh,verifier_equivalence,allocationWF_def]);
val soundSh=prove(
 “∀p s r d w. allocationWF p ∧ sc_verify p s r d w ⇒
 let k=linkO p r d in closedBound k.srcH k.dstH (netH k)”,
 metis_tac [rawSh,verifier_closedBound,allocationWF_def]);
val fullSh=prove(
 “∀p s r d. allocationWF p ∧ specOnline p s r d ⇒ ∃w. sc_verify p s r d w”,
 metis_tac [exactSh,automatic_sound,automatic_complete]);
