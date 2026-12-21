val stable32=prove(
 “(∀n. normal n q i 3 (run onlineV3 n path)) ∧ LENGTH xs=3 ∧
 acalls path xs v ∧ run onlineV3 n path xs unused=ret u ⇒ u=v”,
 simp [acalls_def,yields_def] >> strip_tac >>
 qpat_x_assum ‘∀n. normal _ _ _ _ _’ (fn th=>
   assume_tac th >> mp_tac (Q.SPEC ‘n’ th)) >>
 PURE_REWRITE_TAC [normal_def] >> disch_then (qspecl_then [‘xs’,‘initial’] mp_tac) >>
 simp [bounds_def,same_def,ret_def] >> strip_tac >>
 qpat_x_assum ‘∀n. normal _ _ _ _ _’ (qspec_then ‘MAX b b'’ mp_tac) >>
 PURE_REWRITE_TAC [normal_def] >> disch_then (qspecl_then [‘xs’,‘initial’] mp_tac) >>
 simp [bounds_def,same_def,ret_def,MAX_LE] >> strip_tac >>
 qpat_x_assum ‘∀m. m ≤ b ∨ m ≤ b' ⇒ _’ (qspec_then ‘b'’ mp_tac) >> simp [] >> metis_tac [status_distinct]);
val selNorm=GEN_ALL (List.nth(CONJUNCTS (SPEC_ALL self31_machine),5));
val colNorm=GEN_ALL (List.nth(CONJUNCTS (SPEC_ALL self31_machine),7));
val pat32=Define ‘
 (pat32 (Sym i) ⇔ i=9) ∧
 (pat32 (Cell (Sym i) (Cell x Nil)) ⇔ i=8) ∧
 (pat32 (Cell (Sym i) (Cell x (Cell y Nil))) ⇔ i=86 ∧ pat32 x ∧ pat32 y) ∧
 (pat32 x ⇔ F)’;
val patSound=prove(
 “∀x. pat32 x ⇒ ∃v. holds x v”,
 ho_match_mp_tac (DB.fetch "-" "pat32_ind") >> simp [pat32] >> rpt strip_tac >>
 metis_tac [holds_any,holds_pair,holds_literal,quoteD_def,shapeD_def]);
val patComplete=prove(
 “∀x v. holds x v ⇒ pat32 x”,
 ho_match_mp_tac holds_ind >> simp [quoteD_def,shapeD_def,pat32]);
val pats32=prove(
 “∀ps. EVERY pat32 ps ⇔ ∃vs. LIST_REL holds ps vs”,
 Induct >- (simp [] >> metis_tac [LIST_REL_def]) >> gen_tac >> PURE_REWRITE_TAC [EVERY_DEF] >> eq_tac >> strip_tac >- metis_tac [patSound,LIST_REL_def] >> Cases_on ‘vs’ >> gvs [] >> metis_tac [patComplete]);
val key32=Define ‘
 (key32 sigs (Cell f (Cell ps Nil)) ⇔
 ps=enc (argsK ps) ∧ MEM (f,LENGTH (argsK ps)) sigs ∧ EVERY pat32 (argsK ps)) ∧
 (key32 sigs x ⇔ F)’;
val keysCorrect=prove(
 “∀sigs k. key32 sigs k ⇔ HelpersE$legal sigs k”,
 simp [HelpersETheory.legal_def] >> rpt gen_tac >> eq_tac
 >- (Cases_on ‘k’ >> simp [key32] >> Cases_on ‘d0’ >> simp [key32] >>
     Cases_on ‘d0'’ >> simp [key32,pats32] >> strip_tac >>
     qexistsl_tac [‘d’,‘argsK d'’,‘vs’] >> simp [enc_def]) >>
 rpt strip_tac >> gvs [Once enc_def] >> simp [enc_def,key32,unpack5,pats32] >> metis_tac []);
val sig32=Define ‘sig32 p=MAP (λrow. (FST (splitJ row),LENGTH (argsK (FST (SND (splitJ row)))))) (argsK p)’;
val sigCorrect=prove(
 “specWF p ⇒ sig32 p=signaturesE (defsE p)”,
 rw [specWF_def] >> simp [sig32,signaturesE_def] >>
 qid_spec_tac ‘ds’ >> Induct >> simp [tableI_def,argsK_def] >>
 gen_tac >> PairCases_on ‘h’ >> simp [tableI_def,rowD_def,argsK_def,splitJ_def]);
val edges32=Define ‘edges32 x = MAP (λz. HD (argsK z)) (argsK x)’;
val edgesCorrect=prove(“∀ks. edges32 (pushes h ks Nil)=ks”,
 Induct >> fs [edges32,pushes_def,argsK_def]);
val pick32=Define ‘pick32 p k h n =
 run onlineV3 n [F;F;F;T;T;F] [p;k;enc (if LENGTH h < LENGTH (argsK p) then k::h else [])] unused’;
val collect32=Define ‘collect32 y n=run onlineV3 n [F;F;T;F;F] [y;Nil;Nil] unused’;
val size32=prove(“specWF p ⇒ LENGTH (argsK p)=LENGTH (rowsF (defsE p))”,
 rw [specWF_def] >> metis_tac [encodeF,unpack5,decodeE]);
val exactCalls=prove(
 “(∀n. normal n q i 3 (run onlineV3 n path)) ∧ acalls path [x;y;z] v ⇒
 (∀n u. run onlineV3 n path [x;y;z] unused=ret u ⇒ u=v) ∧
 ∃b. ∀n. b≤n ⇒ run onlineV3 n path [x;y;z] unused=ret v”,
 strip_tac >> conj_tac >- (rpt strip_tac >> irule stable32 >>
 qexistsl_tac [‘i’,‘n’,‘path’,‘q’,‘[x;y;z]’] >> simp []) >> fs [acalls_def,yields_def] >> metis_tac []);
val pickExact=prove(
 “specWF p ∧ (k,h) ∈ domainF p ⇒
 (∀n z. pick32 p k h n = ret z ⇒ z=item k (formF p k h) (bodyF p k h) (proofF p k h)) ∧
 (∃b. ∀n. b ≤ n ⇒ pick32 p k h n = ret (item k (formF p k h) (bodyF p k h) (proofF p k h)))”,
 strip_tac >> drule_all chosenF >> simp [goodF_def] >> strip_tac >>
 drule size32 >> strip_tac >> simp [pick32,GSYM pathF_def] >> metis_tac [selNorm,exactCalls]);
val colExact=prove(
 “specWF p ∧ (k,h) ∈ domainF p ⇒
 (∀n z. collect32 (bodyF p k h) n = ret z ⇒ z=pushes Nil (nextF p k h) Nil) ∧
 (∃b. ∀n. b ≤ n ⇒ collect32 (bodyF p k h) n = ret (pushes Nil (nextF p k h) Nil))”,
 strip_tac >> drule_all chosenF >> simp [goodF_def] >> strip_tac >>
 ‘acalls [F;F;T;F;F] [bodyF p k h;Nil;Nil] (pushes Nil (nextF p k h) Nil)’ by metis_tac [collect_exactE] >>
 simp [collect32] >> metis_tac [colNorm,exactCalls]);
