val histInv=prove(“∀p h. sc_history p h ⇒ ∃xs. h=enc xs”,
 ho_match_mp_tac sc_history_ind >> simp [sc_history_def] >> rpt strip_tac
 >- (qexists_tac ‘[]’ >> simp [enc_def]) >>
 res_tac >> qexists_tac ‘zK::xs’ >> simp [enc_def]);
val uniqueU=prove(“∀f xs a b. acalls f xs a ∧ acalls f xs b ⇒ a=b”,
 simp [acalls_def,yields_def] >> rpt strip_tac >>
 first_x_assum (qspec_then ‘MAX b' b''’ mp_tac) >>
 first_x_assum (qspec_then ‘MAX b' b''’ mp_tac) >> simp [MAX_LE,SpecializeTheory.ret_def]);
val pick=Define ‘pickU p k h = @v. acalls [F;F;F;T;T;F] [p;k;h] v’;
val edge=Define ‘edgesU y = @v. sc_edges y v’;
val selected=prove(
 “specWF p ∧ sc_key p k ∧ sc_history p h ⇒
 ∃v y c res. acalls [F;F;F;T;T;F] [p;k;sc_path p k h] (item k v y c) ∧ sc_edges y res”,
 strip_tac >> drule histInv >> strip_tac >>
 drule source_key_equivalence >> drule history_equivalence >> strip_tac >> strip_tac >>
 gvs [path_equivalence,sc_edges_def] >>
 ‘sig32 p=signaturesE (defsE p)’ by metis_tac [sigCorrect] >>
 ‘(k,xs) ∈ domainF p’ by fs [domainF_def,EVERY_MEM,keysCorrect] >>
 ‘LENGTH (argsK p)=LENGTH (rowsF (defsE p))’ by (fs [specWF_def] >> metis_tac [encodeF,unpack5,decodeE]) >>
 drule_all chosenF >> PURE_REWRITE_TAC [goodF_def,pathF_def] >>
 strip_tac >> metis_tac [collect_exactE]);
val choiceU=prove(“specWF p ∧ sc_key p k ∧ sc_history p h ⇒
 acalls [F;F;F;T;T;F] [p;k;sc_path p k h] (pickU p k (sc_path p k h))”,
 strip_tac >> simp [pick] >> SELECT_ELIM_TAC >> metis_tac [selected]);
val nextU=prove(“specWF p ∧ sc_key p k ∧ sc_history p h ∧
 item k v y c = pickU p k (sc_path p k h) ⇒ sc_edges y (edgesU y)”,
 strip_tac >> drule_all selected >> strip_tac >>
 ‘item k v y c=item k v' y' c'’ by metis_tac [choiceU,uniqueU] >>
 fs [item_def,enc_def] >> simp [edge] >> SELECT_ELIM_TAC >> metis_tac []);
