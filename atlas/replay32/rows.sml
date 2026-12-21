val readySelf=prove(“P.stack_limit=NONE ⇒ readyR P (installR ks (srcJ sourceO specSelf))”,simp [installed]);
val row=Define ‘rowR e = ELet [1] e
 (ECall [0] [ECall [2] [EVar [1]]; ECall [0] [ECall [2] [ECall [3] [EVar [1]]];
 ECall [0] [ECall [2] [ECall [3] [ECall [3] [EVar [1]]]];ENil]]])’;
val body=Define ‘bodyR e=ECall [2] [ECall [3] [ECall [3] [e]]]’;
val proof=Define ‘proofR e=ECall [2] [ECall [3] [ECall [3] [ECall [3] [e]]]]’;
val headStep=prove(
 “readyR P s ∧ goesB P s rho a (wireB (Cell x y)) ⇒
 goesB P s rho (ECall [2] [a]) (wireB x) ∧ goesB P s rho (ECall [3] [a]) (wireB y)”,
 metis_tac [headR,tailR]);
val dataCons=prove(
 “readyR P s ∧ goesB P s rho a (wireB x) ∧ goesB P s rho b (wireB y) ⇒
 goesB P s rho (ECall [0] [a;b]) (wireB (Cell x y))”,
 simp [wire] >> metis_tac [consB,abiR]);
val fields=prove(
 “readyR P s ∧ goesB P s rho e (wireB (item k v y c)) ⇒
 goesB P s rho (bodyR e) (wireB y) ∧ goesB P s rho (proofR e) (wireB c)”,
 simp [body,proof,item_def,enc_def] >> strip_tac >>
 drule_all headStep >> strip_tac >> drule_all headStep >> strip_tac >>
 drule_all headStep >> strip_tac >> drule_all headStep >> simp []);
val toRow=prove(
 “readyR P s ∧ goesB P s rho e (wireB (item k v y c)) ⇒
 goesB P s rho (rowR e) (wireB (rowD k v y))”,
 strip_tac >> simp [row] >> irule letR >> simp [] >>
 qexists_tac ‘wireB (item k v y c)’ >> simp [rowD_def] >>
 ‘goesB P s (([1],wireB (item k v y c))::rho) (EVar [1]) (wireB (item k v y c))’ by
 (irule varOK >> simp [lookup_def,text_eqb_def]) >>
 fs [item_def,enc_def] >> irule dataCons >> simp [] >> conj_tac
 >- (irule headR >> simp [] >> metis_tac []) >>
 irule dataCons >> simp [] >> conj_tac
 >- (irule headR >> simp [] >> qexists_tac ‘Cell y (Cell c Nil)’ >> metis_tac [tailR]) >>
 irule dataCons >> simp [nilE] >> irule headR >> simp [] >>
 qexists_tac ‘Cell c Nil’ >> irule tailR >> simp [] >> qexists_tac ‘v’ >> metis_tac [tailR]);
val bothR=prove(
 “readyR P s ∧ goesB P s rho e (VBool a) ∧ goesB P s rho f (VBool b) ⇒
 goesB P s rho (bothB e f) (VBool (a ∧ b))”,
 strip_tac >> simp [bothB_def] >> irule choose >> simp [] >> qexists_tac ‘a’ >>
 Cases_on ‘a’ >> fs [yesR]);
val expect=Define ‘
 (expectR p project []=ENil) ∧
 (expectR p project ((k,h)::ws)=ECall [0] [project (selR p k h);expectR p project ws])’;
val audit=Define ‘
 (auditR p []=EBool T) ∧
 (auditR p ((k,h)::ws)=bothB (ECall [11] [colR (bodyR (selR p k h))]) (auditR p ws))’;
val checked=Define ‘
 (closedR p ks []=T) ∧
 (closedR p ks ((k,h)::ws) ⇔ EVERY (λx. MEM x ks) (nextF p k h) ∧ closedR p ks ws)’;
val closure=prove(
 “∀ws. closedR p ks ws ⇔ ∀k h. MEM (k,h) ws ⇒ set (nextF p k h) ⊆ set ks”,
 Induct >> simp [checked] >> gen_tac >> PairCases_on ‘h’ >>
 simp [checked,EVERY_MEM,SUBSET_DEF] >> metis_tac []);
val generated=prove(
 “P.stack_limit=NONE ∧ specWF p ⇒ ∀ws. EVERY (λz. z ∈ domainF p) ws ⇒
 goesB P (installR ks (srcJ sourceO specSelf)) rho (expectR p rowR ws)
 (wireB (recordsD (formF p) (bodyF p) ws)) ∧
 goesB P (installR ks (srcJ sourceO specSelf)) rho (expectR p proofR ws)
 (wireB (certs5 (proofF p) ws)) ∧
 goesB P (installR ks (srcJ sourceO specSelf)) rho (auditR p ws) (VBool (closedR p ks ws))”,
 strip_tac >> ‘readyR P (installR ks (srcJ sourceO specSelf))’ by metis_tac [installed] >>
 Induct >- simp [expect,recordsD_def,certs5_def,audit,checked,yesR,nilE] >>
 gen_tac >> PairCases_on ‘h’ >> simp [expect,recordsD_def,certs5_def,audit,checked] >>
 strip_tac >> fs [] >>
 ‘goesB P (installR ks (srcJ sourceO specSelf)) rho (selR p h0 h1)
 (wireB (item h0 (formF p h0 h1) (bodyF p h0 h1) (proofF p h0 h1)))’ by metis_tac [selOK] >>
 drule_all fields >> strip_tac >>
 conj_tac >- (irule dataCons >> metis_tac [toRow]) >>
 conj_tac >- (irule dataCons >> simp []) >>
 irule bothR >> simp [] >> irule edgesJump >> simp [] >>
 qexists_tac ‘wireB (pushes Nil (nextF p h0 h1) Nil)’ >> conj_tac
 >- (irule colOK >> simp [] >> drule_all chosenF >> simp [goodF_def] >> metis_tac []) >>
 metis_tac [coverage]);
