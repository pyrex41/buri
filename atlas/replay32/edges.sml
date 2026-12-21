open GenerateTheory;
val yesR=prove(“goesB P s rho (EBool b) (VBool b)”,
 rw [goes] >> irule oneB >> simp [next_def,eval_move_def]);
val memberOK=prove(
 “readyR P s ∧ goesB P s rho e (wireB x) ⇒
 ∀ks. goesB P s rho (containsR e ks) (VBool (MEM x ks))”,
 strip_tac >> Induct >> simp [member,yesR] >> gen_tac >>
 irule choose >> simp [] >> qexists_tac ‘x=h’ >>
 conj_tac >- (irule equalB >> metis_tac [litOK,abiR]) >>
 rw [yesR] >> gvs []);
val edgesJump=prove(
 “P.stack_limit=NONE ∧ goesB P (installR ks prog) rho a x ∧
 goesB P (installR ks prog) [([0],x)] (checkEdgesR ks) v ⇒
 goesB P (installR ks prog) rho (ECall [11] [a]) v”,
 ‘lookup [11] (installR ks prog).gfuns=SOME (FUser [[0]] (checkEdgesR ks))’ by
 simp [install,primitives,EVAL “COUNT_LIST 10”,lookup_def,text_eqb_def] >>
 simp [goes] >> rpt strip_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret x;kont:=KCallArgs [11] [] [] rho::k;mem:=installR ks prog|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def,call_named_def,continue_with_def]);
val variable=prove(“goesB P s [([0],wireB x)] (EVar [0]) (wireB x)”,
 irule varOK >> simp [lookup_def,text_eqb_def]);
val nilE=prove(“goesB P s rho ENil (wireB Nil)”, simp [wire,goes] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def]);
val coverage=prove(
 “P.stack_limit=NONE ⇒ ∀es. goesB P (installR ks prog)
 [([0],wireB (pushes Nil es Nil))] (checkEdgesR ks) (VBool (EVERY (λx. MEM x ks) es))”,
 strip_tac >> ‘readyR P (installR ks prog)’ by metis_tac [installed] >>
 Induct >> simp [pushes_def] >> rpt gen_tac >> PURE_ONCE_REWRITE_TAC [support] >>
 irule choose >> simp []
 >- (qexists_tac ‘Nil=Nil’ >> PURE_REWRITE_TAC [] >> conj_tac
 >- (irule equalB >> metis_tac [variable,nilE,abiR]) >> simp [yesR]) >>
 qexists_tac ‘Cell (Cell h (Cell Nil Nil)) (pushes Nil es Nil)=Nil’ >> conj_tac
 >- (irule equalB >> metis_tac [variable,nilE,abiR]) >>
 simp [] >> irule choose >> simp [] >> qexists_tac ‘MEM h ks’ >> conj_tac
 >- (irule memberOK >> simp [] >> irule headR >> simp [] >>
 qexists_tac ‘Cell Nil Nil’ >> irule headR >> simp [] >> metis_tac [variable]) >>
 Cases_on ‘MEM h ks’ >> simp [yesR] >> irule edgesJump >> simp [] >>
 qexists_tac ‘wireB (pushes Nil es Nil)’ >> simp [] >> irule tailR >>
 simp [] >> metis_tac [variable]);
val entryR=prove(“P.stack_limit=NONE ∧ okR prog ∧ normal n prog f ar fnc ∧ LENGTH xs=ar ∧ fnc xs unused=Specialize$ret v ∧ goesB P (installR ks prog) rho e (wireB (enc xs)) ⇒ goesB P (installR ks prog) rho (ECall [10;f] [e]) (wireB v)”,metis_tac [normalR,namedR]);
val selCode=Define ‘selR p k h = ECall [10;22] [litB (enc [p;k;sc_path p k (enc h)])]’;
val selOK=prove(
 “P.stack_limit=NONE ∧ specWF p ∧ (k,h) ∈ domainF p ⇒
 goesB P (installR ks (srcJ sourceO specSelf)) rho (selR p k h)
 (wireB (item k (formF p k h) (bodyF p k h) (proofF p k h)))”,
 strip_tac >>
 ‘LENGTH (argsK p)=LENGTH (rowsF (defsE p))’ by (fs [specWF_def] >> metis_tac [encodeF,unpack5,decodeE]) >>
 PURE_REWRITE_TAC [selCode,path_equivalence] >>
 drule_all chosenF >> PURE_REWRITE_TAC [goodF_def,acalls_def,yields_def,pathF_def] >>
 strip_tac >> qpat_x_assum ‘∀n. _’ (qspec_then ‘b’ mp_tac) >>
 simp [] >> strip_tac >> irule entryR >> simp [allSafe] >>
 qexistsl_tac [‘Specialize$run onlineV3 b [F;F;F;T;T;F]’,‘b’,‘[p;enc [Sym i;enc ps];enc (pathF p (enc [Sym i;enc ps]) h)]’] >> simp [selectN,pathF_def] >> irule litOK >> metis_tac [installed,abiR]);
val colCode=Define ‘colR e = ECall [10;28] [ECall [0] [e;litB (enc [Nil;Nil])]]’;
val colOK=prove(
 “P.stack_limit=NONE ∧ scan F y es ∧ goesB P (installR ks (srcJ sourceO specSelf)) rho e (wireB y) ⇒
 goesB P (installR ks (srcJ sourceO specSelf)) rho (colR e) (wireB (pushes Nil es Nil))”,
 strip_tac >> ‘acalls [F;F;T;F;F] [y;Nil;Nil] (pushes Nil es Nil)’ by metis_tac [collect_exactE] >>
 fs [acalls_def,yields_def] >>
 qpat_x_assum ‘∀n. _’ (qspec_then ‘b’ mp_tac) >> simp [] >> strip_tac >>
 simp [colCode] >> irule entryR >> simp [allSafe] >>
 qexistsl_tac [‘Specialize$run onlineV3 b [F;F;T;F;F]’,‘b’,‘[y;Nil;Nil]’] >>
 simp [collectN] >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [enc_def] THENC ONCE_REWRITE_CONV [wire])) >>
 irule consB >> metis_tac [litOK,installed,abiR]);
