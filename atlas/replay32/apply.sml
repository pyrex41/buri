val appN=prove(
 “P.stack_limit=NONE ∧ goesB P s rho h u ∧ goesB P s rho a x ∧
 (∀k. apply_value P u [x] k s=MTau <|ctl:=Ret v;kont:=k;mem:=s|>) ⇒
 goesB P s rho (EApp h [a]) v”,
 simp [goes] >> rpt strip_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret u;kont:=KHead [a] rho::k;mem:=s|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret x;kont:=KArgs u [] [] rho::k;mem:=s|>’ >>
 simp [] >> irule oneB >> simp [next_def,ret_move_def]);
val nativeCall=prove(
 “P.stack_limit=NONE ∧ lookup g s.gfuns=SOME (FUser [i;j;l] b) ∧
 goesB P s rho h (VPartial g []) ∧ goesB P s rho a x ∧ goesB P s rho c y ∧ goesB P s rho d z ∧
 goesB P s [(i,x);(j,y);(l,z)] b v ⇒
 goesB P s rho (EApp (EApp (EApp h [a]) [c]) [d]) v”,
 strip_tac >>
 ‘goesB P s rho (EApp h [a]) (VPartial g [x])’ by
 (irule appN >> simp [] >> qexistsl_tac [‘VPartial g []’,‘x’] >>
 simp [apply_value_def,call_named_def]) >>
 ‘goesB P s rho (EApp (EApp h [a]) [c]) (VPartial g [x;y])’ by
 (irule appN >> simp [] >> qexistsl_tac [‘VPartial g [x]’,‘y’] >>
 simp [apply_value_def,call_named_def]) >>
 fs [goes] >> gen_tac >> irule prep >> simp [next_def,eval_move_def,push_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (VPartial g [x;y]);kont:=KHead [d] rho::k;mem:=s|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret z;kont:=KArgs (VPartial g [x;y]) [] [] rho::k;mem:=s|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def,apply_value_def,call_named_def,continue_with_def]);
val edgeCall=prove(
 “∀P s x i j l b v f ps e. P.stack_limit=NONE ∧
 OPTION_MAP (EL 5) checkerN=SOME (f,ps,e) ∧
 lookup (of_string "cc.collect") s.gfuns=SOME (FUser [i;j;l] b) ∧
 goesB P s (ZIP(ps,[x])) (ECall (of_string "fn") [ESym (of_string "cc.collect")])
    (VPartial (of_string "cc.collect") []) ∧
 goesB P s [(i,x);(j,VNil);(l,VNil)] b v ⇒
 goesB P s (ZIP(ps,[x])) e v”,
 PURE_REWRITE_TAC [actualEdges] >> simp [] >> rpt strip_tac >> gvs [] >>
 irule nativeCall >> simp [] >> qexistsl_tac [‘b’,‘of_string "cc.collect"’,‘i’,‘j’,‘l’,‘x’,‘VNil’,‘VNil’] >>
 simp [] >> conj_tac >- (irule varOK >> EVAL_TAC) >>
 simp [goes] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def]);
