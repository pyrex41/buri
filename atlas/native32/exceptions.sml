val exitU=Define ‘exitU P rho e z ⇔ ∀k.
 hopsB (freeU P) <|ctl:=Eval rho e;kont:=k;mem:=machineU|> <|ctl:=z;kont:=k;mem:=machineU|>’;
val badHd=Define ‘badHdU=Throw (XPrim PHd)’;
val success=prove(“exitU P rho e (Ret v) ⇔ evU P rho e v”,simp [exitU,ev,goes]);
val outIf=prove(“evU P rho a (VBool x) ∧ exitU P rho (if x then b else c) z ⇒
 exitU P rho (EIf a b c) z”,
 simp [ev,goes,exitU] >> strip_tac >> gen_tac >> irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (VBool x);kont:=KIf b c rho::k;mem:=machineU|>’ >> simp [] >>
 irule prep >> Cases_on ‘x’ >> fs [next_def,ret_move_def]);
val outCall=prove(“evU P rho a u ∧ evU P rho b v ∧
 lookup f machineU.gfuns=SOME (FUser [i;j] e) ∧ exitU P [(i,u);(j,v)] e z ⇒
 exitU P rho (ECall f [a;b]) z”,
 simp [ev,goes,exitU] >> strip_tac >> gen_tac >> irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret u;kont:=KCallArgs f [] [b] rho::k;mem:=machineU|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret v;kont:=KCallArgs f [u] [] rho::k;mem:=machineU|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def,call_named_def,continue_with_def]);
val consFail=prove(“exitU P rho a badHdU ∨ (evU P rho a x ∧ exitU P rho b badHdU) ⇒
 exitU P rho (ECall [0] [a;b]) badHdU”,
 simp [ev,goes,exitU,badHd] >> strip_tac >> gen_tac >> irule prep >> simp [next_def,eval_move_def,push_def,stack]
 >- (irule transB >> qexists_tac ‘<|ctl:=Throw (XPrim PHd);kont:=KCallArgs [0] [] [b] rho::k;mem:=machineU|>’ >>
 simp [] >> irule oneB >> simp [next_def,throw_move_def]) >>
 irule transB >> qexists_tac ‘<|ctl:=Ret x;kont:=KCallArgs [0] [] [b] rho::k;mem:=machineU|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Throw (XPrim PHd);kont:=KCallArgs [0] [x] [] rho::k;mem:=machineU|>’ >>
 simp [] >> irule oneB >> simp [next_def,throw_move_def]);
val lambda=Define ‘lambdaU i=ELam i (ECall (of_string "hd") [EVar i])’;
val funVal=Define ‘funU i rho=VLam i (ECall (of_string "hd") [EVar i]) rho’;
val lambdaEval=prove(“evU P rho (lambdaU i) (funU i rho)”,simp [ev,goes,lambda,funVal] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def]);
val outHead=prove(“∀x. exitU P ((i,wireU x)::env) (ECall (of_string "hd") [EVar i])
 (if pairU x then Ret (wireU (shHead x)) else badHdU)”,
 gen_tac >> simp [exitU] >> gen_tac >> irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule prep >> simp [next_def,eval_move_def,lookup_def,textU] >>
 irule oneB >> Cases_on ‘x’ >> simp (next_def::ret_move_def::badHd::dom_def::shHead_def::short@intSimp@prims));
val appHead=prove(“evU P rho a (funU i env) ∧ evU P rho b (wireU x) ⇒
 exitU P rho (EApp a [b]) (if pairU x then Ret (wireU (shHead x)) else badHdU)”,
 simp [ev,goes,exitU] >> strip_tac >> gen_tac >> irule prep >> simp [next_def,eval_move_def,push_def,stack] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (funU i env);kont:=KHead [b] rho::k;mem:=machineU|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (wireU x);kont:=KArgs (funU i env) [] [] rho::k;mem:=machineU|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def,apply_value_def,funVal,continue_with_def,REWRITE_RULE [exitU] outHead]);
