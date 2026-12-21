val ops=Define ‘primsR = [PCons;PEqual;PHd;PTl;PConsP;PNumberP;PAdd;PSub;PMul;PLt]’;
val primitives=Define ‘builtinsR = MAP (λi. ([i],FPrim (EL i primsR))) (COUNT_LIST 10)’;
val env=Define ‘readyR P st ⇔ P.stack_limit=NONE ∧
 ∀i. i<10 ⇒ lookup [i] st.gfuns=SOME (FPrim (EL i primsR))’;
val abiR=prove(“readyR P s ⇒ abiB P s”,
 simp [env,abi] >> strip_tac >> first_x_assum (fn t=>map_every (fn i=>mp_tac (SPEC i t)) [“0:num”,“1:num”]) >> simp [ops]);
val oneArg=prove(
 “readyR P s ∧ goesB P s env a x ∧
 (∀k. call_named P g [x] k s=MTau <|ctl:=Ret z;kont:=k;mem:=s|>) ⇒
 goesB P s env (ECall g [a]) z”,
 simp [goes,env] >> rpt strip_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret x;kont:=KCallArgs g [] [] env::k;mem:=s|>’ >>
 simp [] >> irule oneB >> simp [next_def,ret_move_def]);
val jump=prove(
 “readyR P s ∧ goesB P s env a x ∧ lookup [10;f] s.gfuns=SOME (FUser [[0]] b) ∧
 goesB P s [([0],x)] b v ⇒ goesB P s env (ECall [10;f] [a]) v”,
 simp [goes,env] >> rpt strip_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret x;kont:=KCallArgs [10;f] [] [] env::k;mem:=s|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def,call_named_def,continue_with_def]);
val choose=prove(
 “readyR P s ∧ goesB P s env a (VBool x) ∧ goesB P s env (if x then b else c) y ⇒
 goesB P s env (EIf a b c) y”,
 simp [goes,env] >> rpt strip_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (VBool x);kont:=KIf b c env::k;mem:=s|>’ >>
 simp [] >> irule prep >> Cases_on ‘x’ >> fs [next_def,ret_move_def]);
val letR=prove(
 “readyR P s ∧ goesB P s env a x ∧ goesB P s (([1],x)::env) b y ⇒
 goesB P s env (ELet [1] a b) y”,
 simp [goes,env] >> rpt strip_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret x;kont:=KLet [1] b env::k;mem:=s|>’ >>
 simp [] >> irule prep >> simp [next_def,ret_move_def]);
val rulesR=primB@[ops,rule_hd_def,rule_tl_def,rule_consp_def,rule_numberp_def,
 rule_arith_def,rule_cmp_def,int_or_def,num_cmp_def];
fun slot i = prove(
 “readyR P s ⇒ lookup [^i] s.gfuns=SOME (FPrim (EL ^i primsR))”,
 simp [env] >> metis_tac [DECIDE “^i < (10:num)”]);
fun unary i =
 strip_tac >> irule oneArg >> simp [] >> TRY (conj_tac >- simp []) >>
 qexists_tac ‘wireB (Cell a b)’ >> drule (slot i) >> simp [wire] >> strip_tac >> fs (wire::rulesR);
val headR=prove(
 “readyR P s ∧ goesB P s rho e (wireB (Cell a b)) ⇒ goesB P s rho (ECall [2] [e]) (wireB a)”,
 unary “2:num”);
val tailR=prove(
 “readyR P s ∧ goesB P s rho e (wireB (Cell a b)) ⇒ goesB P s rho (ECall [3] [e]) (wireB b)”,
 unary “3:num”);
val test=Define ‘asDataR e=EIf e (ESym [1]) (ESym [0])’;
val truthR=prove(
 “readyR P s ∧ goesB P s rho e (VBool b) ⇒ goesB P s rho (asDataR e) (wireB (truth b))”,
 strip_tac >> simp [test] >> irule choose >> simp [] >> qexists_tac ‘b’ >>
 Cases_on ‘b’ >> fs [truth_def,wire] >> simp [goes] >> gen_tac >> irule oneB >> simp [next_def,eval_move_def]);
val unaryOp=Define ‘unaryR opn ⇔ MEM opn [HdK;TlK;PairK;NumK]’;
val binaryOp=Define ‘binaryR opn ⇔ MEM opn [ConsK;EqK;AddK;SubK;MulK;LtK]’;
val op1=Define ‘oneR opn a=case opn of
 HdK => ECall [2] [a] | TlK => ECall [3] [a] | PairK => asDataR (ECall [4] [a])
 | _ => asDataR (ECall [5] [a])’;
val op2=Define ‘twoR opn a b=case opn of
 ConsK => ECall [0] [a;b] | EqK => asDataR (ECall [1] [a;b])
 | AddK => ECall [6] [a;b] | SubK => ECall [7] [a;b]
 | MulK => ECall [8] [a;b] | _ => asDataR (ECall [9] [a;b])’;
val arithR=[stepK_def,liftK_def,headD_def,tailD_def,pairD_def,numberD_def,
 SpecializeTheory.ret_def,fail_def,addD_def,SpecializeTheory.subD_def,mulD_def,lessD_def,checked_def,equalD_def];
val tT=SIMP_RULE (srw_ss()) [truth_def] (Q.INST [‘b’|->‘T’] truthR);
val tF=SIMP_RULE (srw_ss()) [truth_def] (Q.INST [‘b’|->‘F’] truthR);
val ok1=prove(
 “readyR P s ∧ goesB P s rho e (wireB x) ∧ unaryR opn ∧ stepK opn [x] w=(OK z,t) ⇒
 goesB P s rho (oneR opn e) (wireB z)”,
 simp [unaryOp] >> rpt strip_tac >> gvs [op1] >>
 Cases_on ‘x’ >> gvs arithR >>
 TRY (drule_all headR >> simp [] >> NO_TAC) >>
 TRY (drule_all tailR >> simp [] >> NO_TAC) >>
 (irule tT ORELSE irule tF) >> simp [] >>
 irule oneArg >> simp [] >>
 qpat_x_assum ‘goesB _ _ _ _ _’ (fn th=>EXISTS_TAC (rand(concl th)) >> assume_tac th) >>
 drule (slot “4:num”) >> drule (slot “5:num”) >> simp [] >> rpt strip_tac >> fs (wire::rulesR));
