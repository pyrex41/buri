open relationTheory;
val wire=Define ‘
 (wireB Nil=VNil) ∧ (wireB (Sym i)=VSym [i]) ∧
 (wireB (Proc i)=VStr [i]) ∧ (wireB (Num n)=VNum (NInt n)) ∧
 (wireB (Cell a b)=VCons (wireB a) (wireB b))’;
val eqWire=prove(
 “∀x y. eq_go P h f (wireB x) (wireB y)=SOME (x=y)”,
 Induct_on ‘x’ >> rpt gen_tac >> Cases_on ‘y’ >> simp [wire,eq_go_def,text_eqb_def,num_cmp_def,opaque_value_def] >>
 rw [] >> fs []);
val klEq=prove(
 “kl_eq P h (wireB x) (wireB y)=SOME (x=y)”,
 simp [kl_eq_def,Once eq_depth_def,eqWire]);
val hops=Define ‘hopsB P = RTC (λc d. next P c=MTau d)’;
val oneB=prove(“next P c=MTau d ⇒ hopsB P c d”,
 simp [hops] >> metis_tac [RTC_SINGLE]);
val transB=prove(“hopsB P a b ∧ hopsB P b c ⇒ hopsB P a c”,
 simp [hops] >> metis_tac [RTC_TRANSITIVE,transitive_def]);
val goes=Define ‘goesB P s env e v ⇔ ∀k.
 hopsB P <|ctl:=Eval env e;kont:=k;mem:=s|> <|ctl:=Ret v;kont:=k;mem:=s|>’;
val abi=Define ‘abiB P s ⇔ P.stack_limit=NONE ∧
 lookup [0] s.gfuns=SOME (FPrim PCons) ∧ lookup [1] s.gfuns=SOME (FPrim PEqual)’;
val prep=prove(
 “next P a=MTau b ∧ hopsB P b c ⇒ hopsB P a c”,metis_tac [transB,oneB]);
val seqB=prove(
 “goesB P s env a x ∧ hopsB P <|ctl:=Ret x; kont:=k;mem:=s|> c ⇒
 hopsB P <|ctl:=Eval env a;kont:=k;mem:=s|> c”,
 metis_tac [goes,transB]);
val callB=prove(
 “abiB P s ∧ goesB P s env a x ∧ goesB P s env b y ∧
 (∀k. call_named P g [x;y] k s=MTau <|ctl:=Ret z;kont:=k;mem:=s|>) ⇒
 goesB P s env (ECall g [a;b]) z”,
 simp [goes,abi] >> rpt strip_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret x;kont:=KCallArgs g [] [b] env::k;mem:=s|>’ >> simp [] >>
 irule prep >> simp [next_def,ret_move_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret y;kont:=KCallArgs g [x] [] env::k;mem:=s|>’ >> simp [] >>
 irule oneB >> simp [next_def,ret_move_def]);
val primB=[abi,call_named_def,prim_arity_def,prim_move_def,prim_rule_def,
 rule_cons_def,rule_equal_def,klEq,buriKLPrimitivesTheory.ret_def,
 pout_config_def,continue_with_def];
val consB=prove(
 “abiB P s ∧ goesB P s env a x ∧ goesB P s env b y ⇒
 goesB P s env (ECall [0] [a;b]) (VCons x y)”,
 strip_tac >> irule callB >> simp [] >> qexistsl_tac [‘x’,‘y’] >> fs primB);
val equalB=prove(
 “abiB P s ∧ goesB P s env a (wireB x) ∧ goesB P s env b (wireB y) ⇒
 goesB P s env (ECall [1] [a;b]) (VBool (x=y))”,
 strip_tac >> irule callB >> simp [] >> qexistsl_tac [‘wireB x’,‘wireB y’] >> fs primB);
val ifB=prove(
 “abiB P s ∧ goesB P s env a (VBool x) ∧
 goesB P s env b (VBool y) ∧ goesB P s env c (VBool z) ⇒
 goesB P s env (EIf a b c) (VBool (if x then y else z))”,
 simp [goes,abi] >> rpt strip_tac >>
 irule prep >> simp [next_def,eval_move_def,push_def] >>
 irule transB >> qexists_tac ‘<|ctl:=Ret (VBool x);kont:=KIf b c env::k;mem:=s|>’ >> simp [] >>
 irule prep >> Cases_on ‘x’ >> simp [next_def,ret_move_def]);
val literal=Define ‘
 (litB Nil=ENil) ∧ (litB (Sym i)=ESym [i]) ∧ (litB (Num n)=ENum (NInt n)) ∧
 (litB (Proc i)=EStr [i]) ∧ (litB (Cell a b)=ECall [0] [litB a;litB b])’;
val litOK=prove(
 “abiB P s ⇒ ∀x. goesB P s env (litB x) (wireB x)”,
 strip_tac >> Induct >> simp [literal,wire] >> TRY (metis_tac [consB] >> NO_TAC) >>
 rw [goes] >> irule oneB >> simp [next_def,eval_move_def]);
val boolOK=prove(
 “goesB P s env (EBool b) (VBool b)”,
 rw [goes] >> irule oneB >> simp [next_def,eval_move_def]);
val varOK=prove(
 “lookup name env=SOME v ⇒ goesB P s env (EVar name) v”,
 rw [goes] >> irule oneB >> simp [next_def,eval_move_def]);
val runB=Define ‘runB P n c = buriKLMetatheory$run P (λw q. (REof,())) (λw. NONE) I n c ()’;
val completed=Define ‘doneB P c v ⇔ ∃b. ∀n. runB P n c =
 if n<b then VExhausted [] else VDone [] (Normal v)’;
val doneStep=prove(
 “next P c=MTau d ∧ doneB P d v ⇒ doneB P c v”,
 simp [completed] >> strip_tac >> qexists_tac ‘SUC b’ >>
 fs [runB] >> Cases >> simp [Once buriKLMetatheoryTheory.run_def,cnext_def,trace_of_def] >>
 rw [add_trace_def]);
val donePath=prove(
 “∀c d. hopsB P c d ⇒ doneB P d v ⇒ doneB P c v”,
 simp [hops] >> ho_match_mp_tac RTC_INDUCT >> metis_tac [doneStep]);
val doneEval=prove(
 “goesB P s env e v ⇒ doneB P <|ctl:=Eval env e;kont:=[];mem:=s|> v”,
 simp [goes] >> strip_tac >> irule donePath >>
 qexists_tac ‘<|ctl:=Ret v;kont:=[];mem:=s|>’ >> simp [completed] >>
 qexists_tac ‘0’ >> simp [runB,Once buriKLMetatheoryTheory.run_def,next_def]);
