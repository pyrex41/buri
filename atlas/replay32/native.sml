open stringTheory;
val bytesN=let val f=TextIO.openIn "checker.kl"
 val t=stringSyntax.fromMLstring (TextIO.inputAll f before TextIO.closeIn f)
 in Define ‘checkerBytesN = ^t’ end;
val flushN=Define ‘flushN word xs =
 if word="" then xs else VCons
 (if word="true" then VBool T else if word="false" then VBool F
 else VSym (of_string word)) xs’;
val tokenN=Define ‘
 (tokenN c NONE=NONE) ∧
 (tokenN c (SOME (buf,xs,stk))=
 if c = #" " ∨ c = #"\n" then SOME ("",flushN buf xs,stk)
 else if c = #")" then SOME ("",VNil,flushN buf xs::stk)
 else if c = #"(" then (case stk of []=>NONE | z::zs =>
 SOME ("",VCons (flushN buf xs) z,zs))
 else SOME (c::buf,xs,stk))’;
val readN=Define ‘formsN bytes =
 case FOLDR tokenN (SOME ("",VNil,[])) bytes of
 SOME ("",VCons x VNil,[])=> SOME x | _=>NONE’;
val defsN=Define ‘
 (parseDefsN VNil=SOME []) ∧
 (parseDefsN (VCons x xs)=
 case (buriKLParse$parse [] x,parseDefsN xs) of
 (SOME (EDefun f ps e),SOME ds)=>SOME ((f,ps,e)::ds) | _=>NONE) ∧
 (parseDefsN _=NONE)’;
val codeN=Define ‘checkerN=OPTION_BIND (formsN checkerBytesN) parseDefsN’;
val evaluatedN=EVAL “checkerN”;
val signaturesN=prove(
 “OPTION_MAP (MAP (λ(f,ps,e). (f,LENGTH ps))) checkerN =
 SOME (MAP (λ(f,n). (of_string f,n))
 [("cc.pattern",1);("cc.pats",2);("cc.key",2);("cc.history",2);("cc.path",3);
  ("cc.edges",1);("cc.cover",2);("cc.rows",7);("cc.distinct",1);("cc.verify",5)])”,
 PURE_REWRITE_TAC [evaluatedN] >> EVAL_TAC);
val installN=prove(
 “∃ds. checkerN=SOME ds ∧
 ∀P rho k s f ps e. MEM (f,ps,e) ds ⇒
 next P <|ctl:=Eval rho (EDefun f ps e);kont:=k;mem:=s|> =
 MTau <|ctl:=Ret (VSym f);kont:=k;mem:=install_fun s f ps e|>”,
 ‘∃ds. checkerN=SOME ds ∧ EVERY (λ(f,ps,e). nodupb ps) ds’ by
 (PURE_REWRITE_TAC [evaluatedN] >> simp [] >> EVAL_TAC) >>
 qexists_tac ‘ds’ >> fs [EVERY_MEM,pairTheory.FORALL_PROD] >> rpt strip_tac >>
 ‘nodupb ps’ by metis_tac [] >> simp [next_def,eval_move_def]);
val actualEdges=prove(
 “OPTION_MAP (EL 5) checkerN = SOME
 (of_string "cc.edges",[of_string "V2148"],
 EApp (EApp (EApp (ECall (of_string "fn") [ESym (of_string "cc.collect")])
 [EVar (of_string "V2148")]) [ENil]) [ENil])”,
 PURE_REWRITE_TAC [evaluatedN] >> EVAL_TAC);
