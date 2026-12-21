(* A recursive interpreter for programs of head/tail selectors. *)
val pathBody=Define ‘pathBody =
 enc [Sym 15;enc [Sym 37;Sym 113];
   enc [Sym 5;Sym 2;enc [Sym 20;Sym 113];
    enc [Sym 15;enc [Sym 19;Sym 113];enc [Sym 19;Sym 36];enc [Sym 20;Sym 36]]];Sym 36]’;
val pathSource=Define ‘pathSource = [(2:num,[113:num;36],pathBody)]’;
val pathCode=Define ‘pathCode = tableI [(2,formalsE [113;36],pathBody)]’;
val pathPublic=prove(“publicO pathSource = SOME pathCode”, EVAL_TAC);
val pathAdmit=prove(“specInterpreter pathCode”,metis_tac [pathPublic,public30]);
val raw30=prove(
 “¬(∀i p. specInterpreter i ∧ specAdmissible i p ⇒ specWF (specS i p) ∧
 (∀x. specObsEq (specRun (specS i p) [x]) (specRun i [p;x])))”,
 strip_tac >> first_x_assum (qspecl_then [‘pathCode’,‘Nil’] mp_tac) >>
 mp_tac (Q.SPECL [‘pathCode’,‘Nil’] exact30) >>
 simp [pathAdmit,admission30] >> metis_tac [mismatch30,interp30,pathAdmit,allocationWF_def]);
val encodePath=Define ‘
 (encodePath []=Nil) ∧
 (encodePath (b::bs)=Cell (if b then Sym 1 else Sym 0) (encodePath bs))’;
val selectPath=Define ‘
 (selectPath [] x=OK x) ∧
 (selectPath (b::bs) x=case x of Cell l r => selectPath bs (if b then l else r) | _ => Fault x)’;
val readPath=EVAL “sourceO 2 pathBody”;
val lookupPath=prove(
 “ALOOKUP (srcJ sourceO pathCode) 2=SOME ([113;36],sourceO 2 pathBody)”,
 simp [pathCode,srcJ_def,formalsJ]);
val unfoldPath=prove(
 “goK (srcJ sourceO pathCode) 2 [s;x] k initial =
 evalK (srcJ sourceO pathCode) k [(113,s);(36,x)] (sourceO 2 pathBody) initial”,
 simp [goK_def,lookupPath]);
val evalPathRules=map (fn e => SIMP_RULE (srw_ss()) [] (Q.INST [‘e’|->e] (SPEC_ALL (CONJUNCT2 evalK_def)))) [‘IfK g a b’,‘Prim opn a’,‘More a b’,‘Var i’,‘Lit v’,‘Named i a’];
val pathTac=PURE_ONCE_REWRITE_TAC [unfoldPath] >> PURE_ONCE_REWRITE_TAC [readPath] >>
 simp (evalPathRules @ [encodePath,CONJUNCT1 evalK_def,lookupPath,nextK_def,argsK_def,stepK_def,liftK_def,
       pairD_def,headD_def,tailD_def,ret_def,fail_def,bad_def,initial_def]);
val pathBase=prove(
 “goK (srcJ sourceO pathCode) 2 [encodePath [];x] (SUC(SUC(SUC(SUC n)))) initial=(OK x,initial)”,
 pathTac);
val pathStep=prove(
 “goK (srcJ sourceO pathCode) 2 [encodePath (b::bs);x] (SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC n)))))))) initial =
 case x of Cell l r => goK (srcJ sourceO pathCode) 2 [encodePath bs;if b then l else r]
 (SUC(SUC(SUC(SUC(SUC(SUC n)))))) initial | _ => (Fault x,initial)”,
 Cases_on ‘b’ >> Cases_on ‘x’ >> simp [unfoldPath] >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [readPath])) >> simp (evalPathRules @ [encodePath,lookupPath,nextK_def,argsK_def,stepK_def,liftK_def,pairD_def,headD_def,tailD_def,ret_def,fail_def,initial_def]));
