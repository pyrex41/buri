open stringTheory;
fun readR path=let val f=TextIO.openIn path in TextIO.inputAll f before TextIO.closeIn f end;
val bytesR=let val t=stringSyntax.fromMLstring (readR "native.online")
 in Define ‘driverBytesR = ^t’ end;
val namesR=let val t=listSyntax.mk_list(map stringSyntax.fromMLstring
 (String.tokens (fn c=>c = #"\n") (readR "replay.names")), “:string”)
 in Define ‘vocabR = ^t’ end;
val lexR=Define ‘atomR (w:string) =
 if w="0" then SOME (Num 0) else if w="1" then SOME (Num 1) else
 if w="2" then SOME (Num 2) else if w="-1073741824" then SOME (Num (-1073741824)) else
 if w="1073741824" then SOME (Num 1073741824) else
 if w="1152921504606846975" then SOME (Num 1152921504606846975) else
 OPTION_MAP Sym (ALOOKUP (ZIP (vocabR,COUNT_LIST (LENGTH vocabR))) w)’;
val flushR=Define ‘
 (flushR "" xs=SOME xs) ∧
 (flushR (c::cs) xs=OPTION_MAP (λv. Cell v xs) (atomR (c::cs)))’;
val stepParse=Define ‘
 (tokenR c NONE=NONE) ∧
 (tokenR c (SOME (buf,xs,stk))=
 if c = #" " ∨ c = #"\n" then OPTION_MAP (λys. ("",ys,stk)) (flushR buf xs)
 else if c = #")" then OPTION_MAP (λys. ("",Nil,ys::stk)) (flushR buf xs)
 else if c = #"(" then (case stk of []=>NONE | z::zs =>
 OPTION_MAP (λys. ("",Cell ys z,zs)) (flushR buf xs))
 else SOME (c::buf,xs,stk))’;
val parserR=Define ‘parseR bytes =
 case FOLDR tokenR (SOME ("",Nil,[])) bytes of
 SOME ("",Cell x Nil,[])=> SOME x | _=>NONE’;
val decodeR=prove(“parseR driverBytesR=SOME specSelf”,EVAL_TAC);
val launch=Define ‘launchR bytes ws =
 OPTION_MAP (λd. installR (MAP FST ws) (srcJ sourceO d)) (parseR bytes)’;
val sourceR=prove(
 “∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 (specCheck p s r d ⇔ ∃w st fuel.
 launchR driverBytesR (readTapeB w)=SOME st ∧
 runB P fuel <|ctl:=Eval (inputsB r d) (rawR p s w);kont:=[];mem:=st|> =
 VDone [] (Normal (VBool T)))”,
 simp [launch,decodeR] >> metis_tac [REWRITE_RULE [beginR,machineR] exactR]);
