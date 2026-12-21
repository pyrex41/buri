val observedDef=literalFile "observedFile" "observed.kl";
val registeredDef=literalFile "registeredFile" "registered.kl";
val stockDef=literalFile "stockFile" "stock.kl";
val actualDef=literalFile "actualFile" "installed.kl";
val lowerDef=literalFile "lowerFile" "lowered.kl";
val freshness=save_thm("binder_freshness",EQT_ELIM (EVAL “freshS (block shenFile)”));
val compiled=EVAL “compileS (block shenFile)”;
val _=if aconv (rhs(concl compiled)) “NONE:string option” then raise Fail "uncompiled"
 else if aconv (rand(rhs(concl compiled))) (rhs(concl captureDef)) then ()
 else let val out=TextIO.openOut "disagreement.kl" in
 TextIO.output(out,stringSyntax.fromHOLstring(rand(rhs(concl compiled)))); TextIO.closeOut out;
 raise Fail "compiler output mismatch" end;
Theorem checker_compilation:
 compileS (block shenFile) = SOME psFile
Proof
 PURE_REWRITE_TAC [compiled,captureDef] >> REFL_TAC
QED
Theorem capture_fidelity:
 compileS (block shenFile) = SOME observedFile ∧
 observedFile = registeredFile ∧ registeredFile = stockFile ∧ stockFile = psFile
Proof
 PURE_REWRITE_TAC [checker_compilation,observedDef,registeredDef,stockDef,captureDef] >>
 simp []
QED
