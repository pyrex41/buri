val _=numLib.prefer_num();
Definition decodeS_def:
 decodeS s = OPTION_BIND (formsN s) parseDefsN
End
Definition fromShen_def:
 fromShen = OPTION_BIND (compileS (block shenFile)) decodeS
End
Theorem source_parse:
 fromShen = decodeS psFile ∧ fromShen = decodeS observedFile ∧
 fromShen = decodeS registeredFile ∧ fromShen = decodeS stockFile
Proof
 simp [fromShen_def,checker_compilation,CONJUNCT1 (CONJUNCT2 capture_fidelity),
       CONJUNCT2 (CONJUNCT2 capture_fidelity)]
QED
val beforeOpt=EVAL “decodeS psFile”;
val afterOpt=EVAL “decodeS actualFile”;
Theorem source_signatures:
 OPTION_MAP (MAP (λ(f,ps,e). (f,LENGTH ps))) fromShen =
 SOME (MAP (λ(f,n). (of_string f,n))
 [("cc.pattern",1);("cc.pats",2);("cc.key",2);("cc.history",2);("cc.path",3);
  ("cc.edges",1);("cc.cover",2);("cc.rows",7);("cc.distinct",1);("cc.verify",5)])
Proof
 PURE_REWRITE_TAC [CONJUNCT1 source_parse,beforeOpt] >> EVAL_TAC
QED
Theorem parsed_entry:
 IS_SOME fromShen ∧ IS_SOME (decodeS actualFile) ∧
 OPTION_MAP (EL 9) fromShen = OPTION_MAP (EL 9) (decodeS actualFile)
Proof
 PURE_REWRITE_TAC [CONJUNCT1 source_parse,beforeOpt,afterOpt] >> EVAL_TAC
QED
(* Independently check the resolved variable/symbol distinction on Búri
   ASTs. In particular an accidentally free uppercase atom parses as an
   ESym rather than a failed parse. *)
Definition upperS_def:
 upperS x ⇔ x≠[] ∧ 65 ≤ HD x ∧ HD x ≤ 90
End
Definition scopedS_def:
 (scopedS 0 rho t=F) ∧
 (scopedS (SUC n) rho t =
 let recE=scopedS n rho in
 case t of
 EVar x=>MEM x rho
 | ESym x=> ¬upperS x
 | EBool _=>T | ENil=>T
 | ECall f xs=> ¬upperS f ∧ EVERY recE xs
 | EApp g xs=>recE g ∧ EVERY recE xs
 | ECond cs=> EVERY (λ(a,b). recE a ∧ recE b) cs
 | EIf a b c=>recE a ∧ recE b ∧ recE c
 | EAnd a b=>recE a ∧ recE b
 | EOr a b=>recE a ∧ recE b
 | ETrap a b=>recE a ∧ recE b
 | EFreeze a=>recE a
 | ELam x b=>upperS x ∧ ¬MEM x rho ∧ scopedS n (x::rho) b
 | ELet x a b=>upperS x ∧ ¬MEM x rho ∧ recE a ∧ scopedS n (x::rho) b
 | _=>F)
End
Definition closedDefsS_def:
 closedDefsS ds ⇔ case ds of NONE=>F | SOME defs=>
  LENGTH defs=10 ∧ ALL_DISTINCT (MAP FST defs) ∧
  EVERY (λ(f,ps,b). ¬upperS f ∧ ALL_DISTINCT ps ∧ EVERY upperS ps ∧
    scopedS 128 ps b) defs
End
Theorem parsed_bindings:
 closedDefsS fromShen ∧ closedDefsS (decodeS actualFile)
Proof
 PURE_REWRITE_TAC [CONJUNCT1 source_parse,beforeOpt,afterOpt] >> EVAL_TAC
QED
val _=export_theory();
