open HolKernel Parse boolLib bossLib listTheory stringTheory optionTheory
     buriChezNpReaderTheory buriChezNpGrammarTheory;
val _ = new_theory "buriChezNpSyntax";
Datatype:
 L1_Expr =
   L1_Expr_0_le L1_CaseLambdaExpr
 | L1_Expr_1_x sexp
 | L1_Expr_2_pr sexp
 | L1_Expr_3_quote sexp
 | L1_Expr_4_call sexp L1_Expr (L1_Expr list)
 | L1_Expr_5_if L1_Expr L1_Expr L1_Expr
 | L1_Expr_6_seq L1_Expr L1_Expr
 | L1_Expr_7_set_bang sexp L1_Expr
 | L1_Expr_8_letrec ((sexp # L1_CaseLambdaExpr) list) L1_Expr
 | L1_Expr_9_moi
 | L1_Expr_10_foreign sexp L1_Expr
 | L1_Expr_11_fcallable sexp L1_Expr
 | L1_Expr_12_profile sexp
 | L1_Expr_13_pariah;
 L1_CaseLambdaExpr =
   L1_CaseLambdaExpr_0_case_lambda sexp (L1_CaseLambdaClause list);
 L1_CaseLambdaClause =
   L1_CaseLambdaClause_0_clause (sexp list) sexp L1_Expr
End
Definition grammar_L1_def:
 grammar_L1 = (mkGrammar "CaseLambdaExpr" [("uvar", ["x"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("fixnum", ["interface"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Atom "le"), NONE); ((Atom "x"), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "call"); (Atom "info"); (Atom "e0"); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "set!"); (Atom "x"); (Atom "e")]), NONE); ((Lst [(Atom "letrec"); (Lst [(Lst [(Atom "x"); (Atom "le")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "moi")]), SOME (Str "moi")); ((Lst [(Atom "foreign"); (Atom "info"); (Atom "e")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "e")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L2_Expr =
   L2_Expr_0_let ((sexp # L2_Expr) list) L2_Expr
 | L2_Expr_1_le L2_CaseLambdaExpr
 | L2_Expr_2_x sexp
 | L2_Expr_3_pr sexp
 | L2_Expr_4_quote sexp
 | L2_Expr_5_call sexp L2_Expr (L2_Expr list)
 | L2_Expr_6_if L2_Expr L2_Expr L2_Expr
 | L2_Expr_7_seq L2_Expr L2_Expr
 | L2_Expr_8_set_bang sexp L2_Expr
 | L2_Expr_9_letrec ((sexp # L2_CaseLambdaExpr) list) L2_Expr
 | L2_Expr_10_moi
 | L2_Expr_11_foreign sexp L2_Expr
 | L2_Expr_12_fcallable sexp L2_Expr
 | L2_Expr_13_profile sexp
 | L2_Expr_14_pariah;
 L2_CaseLambdaExpr =
   L2_CaseLambdaExpr_0_case_lambda sexp (L2_CaseLambdaClause list);
 L2_CaseLambdaClause =
   L2_CaseLambdaClause_0_clause (sexp list) sexp L2_Expr
End
Definition grammar_L2_def:
 grammar_L2 = (mkGrammar "CaseLambdaExpr" [("uvar", ["x"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("fixnum", ["interface"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Atom "le"), NONE); ((Atom "x"), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "call"); (Atom "info"); (Atom "e0"); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "set!"); (Atom "x"); (Atom "e")]), NONE); ((Lst [(Atom "letrec"); (Lst [(Lst [(Atom "x"); (Atom "le")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "moi")]), SOME (Str "moi")); ((Lst [(Atom "foreign"); (Atom "info"); (Atom "e")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "e")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L3_Expr =
   L3_Expr_0_let ((sexp # L3_Expr) list) L3_Expr
 | L3_Expr_1_le L3_CaseLambdaExpr
 | L3_Expr_2_x sexp
 | L3_Expr_3_pr sexp
 | L3_Expr_4_quote sexp
 | L3_Expr_5_call sexp L3_Expr (L3_Expr list)
 | L3_Expr_6_if L3_Expr L3_Expr L3_Expr
 | L3_Expr_7_seq L3_Expr L3_Expr
 | L3_Expr_8_set_bang sexp L3_Expr
 | L3_Expr_9_letrec ((sexp # L3_CaseLambdaExpr) list) L3_Expr
 | L3_Expr_10_foreign sexp L3_Expr
 | L3_Expr_11_fcallable sexp L3_Expr
 | L3_Expr_12_profile sexp
 | L3_Expr_13_pariah;
 L3_CaseLambdaExpr =
   L3_CaseLambdaExpr_0_case_lambda sexp (L3_CaseLambdaClause list);
 L3_CaseLambdaClause =
   L3_CaseLambdaClause_0_clause (sexp list) sexp L3_Expr
End
Definition grammar_L3_def:
 grammar_L3 = (mkGrammar "CaseLambdaExpr" [("uvar", ["x"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("fixnum", ["interface"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Atom "le"), NONE); ((Atom "x"), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "call"); (Atom "info"); (Atom "e0"); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "set!"); (Atom "x"); (Atom "e")]), NONE); ((Lst [(Atom "letrec"); (Lst [(Lst [(Atom "x"); (Atom "le")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "foreign"); (Atom "info"); (Atom "e")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "e")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L4_Expr =
   L4_Expr_0_let ((sexp # L4_Expr) list) L4_Expr
 | L4_Expr_1_le L4_CaseLambdaExpr
 | L4_Expr_2_x sexp
 | L4_Expr_3_pr sexp
 | L4_Expr_4_quote sexp
 | L4_Expr_5_call sexp L4_Expr (L4_Expr list)
 | L4_Expr_6_if L4_Expr L4_Expr L4_Expr
 | L4_Expr_7_seq L4_Expr L4_Expr
 | L4_Expr_8_letrec ((sexp # L4_CaseLambdaExpr) list) L4_Expr
 | L4_Expr_9_foreign sexp L4_Expr
 | L4_Expr_10_fcallable sexp L4_Expr
 | L4_Expr_11_profile sexp
 | L4_Expr_12_pariah;
 L4_CaseLambdaExpr =
   L4_CaseLambdaExpr_0_case_lambda sexp (L4_CaseLambdaClause list);
 L4_CaseLambdaClause =
   L4_CaseLambdaClause_0_clause (sexp list) sexp L4_Expr
End
Definition grammar_L4_def:
 grammar_L4 = (mkGrammar "CaseLambdaExpr" [("uvar", ["x"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("fixnum", ["interface"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Atom "le"), NONE); ((Atom "x"), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "call"); (Atom "info"); (Atom "e0"); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "letrec"); (Lst [(Lst [(Atom "x"); (Atom "le")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "foreign"); (Atom "info"); (Atom "e")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "e")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L4_5_Expr =
   L4_5_Expr_0_mvlet L4_5_Expr ((((sexp list) # sexp) # L4_5_Expr) list)
 | L4_5_Expr_1_mvcall sexp L4_5_Expr L4_5_Expr
 | L4_5_Expr_2_call sexp sexp L4_5_Expr (L4_5_Expr list)
 | L4_5_Expr_3_let ((sexp # L4_5_Expr) list) L4_5_Expr
 | L4_5_Expr_4_le L4_5_CaseLambdaExpr
 | L4_5_Expr_5_x sexp
 | L4_5_Expr_6_pr sexp
 | L4_5_Expr_7_quote sexp
 | L4_5_Expr_8_if L4_5_Expr L4_5_Expr L4_5_Expr
 | L4_5_Expr_9_seq L4_5_Expr L4_5_Expr
 | L4_5_Expr_10_letrec ((sexp # L4_5_CaseLambdaExpr) list) L4_5_Expr
 | L4_5_Expr_11_foreign sexp L4_5_Expr
 | L4_5_Expr_12_fcallable sexp L4_5_Expr
 | L4_5_Expr_13_profile sexp
 | L4_5_Expr_14_pariah;
 L4_5_CaseLambdaExpr =
   L4_5_CaseLambdaExpr_0_case_lambda sexp (L4_5_CaseLambdaClause list);
 L4_5_CaseLambdaClause =
   L4_5_CaseLambdaClause_0_clause (sexp list) sexp L4_5_Expr
End
Definition grammar_L4_5_def:
 grammar_L4_5 = (mkGrammar "CaseLambdaExpr" [("maybe-label", ["mdcl"], NONE); ("uvar", ["x"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("fixnum", ["interface"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e1"); (Atom "e2")]), SOME (Lst [(Atom "mvcall"); (Atom "e1"); (Atom "e2")])); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Atom "le"), NONE); ((Atom "x"), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "letrec"); (Lst [(Lst [(Atom "x"); (Atom "le")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "foreign"); (Atom "info"); (Atom "e")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "e")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L4_75_Expr =
   L4_75_Expr_0_fcallable sexp
 | L4_75_Expr_1_foreign_call sexp L4_75_Expr (L4_75_Expr list)
 | L4_75_Expr_2_label sexp L4_75_Expr
 | L4_75_Expr_3_mvlet L4_75_Expr ((((sexp list) # sexp) # L4_75_Expr) list)
 | L4_75_Expr_4_mvcall sexp L4_75_Expr L4_75_Expr
 | L4_75_Expr_5_call sexp sexp L4_75_Expr (L4_75_Expr list)
 | L4_75_Expr_6_let ((sexp # L4_75_Expr) list) L4_75_Expr
 | L4_75_Expr_7_le L4_75_CaseLambdaExpr
 | L4_75_Expr_8_x sexp
 | L4_75_Expr_9_pr sexp
 | L4_75_Expr_10_quote sexp
 | L4_75_Expr_11_if L4_75_Expr L4_75_Expr L4_75_Expr
 | L4_75_Expr_12_seq L4_75_Expr L4_75_Expr
 | L4_75_Expr_13_letrec ((sexp # L4_75_CaseLambdaExpr) list) L4_75_Expr
 | L4_75_Expr_14_profile sexp
 | L4_75_Expr_15_pariah;
 L4_75_CaseLambdaExpr =
   L4_75_CaseLambdaExpr_0_case_lambda sexp (L4_75_CaseLambdaClause list);
 L4_75_CaseLambdaClause =
   L4_75_CaseLambdaClause_0_clause (sexp list) sexp L4_75_Expr
End
Definition grammar_L4_75_def:
 grammar_L4_75 = (mkGrammar "CaseLambdaExpr" [("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("uvar", ["x"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("fixnum", ["interface"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "fcallable"); (Atom "info")]), NONE); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "e"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e1"); (Atom "e2")]), SOME (Lst [(Atom "mvcall"); (Atom "e1"); (Atom "e2")])); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Atom "le"), NONE); ((Atom "x"), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "letrec"); (Lst [(Lst [(Atom "x"); (Atom "le")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L4_875_Expr =
   L4_875_Expr_0_loop sexp (sexp list) L4_875_Expr
 | L4_875_Expr_1_fcallable sexp
 | L4_875_Expr_2_foreign_call sexp L4_875_Expr (L4_875_Expr list)
 | L4_875_Expr_3_label sexp L4_875_Expr
 | L4_875_Expr_4_mvlet L4_875_Expr ((((sexp list) # sexp) # L4_875_Expr) list)
 | L4_875_Expr_5_mvcall sexp L4_875_Expr L4_875_Expr
 | L4_875_Expr_6_call sexp sexp L4_875_Expr (L4_875_Expr list)
 | L4_875_Expr_7_let ((sexp # L4_875_Expr) list) L4_875_Expr
 | L4_875_Expr_8_le L4_875_CaseLambdaExpr
 | L4_875_Expr_9_x sexp
 | L4_875_Expr_10_pr sexp
 | L4_875_Expr_11_quote sexp
 | L4_875_Expr_12_if L4_875_Expr L4_875_Expr L4_875_Expr
 | L4_875_Expr_13_seq L4_875_Expr L4_875_Expr
 | L4_875_Expr_14_letrec ((sexp # L4_875_CaseLambdaExpr) list) L4_875_Expr
 | L4_875_Expr_15_profile sexp
 | L4_875_Expr_16_pariah;
 L4_875_CaseLambdaExpr =
   L4_875_CaseLambdaExpr_0_case_lambda sexp (L4_875_CaseLambdaClause list);
 L4_875_CaseLambdaClause =
   L4_875_CaseLambdaClause_0_clause (sexp list) sexp L4_875_Expr
End
Definition grammar_L4_875_def:
 grammar_L4_875 = (mkGrammar "CaseLambdaExpr" [("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("uvar", ["x"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("fixnum", ["interface"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "loop"); (Atom "x"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "body")]), SOME (Lst [(Atom "loop"); (Atom "x"); (Atom "body")])); ((Lst [(Atom "fcallable"); (Atom "info")]), NONE); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "e"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e1"); (Atom "e2")]), SOME (Lst [(Atom "mvcall"); (Atom "e1"); (Atom "e2")])); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Atom "le"), NONE); ((Atom "x"), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "letrec"); (Lst [(Lst [(Atom "x"); (Atom "le")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L4_9375_Expr =
   L4_9375_Expr_0_continuation_set sexp L4_9375_Expr L4_9375_Expr
 | L4_9375_Expr_1_continuation_get
 | L4_9375_Expr_2_attachment_consume sexp (L4_9375_Expr option)
 | L4_9375_Expr_3_attachment_get sexp (L4_9375_Expr option)
 | L4_9375_Expr_4_attachment_set sexp (L4_9375_Expr option)
 | L4_9375_Expr_5_loop sexp (sexp list) L4_9375_Expr
 | L4_9375_Expr_6_fcallable sexp
 | L4_9375_Expr_7_foreign_call sexp L4_9375_Expr (L4_9375_Expr list)
 | L4_9375_Expr_8_label sexp L4_9375_Expr
 | L4_9375_Expr_9_mvlet L4_9375_Expr ((((sexp list) # sexp) # L4_9375_Expr) list)
 | L4_9375_Expr_10_mvcall sexp L4_9375_Expr L4_9375_Expr
 | L4_9375_Expr_11_call sexp sexp L4_9375_Expr (L4_9375_Expr list)
 | L4_9375_Expr_12_let ((sexp # L4_9375_Expr) list) L4_9375_Expr
 | L4_9375_Expr_13_le L4_9375_CaseLambdaExpr
 | L4_9375_Expr_14_x sexp
 | L4_9375_Expr_15_pr sexp
 | L4_9375_Expr_16_quote sexp
 | L4_9375_Expr_17_if L4_9375_Expr L4_9375_Expr L4_9375_Expr
 | L4_9375_Expr_18_seq L4_9375_Expr L4_9375_Expr
 | L4_9375_Expr_19_letrec ((sexp # L4_9375_CaseLambdaExpr) list) L4_9375_Expr
 | L4_9375_Expr_20_profile sexp
 | L4_9375_Expr_21_pariah;
 L4_9375_CaseLambdaExpr =
   L4_9375_CaseLambdaExpr_0_case_lambda sexp (L4_9375_CaseLambdaClause list);
 L4_9375_CaseLambdaClause =
   L4_9375_CaseLambdaClause_0_clause (sexp list) sexp L4_9375_Expr
End
Definition grammar_L4_9375_def:
 grammar_L4_9375 = (mkGrammar "CaseLambdaExpr" [("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("uvar", ["x"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("fixnum", ["interface"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "continuation-get")]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "loop"); (Atom "x"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "body")]), SOME (Lst [(Atom "loop"); (Atom "x"); (Atom "body")])); ((Lst [(Atom "fcallable"); (Atom "info")]), NONE); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "e"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e1"); (Atom "e2")]), SOME (Lst [(Atom "mvcall"); (Atom "e1"); (Atom "e2")])); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Atom "le"), NONE); ((Atom "x"), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "letrec"); (Lst [(Lst [(Atom "x"); (Atom "le")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L5_Expr =
   L5_Expr_0_continuation_set sexp L5_Expr L5_Expr
 | L5_Expr_1_continuation_get
 | L5_Expr_2_attachment_consume sexp (L5_Expr option)
 | L5_Expr_3_attachment_get sexp (L5_Expr option)
 | L5_Expr_4_attachment_set sexp (L5_Expr option)
 | L5_Expr_5_loop sexp (sexp list) L5_Expr
 | L5_Expr_6_fcallable sexp
 | L5_Expr_7_foreign_call sexp L5_Expr (L5_Expr list)
 | L5_Expr_8_label sexp L5_Expr
 | L5_Expr_9_mvlet L5_Expr ((((sexp list) # sexp) # L5_Expr) list)
 | L5_Expr_10_mvcall sexp L5_Expr L5_Expr
 | L5_Expr_11_call sexp sexp L5_Expr (L5_Expr list)
 | L5_Expr_12_let ((sexp # L5_Expr) list) L5_Expr
 | L5_Expr_13_x sexp
 | L5_Expr_14_pr sexp
 | L5_Expr_15_quote sexp
 | L5_Expr_16_if L5_Expr L5_Expr L5_Expr
 | L5_Expr_17_seq L5_Expr L5_Expr
 | L5_Expr_18_letrec ((sexp # L5_CaseLambdaExpr) list) L5_Expr
 | L5_Expr_19_profile sexp
 | L5_Expr_20_pariah;
 L5_CaseLambdaExpr =
   L5_CaseLambdaExpr_0_case_lambda sexp (L5_CaseLambdaClause list);
 L5_CaseLambdaClause =
   L5_CaseLambdaClause_0_clause (sexp list) sexp L5_Expr
End
Definition grammar_L5_def:
 grammar_L5 = (mkGrammar "CaseLambdaExpr" [("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("uvar", ["x"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("fixnum", ["interface"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "continuation-get")]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "loop"); (Atom "x"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "body")]), SOME (Lst [(Atom "loop"); (Atom "x"); (Atom "body")])); ((Lst [(Atom "fcallable"); (Atom "info")]), NONE); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "e"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e1"); (Atom "e2")]), SOME (Lst [(Atom "mvcall"); (Atom "e1"); (Atom "e2")])); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Atom "x"), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "letrec"); (Lst [(Lst [(Atom "x"); (Atom "le")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L6_Expr =
   L6_Expr_0_closures (((sexp # (sexp list)) # L6_CaseLambdaExpr) list) L6_Expr
 | L6_Expr_1_continuation_set sexp L6_Expr L6_Expr
 | L6_Expr_2_continuation_get
 | L6_Expr_3_attachment_consume sexp (L6_Expr option)
 | L6_Expr_4_attachment_get sexp (L6_Expr option)
 | L6_Expr_5_attachment_set sexp (L6_Expr option)
 | L6_Expr_6_loop sexp (sexp list) L6_Expr
 | L6_Expr_7_fcallable sexp
 | L6_Expr_8_foreign_call sexp L6_Expr (L6_Expr list)
 | L6_Expr_9_label sexp L6_Expr
 | L6_Expr_10_mvlet L6_Expr ((((sexp list) # sexp) # L6_Expr) list)
 | L6_Expr_11_mvcall sexp L6_Expr L6_Expr
 | L6_Expr_12_call sexp sexp L6_Expr (L6_Expr list)
 | L6_Expr_13_let ((sexp # L6_Expr) list) L6_Expr
 | L6_Expr_14_x sexp
 | L6_Expr_15_pr sexp
 | L6_Expr_16_quote sexp
 | L6_Expr_17_if L6_Expr L6_Expr L6_Expr
 | L6_Expr_18_seq L6_Expr L6_Expr
 | L6_Expr_19_profile sexp
 | L6_Expr_20_pariah;
 L6_CaseLambdaExpr =
   L6_CaseLambdaExpr_0_case_lambda sexp (L6_CaseLambdaClause list);
 L6_CaseLambdaClause =
   L6_CaseLambdaClause_0_clause (sexp list) sexp sexp L6_Expr
End
Definition grammar_L6_def:
 grammar_L6 = (mkGrammar "CaseLambdaExpr" [("maybe-var", ["mcp"], NONE); ("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("uvar", ["x"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("fixnum", ["interface"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "closures"); (Lst [(Lst [(Atom "x*"); (Lst [(Atom "x**"); (Atom "...")]); (Atom "le*")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "continuation-get")]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "loop"); (Atom "x"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "body")]), SOME (Lst [(Atom "loop"); (Atom "x"); (Atom "body")])); ((Lst [(Atom "fcallable"); (Atom "info")]), NONE); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "e"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e1"); (Atom "e2")]), SOME (Lst [(Atom "mvcall"); (Atom "e1"); (Atom "e2")])); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Atom "x"), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "mcp"); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L7_Expr =
   L7_Expr_0_unboxed_fp L7_Expr
 | L7_Expr_1_goto sexp
 | L7_Expr_2_values sexp (L7_Expr list)
 | L7_Expr_3_set_bang L7_Lvalue L7_Expr
 | L7_Expr_4_raw L7_Expr
 | L7_Expr_5_call sexp sexp (L7_Expr option) (L7_Expr list)
 | L7_Expr_6_inline sexp sexp (L7_Expr list)
 | L7_Expr_7_immediate sexp
 | L7_Expr_8_label_ref sexp sexp
 | L7_Expr_9_literal sexp
 | L7_Expr_10_alloc sexp L7_Expr
 | L7_Expr_11_lvalue L7_Lvalue
 | L7_Expr_12_continuation_set sexp L7_Expr L7_Expr
 | L7_Expr_13_continuation_get
 | L7_Expr_14_attachment_consume sexp (L7_Expr option)
 | L7_Expr_15_attachment_get sexp (L7_Expr option)
 | L7_Expr_16_attachment_set sexp (L7_Expr option)
 | L7_Expr_17_loop sexp (sexp list) L7_Expr
 | L7_Expr_18_foreign_call sexp L7_Expr (L7_Expr list)
 | L7_Expr_19_label sexp L7_Expr
 | L7_Expr_20_mvlet L7_Expr ((((sexp list) # sexp) # L7_Expr) list)
 | L7_Expr_21_mvcall sexp L7_Expr L7_Expr
 | L7_Expr_22_let ((sexp # L7_Expr) list) L7_Expr
 | L7_Expr_23_pr sexp
 | L7_Expr_24_quote sexp
 | L7_Expr_25_if L7_Expr L7_Expr L7_Expr
 | L7_Expr_26_seq L7_Expr L7_Expr
 | L7_Expr_27_profile sexp
 | L7_Expr_28_pariah;
 L7_CaseLambdaExpr =
   L7_CaseLambdaExpr_0_fcallable sexp sexp
 | L7_CaseLambdaExpr_1_case_lambda sexp (L7_CaseLambdaClause list);
 L7_CaseLambdaClause =
   L7_CaseLambdaClause_0_clause (sexp list) sexp sexp L7_Expr;
 L7_Lvalue =
   L7_Lvalue_0_x sexp
 | L7_Lvalue_1_mref L7_Expr L7_Expr sexp sexp;
 L7_Program =
   L7_Program_0_labels ((sexp # L7_CaseLambdaExpr) list) sexp
End
Definition grammar_L7_def:
 grammar_L7 = (mkGrammar "Program" [("immediate", ["imm"], NONE); ("mref-type", ["type"], NONE); ("fixnum", ["interface"; "offset"], NONE); ("primitive", ["prim"], NONE); ("var", ["x"], NONE); ("maybe-var", ["mcp"], NONE); ("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("datum", ["d"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE); ("primref", ["pr"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "unboxed-fp"); (Atom "e")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "values"); (Atom "info"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "e")]), NONE); ((Lst [(Atom "raw"); (Atom "e")]), NONE); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "e0")]); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "e*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "e*"); (Atom "...")])); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "e")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "e")])); ((Atom "lvalue"), NONE); ((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "continuation-get")]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "loop"); (Atom "x"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "body")]), SOME (Lst [(Atom "loop"); (Atom "x"); (Atom "body")])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "e"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e1"); (Atom "e2")]), SOME (Lst [(Atom "mvcall"); (Atom "e1"); (Atom "e2")])); ((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Atom "pr"), NONE); ((Lst [(Atom "quote"); (Atom "d")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]), SOME (Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")])); ((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "mcp"); (Atom "interface"); (Atom "body")]), NONE)]); ("Lvalue", ["lvalue"], [((Atom "x"), NONE); ((Lst [(Atom "mref"); (Atom "e1"); (Atom "e2"); (Atom "imm"); (Atom "type")]), NONE)]); ("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))])])
End
Datatype:
 L9_Expr =
   L9_Expr_0_goto sexp
 | L9_Expr_1_values sexp (L9_Expr list)
 | L9_Expr_2_set_bang L9_Lvalue L9_Expr
 | L9_Expr_3_raw L9_Expr
 | L9_Expr_4_call sexp sexp (L9_Expr option) (L9_Expr list)
 | L9_Expr_5_inline sexp sexp (L9_Expr list)
 | L9_Expr_6_immediate sexp
 | L9_Expr_7_label_ref sexp sexp
 | L9_Expr_8_literal sexp
 | L9_Expr_9_alloc sexp L9_Expr
 | L9_Expr_10_lvalue L9_Lvalue
 | L9_Expr_11_continuation_set sexp L9_Expr L9_Expr
 | L9_Expr_12_continuation_get
 | L9_Expr_13_attachment_consume sexp (L9_Expr option)
 | L9_Expr_14_attachment_get sexp (L9_Expr option)
 | L9_Expr_15_attachment_set sexp (L9_Expr option)
 | L9_Expr_16_loop sexp (sexp list) L9_Expr
 | L9_Expr_17_foreign_call sexp L9_Expr (L9_Expr list)
 | L9_Expr_18_label sexp L9_Expr
 | L9_Expr_19_mvlet L9_Expr ((((sexp list) # sexp) # L9_Expr) list)
 | L9_Expr_20_mvcall sexp L9_Expr L9_Expr
 | L9_Expr_21_let ((sexp # L9_Expr) list) L9_Expr
 | L9_Expr_22_if L9_Expr L9_Expr L9_Expr
 | L9_Expr_23_seq L9_Expr L9_Expr
 | L9_Expr_24_profile sexp
 | L9_Expr_25_pariah;
 L9_CaseLambdaExpr =
   L9_CaseLambdaExpr_0_hand_coded sexp
 | L9_CaseLambdaExpr_1_fcallable sexp sexp
 | L9_CaseLambdaExpr_2_case_lambda sexp (L9_CaseLambdaClause list);
 L9_CaseLambdaClause =
   L9_CaseLambdaClause_0_clause (sexp list) sexp sexp L9_Expr;
 L9_Lvalue =
   L9_Lvalue_0_x sexp
 | L9_Lvalue_1_mref L9_Expr L9_Expr sexp sexp;
 L9_Program =
   L9_Program_0_labels ((sexp # L9_CaseLambdaExpr) list) sexp
End
Definition grammar_L9_def:
 grammar_L9 = (mkGrammar "Program" [("symbol", ["sym"], NONE); ("immediate", ["imm"], NONE); ("mref-type", ["type"], NONE); ("fixnum", ["interface"; "offset"], NONE); ("primitive", ["prim"], NONE); ("var", ["x"], NONE); ("maybe-var", ["mcp"], NONE); ("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "values"); (Atom "info"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "e")]), NONE); ((Lst [(Atom "raw"); (Atom "e")]), NONE); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "e0")]); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "e*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "e*"); (Atom "...")])); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "e")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "e")])); ((Atom "lvalue"), NONE); ((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "continuation-get")]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "loop"); (Atom "x"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "body")]), SOME (Lst [(Atom "loop"); (Atom "x"); (Atom "body")])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "e"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e1"); (Atom "e2")]), SOME (Lst [(Atom "mvcall"); (Atom "e1"); (Atom "e2")])); ((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "hand-coded"); (Atom "sym")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]), SOME (Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")])); ((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "mcp"); (Atom "interface"); (Atom "body")]), NONE)]); ("Lvalue", ["lvalue"], [((Atom "x"), NONE); ((Lst [(Atom "mref"); (Atom "e1"); (Atom "e2"); (Atom "imm"); (Atom "type")]), NONE)]); ("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))])])
End
Datatype:
 L9_5_Expr =
   L9_5_Expr_0_overflow_check L9_5_Expr
 | L9_5_Expr_1_trap_check sexp L9_5_Expr
 | L9_5_Expr_2_goto sexp
 | L9_5_Expr_3_values sexp (L9_5_Expr list)
 | L9_5_Expr_4_set_bang L9_5_Lvalue L9_5_Expr
 | L9_5_Expr_5_raw L9_5_Expr
 | L9_5_Expr_6_call sexp sexp (L9_5_Expr option) (L9_5_Expr list)
 | L9_5_Expr_7_inline sexp sexp (L9_5_Expr list)
 | L9_5_Expr_8_immediate sexp
 | L9_5_Expr_9_label_ref sexp sexp
 | L9_5_Expr_10_literal sexp
 | L9_5_Expr_11_alloc sexp L9_5_Expr
 | L9_5_Expr_12_lvalue L9_5_Lvalue
 | L9_5_Expr_13_continuation_set sexp L9_5_Expr L9_5_Expr
 | L9_5_Expr_14_continuation_get
 | L9_5_Expr_15_attachment_consume sexp (L9_5_Expr option)
 | L9_5_Expr_16_attachment_get sexp (L9_5_Expr option)
 | L9_5_Expr_17_attachment_set sexp (L9_5_Expr option)
 | L9_5_Expr_18_loop sexp (sexp list) L9_5_Expr
 | L9_5_Expr_19_foreign_call sexp L9_5_Expr (L9_5_Expr list)
 | L9_5_Expr_20_label sexp L9_5_Expr
 | L9_5_Expr_21_mvlet L9_5_Expr ((((sexp list) # sexp) # L9_5_Expr) list)
 | L9_5_Expr_22_mvcall sexp L9_5_Expr L9_5_Expr
 | L9_5_Expr_23_let ((sexp # L9_5_Expr) list) L9_5_Expr
 | L9_5_Expr_24_if L9_5_Expr L9_5_Expr L9_5_Expr
 | L9_5_Expr_25_seq L9_5_Expr L9_5_Expr
 | L9_5_Expr_26_profile sexp
 | L9_5_Expr_27_pariah;
 L9_5_CaseLambdaExpr =
   L9_5_CaseLambdaExpr_0_hand_coded sexp
 | L9_5_CaseLambdaExpr_1_fcallable sexp sexp
 | L9_5_CaseLambdaExpr_2_case_lambda sexp (L9_5_CaseLambdaClause list);
 L9_5_CaseLambdaClause =
   L9_5_CaseLambdaClause_0_clause (sexp list) sexp sexp L9_5_Expr;
 L9_5_Lvalue =
   L9_5_Lvalue_0_x sexp
 | L9_5_Lvalue_1_mref L9_5_Expr L9_5_Expr sexp sexp;
 L9_5_Program =
   L9_5_Program_0_labels ((sexp # L9_5_CaseLambdaExpr) list) sexp
End
Definition grammar_L9_5_def:
 grammar_L9_5 = (mkGrammar "Program" [("boolean", ["ioc"], NONE); ("symbol", ["sym"], NONE); ("immediate", ["imm"], NONE); ("mref-type", ["type"], NONE); ("fixnum", ["interface"; "offset"], NONE); ("primitive", ["prim"], NONE); ("var", ["x"], NONE); ("maybe-var", ["mcp"], NONE); ("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "overflow-check"); (Atom "e")]), NONE); ((Lst [(Atom "trap-check"); (Atom "ioc"); (Atom "e")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "values"); (Atom "info"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "e")]), NONE); ((Lst [(Atom "raw"); (Atom "e")]), NONE); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "e0")]); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "e*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "e*"); (Atom "...")])); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "e")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "e")])); ((Atom "lvalue"), NONE); ((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "continuation-get")]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "loop"); (Atom "x"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "body")]), SOME (Lst [(Atom "loop"); (Atom "x"); (Atom "body")])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "e"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e1"); (Atom "e2")]), SOME (Lst [(Atom "mvcall"); (Atom "e1"); (Atom "e2")])); ((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "hand-coded"); (Atom "sym")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]), SOME (Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")])); ((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "mcp"); (Atom "interface"); (Atom "body")]), NONE)]); ("Lvalue", ["lvalue"], [((Atom "x"), NONE); ((Lst [(Atom "mref"); (Atom "e1"); (Atom "e2"); (Atom "imm"); (Atom "type")]), NONE)]); ("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))])])
End
Datatype:
 L9_75_Expr =
   L9_75_Expr_0_overflow_check L9_75_Expr
 | L9_75_Expr_1_trap_check sexp L9_75_Expr
 | L9_75_Expr_2_goto sexp
 | L9_75_Expr_3_values sexp (L9_75_Expr list)
 | L9_75_Expr_4_set_bang L9_75_Lvalue L9_75_Expr
 | L9_75_Expr_5_raw L9_75_Expr
 | L9_75_Expr_6_call sexp sexp (L9_75_Expr option) (L9_75_Expr list)
 | L9_75_Expr_7_inline sexp sexp (L9_75_Expr list)
 | L9_75_Expr_8_immediate sexp
 | L9_75_Expr_9_label_ref sexp sexp
 | L9_75_Expr_10_literal sexp
 | L9_75_Expr_11_alloc sexp L9_75_Expr
 | L9_75_Expr_12_lvalue L9_75_Lvalue
 | L9_75_Expr_13_continuation_set sexp L9_75_Expr L9_75_Expr
 | L9_75_Expr_14_continuation_get
 | L9_75_Expr_15_attachment_consume sexp (L9_75_Expr option)
 | L9_75_Expr_16_attachment_get sexp (L9_75_Expr option)
 | L9_75_Expr_17_attachment_set sexp (L9_75_Expr option)
 | L9_75_Expr_18_foreign_call sexp L9_75_Expr (L9_75_Expr list)
 | L9_75_Expr_19_label sexp L9_75_Expr
 | L9_75_Expr_20_mvlet L9_75_Expr ((((sexp list) # sexp) # L9_75_Expr) list)
 | L9_75_Expr_21_mvcall sexp L9_75_Expr L9_75_Expr
 | L9_75_Expr_22_let ((sexp # L9_75_Expr) list) L9_75_Expr
 | L9_75_Expr_23_if L9_75_Expr L9_75_Expr L9_75_Expr
 | L9_75_Expr_24_seq L9_75_Expr L9_75_Expr
 | L9_75_Expr_25_profile sexp
 | L9_75_Expr_26_pariah;
 L9_75_CaseLambdaExpr =
   L9_75_CaseLambdaExpr_0_hand_coded sexp
 | L9_75_CaseLambdaExpr_1_fcallable sexp sexp
 | L9_75_CaseLambdaExpr_2_case_lambda sexp (L9_75_CaseLambdaClause list);
 L9_75_CaseLambdaClause =
   L9_75_CaseLambdaClause_0_clause (sexp list) sexp sexp L9_75_Expr;
 L9_75_Lvalue =
   L9_75_Lvalue_0_x sexp
 | L9_75_Lvalue_1_mref L9_75_Expr L9_75_Expr sexp sexp;
 L9_75_Program =
   L9_75_Program_0_labels ((sexp # L9_75_CaseLambdaExpr) list) sexp
End
Definition grammar_L9_75_def:
 grammar_L9_75 = (mkGrammar "Program" [("boolean", ["ioc"], NONE); ("symbol", ["sym"], NONE); ("immediate", ["imm"], NONE); ("mref-type", ["type"], NONE); ("fixnum", ["interface"; "offset"], NONE); ("primitive", ["prim"], NONE); ("var", ["x"], NONE); ("maybe-var", ["mcp"], NONE); ("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "overflow-check"); (Atom "e")]), NONE); ((Lst [(Atom "trap-check"); (Atom "ioc"); (Atom "e")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "values"); (Atom "info"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "e")]), NONE); ((Lst [(Atom "raw"); (Atom "e")]), NONE); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "e0")]); (Atom "e1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "e0"); (Atom "e1"); (Atom "...")])); ((Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "e*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "e*"); (Atom "...")])); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "e")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "e")])); ((Atom "lvalue"), NONE); ((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "continuation-get")]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "e"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e1"); (Atom "e2")]), SOME (Lst [(Atom "mvcall"); (Atom "e1"); (Atom "e2")])); ((Lst [(Atom "let"); (Lst [(Lst [(Atom "x"); (Atom "e")]); (Atom "...")]); (Atom "body")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "hand-coded"); (Atom "sym")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]), SOME (Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")])); ((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "mcp"); (Atom "interface"); (Atom "body")]), NONE)]); ("Lvalue", ["lvalue"], [((Atom "x"), NONE); ((Lst [(Atom "mref"); (Atom "e1"); (Atom "e2"); (Atom "imm"); (Atom "type")]), NONE)]); ("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))])])
End
Datatype:
 L10_Expr =
   L10_Expr_0_set_bang L10_Lvalue L10_Rhs
 | L10_Expr_1_values sexp (L10_Triv list)
 | L10_Expr_2_rhs L10_Rhs
 | L10_Expr_3_overflow_check L10_Expr
 | L10_Expr_4_trap_check sexp L10_Expr
 | L10_Expr_5_goto sexp
 | L10_Expr_6_continuation_set sexp L10_Expr L10_Expr
 | L10_Expr_7_attachment_set sexp (L10_Expr option)
 | L10_Expr_8_label sexp L10_Expr
 | L10_Expr_9_mvlet L10_Expr ((((sexp list) # sexp) # L10_Expr) list)
 | L10_Expr_10_if L10_Expr L10_Expr L10_Expr
 | L10_Expr_11_seq L10_Expr L10_Expr
 | L10_Expr_12_profile sexp
 | L10_Expr_13_pariah;
 L10_CaseLambdaExpr =
   L10_CaseLambdaExpr_0_hand_coded sexp
 | L10_CaseLambdaExpr_1_fcallable sexp sexp
 | L10_CaseLambdaExpr_2_case_lambda sexp (L10_CaseLambdaClause list);
 L10_Lvalue =
   L10_Lvalue_0_mref sexp sexp sexp sexp
 | L10_Lvalue_1_x sexp;
 L10_Program =
   L10_Program_0_labels ((sexp # L10_CaseLambdaExpr) list) sexp;
 L10_Rhs =
   L10_Rhs_0_t L10_Triv
 | L10_Rhs_1_call sexp sexp (L10_Triv option) (L10_Triv list)
 | L10_Rhs_2_alloc sexp L10_Triv
 | L10_Rhs_3_inline sexp sexp (L10_Triv list)
 | L10_Rhs_4_mvcall sexp L10_Expr L10_Triv
 | L10_Rhs_5_foreign_call sexp L10_Triv (L10_Triv list)
 | L10_Rhs_6_attachment_get sexp (L10_Triv option)
 | L10_Rhs_7_attachment_consume sexp (L10_Triv option)
 | L10_Rhs_8_continuation_get;
 L10_Triv =
   L10_Triv_0_lvalue L10_Lvalue
 | L10_Triv_1_literal sexp
 | L10_Triv_2_immediate sexp
 | L10_Triv_3_label_ref sexp sexp;
 L10_CaseLambdaClause =
   L10_CaseLambdaClause_0_clause (sexp list) (sexp list) sexp sexp L10_Expr
End
Definition grammar_L10_def:
 grammar_L10 = (mkGrammar "Program" [("uvar", ["local"], NONE); ("boolean", ["ioc"], NONE); ("symbol", ["sym"], NONE); ("immediate", ["imm"], NONE); ("mref-type", ["type"], NONE); ("fixnum", ["interface"; "offset"], NONE); ("primitive", ["prim"], NONE); ("var", ["x"], NONE); ("maybe-var", ["mcp"], NONE); ("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "values"); (Atom "info"); (Atom "t*"); (Atom "...")]), NONE); ((Atom "rhs"), NONE); ((Lst [(Atom "overflow-check"); (Atom "e")]), NONE); ((Lst [(Atom "trap-check"); (Atom "ioc"); (Atom "e")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "mvlet"); (Atom "e"); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "body*")]); (Atom "...")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "hand-coded"); (Atom "sym")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]), SOME (Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")])); ((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("Lvalue", ["lvalue"], [((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE); ((Atom "x"), NONE)]); ("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("Rhs", ["rhs"], [((Atom "t"), NONE); ((Lst [(Atom "call"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "...")]), SOME (Lst [(Atom "call"); (Atom "mdcl"); (Atom "t0"); (Atom "t1"); (Atom "...")])); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "t")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "t")])); ((Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "e"); (Atom "t")]), SOME (Lst [(Atom "mvcall"); (Atom "e"); (Atom "t")])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "t"); (Atom "t*"); (Atom "...")]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "continuation-get")]), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Lst [(Atom "quote"); (Atom "imm")])); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Lst [(Atom "local*"); (Atom "...")]); (Atom "mcp"); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L10_5_Expr =
   L10_5_Expr_0_mlabel L10_5_Expr ((sexp # L10_5_Expr) list)
 | L10_5_Expr_1_mvset sexp ((sexp # (L10_5_Triv option)) # (L10_5_Triv list)) (L10_5_Triv list) ((((sexp list) # sexp) # sexp) list)
 | L10_5_Expr_2_set_bang L10_5_Lvalue L10_5_Rhs
 | L10_5_Expr_3_values sexp (L10_5_Triv list)
 | L10_5_Expr_4_rhs L10_5_Rhs
 | L10_5_Expr_5_overflow_check L10_5_Expr
 | L10_5_Expr_6_trap_check sexp L10_5_Expr
 | L10_5_Expr_7_goto sexp
 | L10_5_Expr_8_continuation_set sexp L10_5_Expr L10_5_Expr
 | L10_5_Expr_9_attachment_set sexp (L10_5_Expr option)
 | L10_5_Expr_10_label sexp L10_5_Expr
 | L10_5_Expr_11_if L10_5_Expr L10_5_Expr L10_5_Expr
 | L10_5_Expr_12_seq L10_5_Expr L10_5_Expr
 | L10_5_Expr_13_profile sexp
 | L10_5_Expr_14_pariah;
 L10_5_CaseLambdaExpr =
   L10_5_CaseLambdaExpr_0_hand_coded sexp
 | L10_5_CaseLambdaExpr_1_fcallable sexp sexp
 | L10_5_CaseLambdaExpr_2_case_lambda sexp (L10_5_CaseLambdaClause list);
 L10_5_Lvalue =
   L10_5_Lvalue_0_mref sexp sexp sexp sexp
 | L10_5_Lvalue_1_x sexp;
 L10_5_Program =
   L10_5_Program_0_labels ((sexp # L10_5_CaseLambdaExpr) list) sexp;
 L10_5_Rhs =
   L10_5_Rhs_0_mvcall sexp sexp (L10_5_Triv option) (L10_5_Triv list) (L10_5_Triv list)
 | L10_5_Rhs_1_t L10_5_Triv
 | L10_5_Rhs_2_alloc sexp L10_5_Triv
 | L10_5_Rhs_3_inline sexp sexp (L10_5_Triv list)
 | L10_5_Rhs_4_foreign_call sexp L10_5_Triv (L10_5_Triv list)
 | L10_5_Rhs_5_attachment_get sexp (L10_5_Triv option)
 | L10_5_Rhs_6_attachment_consume sexp (L10_5_Triv option)
 | L10_5_Rhs_7_continuation_get;
 L10_5_Triv =
   L10_5_Triv_0_lvalue L10_5_Lvalue
 | L10_5_Triv_1_literal sexp
 | L10_5_Triv_2_immediate sexp
 | L10_5_Triv_3_label_ref sexp sexp;
 L10_5_CaseLambdaClause =
   L10_5_CaseLambdaClause_0_clause (sexp list) (sexp list) sexp sexp L10_5_Expr
End
Definition grammar_L10_5_def:
 grammar_L10_5 = (mkGrammar "Program" [("uvar", ["local"], NONE); ("boolean", ["ioc"], NONE); ("symbol", ["sym"], NONE); ("immediate", ["imm"], NONE); ("mref-type", ["type"], NONE); ("fixnum", ["interface"; "offset"], NONE); ("primitive", ["prim"], NONE); ("var", ["x"], NONE); ("maybe-var", ["mcp"], NONE); ("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE)] [("Expr", ["e"; "body"], [((Lst [(Atom "mlabel"); (Atom "e"); (Lst [(Atom "l*"); (Atom "e*")]); (Atom "...")]), NONE); ((Lst [(Atom "mvset"); (Atom "info"); (Lst [(Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "...")]); (Lst [(Atom "t*"); (Atom "...")]); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "l*")]); (Atom "...")]), SOME (Lst [(Atom "mvset"); (Lst [(Atom "mdcl"); (Atom "t0"); (Atom "t1"); (Atom "...")]); (Lst [(Atom "t*"); (Atom "...")]); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "l*")]); (Atom "...")])); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "values"); (Atom "info"); (Atom "t*"); (Atom "...")]), NONE); ((Atom "rhs"), NONE); ((Lst [(Atom "overflow-check"); (Atom "e")]), NONE); ((Lst [(Atom "trap-check"); (Atom "ioc"); (Atom "e")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "e")])]), NONE); ((Lst [(Atom "label"); (Atom "l"); (Atom "body")]), NONE); ((Lst [(Atom "if"); (Atom "e0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "pariah")]), NONE)]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "hand-coded"); (Atom "sym")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]), SOME (Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")])); ((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("Lvalue", ["lvalue"], [((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE); ((Atom "x"), NONE)]); ("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("Rhs", ["rhs"], [((Lst [(Atom "mvcall"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])]), SOME (Lst [(Atom "mvcall"); (Atom "mdcl"); (Atom "t0"); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])])); ((Atom "t"), NONE); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "t")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "t")])); ((Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "t"); (Atom "t*"); (Atom "...")]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "continuation-get")]), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Lst [(Atom "quote"); (Atom "imm")])); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Lst [(Atom "local*"); (Atom "...")]); (Atom "mcp"); (Atom "interface"); (Atom "body")]), NONE)])])
End
Datatype:
 L11_CaseLambdaExpr =
   L11_CaseLambdaExpr_0_hand_coded sexp
 | L11_CaseLambdaExpr_1_fcallable sexp sexp
 | L11_CaseLambdaExpr_2_case_lambda sexp (L11_CaseLambdaClause list);
 L11_Lvalue =
   L11_Lvalue_0_mref sexp sexp sexp sexp
 | L11_Lvalue_1_x sexp;
 L11_Program =
   L11_Program_0_labels ((sexp # L11_CaseLambdaExpr) list) sexp;
 L11_Rhs =
   L11_Rhs_0_inline sexp sexp (L11_Triv list)
 | L11_Rhs_1_mvcall sexp sexp (L11_Triv option) (L11_Triv list) (L11_Triv list)
 | L11_Rhs_2_t L11_Triv
 | L11_Rhs_3_alloc sexp L11_Triv
 | L11_Rhs_4_foreign_call sexp L11_Triv (L11_Triv list)
 | L11_Rhs_5_attachment_get sexp (L11_Triv option)
 | L11_Rhs_6_attachment_consume sexp (L11_Triv option)
 | L11_Rhs_7_continuation_get;
 L11_Triv =
   L11_Triv_0_lvalue L11_Lvalue
 | L11_Triv_1_literal sexp
 | L11_Triv_2_immediate sexp
 | L11_Triv_3_label_ref sexp sexp;
 L11_Effect =
   L11_Effect_0_nop
 | L11_Effect_1_label sexp
 | L11_Effect_2_goto sexp
 | L11_Effect_3_pariah
 | L11_Effect_4_trap_check sexp
 | L11_Effect_5_overflow_check
 | L11_Effect_6_profile sexp
 | L11_Effect_7_set_bang L11_Lvalue L11_Rhs
 | L11_Effect_8_inline sexp sexp (L11_Triv list)
 | L11_Effect_9_if L11_Pred L11_Effect L11_Effect
 | L11_Effect_10_seq L11_Effect L11_Effect
 | L11_Effect_11_mvset sexp ((sexp # (L11_Triv option)) # (L11_Triv list)) (L11_Triv list) ((((sexp list) # sexp) # sexp) list)
 | L11_Effect_12_mvcall sexp sexp (L11_Triv option) (L11_Triv list) (L11_Triv list)
 | L11_Effect_13_foreign_call sexp L11_Triv (L11_Triv list)
 | L11_Effect_14_attachment_set sexp (L11_Triv option)
 | L11_Effect_15_continuation_set sexp L11_Triv L11_Triv
 | L11_Effect_16_tail L11_Tail;
 L11_Pred =
   L11_Pred_0_true
 | L11_Pred_1_false
 | L11_Pred_2_inline sexp sexp (L11_Triv list)
 | L11_Pred_3_if L11_Pred L11_Pred L11_Pred
 | L11_Pred_4_seq L11_Effect L11_Pred
 | L11_Pred_5_goto sexp
 | L11_Pred_6_mlabel L11_Pred ((sexp # L11_Pred) list);
 L11_Tail =
   L11_Tail_0_rhs L11_Rhs
 | L11_Tail_1_if L11_Pred L11_Tail L11_Tail
 | L11_Tail_2_seq L11_Effect L11_Tail
 | L11_Tail_3_values sexp (L11_Triv list)
 | L11_Tail_4_goto sexp;
 L11_CaseLambdaClause =
   L11_CaseLambdaClause_0_clause (sexp list) (sexp list) sexp sexp L11_Tail
End
Definition grammar_L11_def:
 grammar_L11 = (mkGrammar "Program" [("effect-primitive", ["effect-prim"], NONE); ("pred-primitive", ["pred-prim"], NONE); ("value-primitive", ["value-prim"], NONE); ("uvar", ["local"], NONE); ("boolean", ["ioc"], NONE); ("symbol", ["sym"], NONE); ("immediate", ["imm"], NONE); ("mref-type", ["type"], NONE); ("fixnum", ["interface"; "offset"], NONE); ("var", ["x"], NONE); ("maybe-var", ["mcp"], NONE); ("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("label", ["l"], NONE); ("maybe-label", ["mdcl"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE)] [("CaseLambdaExpr", ["le"], [((Lst [(Atom "hand-coded"); (Atom "sym")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]), SOME (Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")])); ((Lst [(Atom "case-lambda"); (Atom "info"); (Atom "cl"); (Atom "...")]), SOME (Lst [(Atom "case-lambda"); (Atom "cl"); (Atom "...")]))]); ("Lvalue", ["lvalue"], [((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE); ((Atom "x"), NONE)]); ("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("Rhs", ["rhs"], [((Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])]), SOME (Lst [(Atom "mvcall"); (Atom "mdcl"); (Atom "t0"); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])])); ((Atom "t"), NONE); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "t")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "t")])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "t"); (Atom "t*"); (Atom "...")]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "continuation-get")]), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Lst [(Atom "quote"); (Atom "imm")])); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Effect", ["e"; "ebody"], [((Lst [(Atom "nop")]), NONE); ((Lst [(Atom "label"); (Atom "l")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "pariah")]), NONE); ((Lst [(Atom "trap-check"); (Atom "ioc")]), NONE); ((Lst [(Atom "overflow-check")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "if"); (Atom "p0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "mvset"); (Atom "info"); (Lst [(Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "...")]); (Lst [(Atom "t*"); (Atom "...")]); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "l*")]); (Atom "...")]), SOME (Lst [(Atom "mvset"); (Lst [(Atom "mdcl"); (Atom "t0"); (Atom "t1"); (Atom "...")]); (Lst [(Atom "t*"); (Atom "...")]); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "interface*"); (Atom "l*")]); (Atom "...")])); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])]), SOME (Lst [(Atom "mvcall"); (Atom "mdcl"); (Atom "t0"); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "t"); (Atom "t*"); (Atom "...")]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "t1"); (Atom "t2")]), NONE); ((Lst [(Atom "tail"); (Atom "tl")]), NONE)]); ("Pred", ["p"; "pbody"], [((Lst [(Atom "true")]), SOME (Atom "#t")); ((Lst [(Atom "false")]), SOME (Atom "#f")); ((Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "if"); (Atom "p0"); (Atom "p1"); (Atom "p2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "p1")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "mlabel"); (Atom "p"); (Lst [(Atom "l*"); (Atom "p*")]); (Atom "...")]), NONE)]); ("Tail", ["tl"; "tlbody"], [((Atom "rhs"), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "tl1"); (Atom "tl2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "tl1")]), NONE); ((Lst [(Atom "values"); (Atom "info"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "values"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "goto"); (Atom "l")]), NONE)]); ("CaseLambdaClause", ["cl"], [((Lst [(Atom "clause"); (Lst [(Atom "x*"); (Atom "...")]); (Lst [(Atom "local*"); (Atom "...")]); (Atom "mcp"); (Atom "interface"); (Atom "tlbody")]), NONE)])])
End
Datatype:
 L12_CaseLambdaExpr =
   L12_CaseLambdaExpr_0_lambda sexp (sexp list) L12_Tail
 | L12_CaseLambdaExpr_1_hand_coded sexp
 | L12_CaseLambdaExpr_2_fcallable sexp sexp;
 L12_Lvalue =
   L12_Lvalue_0_mref sexp sexp sexp sexp
 | L12_Lvalue_1_x sexp;
 L12_Program =
   L12_Program_0_labels ((sexp # L12_CaseLambdaExpr) list) sexp;
 L12_Rhs =
   L12_Rhs_0_inline sexp sexp (L12_Triv list)
 | L12_Rhs_1_mvcall sexp sexp (L12_Triv option) (L12_Triv list) (L12_Triv list)
 | L12_Rhs_2_t L12_Triv
 | L12_Rhs_3_alloc sexp L12_Triv
 | L12_Rhs_4_foreign_call sexp L12_Triv (L12_Triv list)
 | L12_Rhs_5_attachment_get sexp (L12_Triv option)
 | L12_Rhs_6_attachment_consume sexp (L12_Triv option)
 | L12_Rhs_7_continuation_get;
 L12_Triv =
   L12_Triv_0_lvalue L12_Lvalue
 | L12_Triv_1_literal sexp
 | L12_Triv_2_immediate sexp
 | L12_Triv_3_label_ref sexp sexp;
 L12_Effect =
   L12_Effect_0_mverror_point
 | L12_Effect_1_mventry_point (sexp list) sexp
 | L12_Effect_2_mvset sexp ((sexp # (L12_Triv option)) # (L12_Triv list)) (L12_Triv list) ((sexp list) list) L12_Effect
 | L12_Effect_3_do_rest sexp
 | L12_Effect_4_nop
 | L12_Effect_5_label sexp
 | L12_Effect_6_goto sexp
 | L12_Effect_7_pariah
 | L12_Effect_8_trap_check sexp
 | L12_Effect_9_overflow_check
 | L12_Effect_10_profile sexp
 | L12_Effect_11_set_bang L12_Lvalue L12_Rhs
 | L12_Effect_12_inline sexp sexp (L12_Triv list)
 | L12_Effect_13_if L12_Pred L12_Effect L12_Effect
 | L12_Effect_14_seq L12_Effect L12_Effect
 | L12_Effect_15_mvcall sexp sexp (L12_Triv option) (L12_Triv list) (L12_Triv list)
 | L12_Effect_16_foreign_call sexp L12_Triv (L12_Triv list)
 | L12_Effect_17_attachment_set sexp (L12_Triv option)
 | L12_Effect_18_continuation_set sexp L12_Triv L12_Triv
 | L12_Effect_19_tail L12_Tail;
 L12_Pred =
   L12_Pred_0_true
 | L12_Pred_1_false
 | L12_Pred_2_inline sexp sexp (L12_Triv list)
 | L12_Pred_3_if L12_Pred L12_Pred L12_Pred
 | L12_Pred_4_seq L12_Effect L12_Pred
 | L12_Pred_5_goto sexp
 | L12_Pred_6_mlabel L12_Pred ((sexp # L12_Pred) list);
 L12_Tail =
   L12_Tail_0_entry_point (sexp list) sexp sexp L12_Tail
 | L12_Tail_1_rhs L12_Rhs
 | L12_Tail_2_if L12_Pred L12_Tail L12_Tail
 | L12_Tail_3_seq L12_Effect L12_Tail
 | L12_Tail_4_values sexp (L12_Triv list)
 | L12_Tail_5_goto sexp
End
Definition grammar_L12_def:
 grammar_L12 = (mkGrammar "Program" [("label", ["l"; "dcl"], NONE); ("fixnum", ["fixed-args"; "offset"], NONE); ("effect-primitive", ["effect-prim"], NONE); ("pred-primitive", ["pred-prim"], NONE); ("value-primitive", ["value-prim"], NONE); ("uvar", ["local"], NONE); ("boolean", ["ioc"], NONE); ("symbol", ["sym"], NONE); ("immediate", ["imm"], NONE); ("mref-type", ["type"], NONE); ("var", ["x"], NONE); ("maybe-var", ["mcp"], NONE); ("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("maybe-label", ["mdcl"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE)] [("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Lst [(Atom "local*"); (Atom "...")]); (Atom "tlbody")]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "local*"); (Atom "...")]); (Atom "tlbody")])); ((Lst [(Atom "hand-coded"); (Atom "sym")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]), SOME (Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]))]); ("Lvalue", ["lvalue"], [((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE); ((Atom "x"), NONE)]); ("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("Rhs", ["rhs"], [((Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])]), SOME (Lst [(Atom "mvcall"); (Atom "mdcl"); (Atom "t0"); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])])); ((Atom "t"), NONE); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "t")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "t")])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "t"); (Atom "t*"); (Atom "...")]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "continuation-get")]), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Lst [(Atom "quote"); (Atom "imm")])); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Effect", ["e"; "ebody"], [((Lst [(Atom "mverror-point")]), NONE); ((Lst [(Atom "mventry-point"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "l")]), NONE); ((Lst [(Atom "mvset"); (Atom "info"); (Lst [(Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "...")]); (Lst [(Atom "t*"); (Atom "...")]); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "...")]); (Atom "ebody")]), NONE); ((Lst [(Atom "do-rest"); (Atom "fixed-args")]), NONE); ((Lst [(Atom "nop")]), NONE); ((Lst [(Atom "label"); (Atom "l")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "pariah")]), NONE); ((Lst [(Atom "trap-check"); (Atom "ioc")]), NONE); ((Lst [(Atom "overflow-check")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "if"); (Atom "p0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])]), SOME (Lst [(Atom "mvcall"); (Atom "mdcl"); (Atom "t0"); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "t"); (Atom "t*"); (Atom "...")]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "t1"); (Atom "t2")]), NONE); ((Lst [(Atom "tail"); (Atom "tl")]), NONE)]); ("Pred", ["p"; "pbody"], [((Lst [(Atom "true")]), SOME (Atom "#t")); ((Lst [(Atom "false")]), SOME (Atom "#f")); ((Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "if"); (Atom "p0"); (Atom "p1"); (Atom "p2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "p1")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "mlabel"); (Atom "p"); (Lst [(Atom "l*"); (Atom "p*")]); (Atom "...")]), NONE)]); ("Tail", ["tl"; "tlbody"], [((Lst [(Atom "entry-point"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "dcl"); (Atom "mcp"); (Atom "tlbody")]), NONE); ((Atom "rhs"), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "tl1"); (Atom "tl2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "tl1")]), NONE); ((Lst [(Atom "values"); (Atom "info"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "values"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "goto"); (Atom "l")]), NONE)])])
End
Datatype:
 L12_5_CaseLambdaExpr =
   L12_5_CaseLambdaExpr_0_lambda sexp (sexp list) L12_5_Tail
 | L12_5_CaseLambdaExpr_1_hand_coded sexp
 | L12_5_CaseLambdaExpr_2_fcallable sexp sexp;
 L12_5_Lvalue =
   L12_5_Lvalue_0_mref sexp sexp sexp sexp
 | L12_5_Lvalue_1_x sexp;
 L12_5_Program =
   L12_5_Program_0_labels ((sexp # L12_5_CaseLambdaExpr) list) sexp;
 L12_5_Rhs =
   L12_5_Rhs_0_inline sexp sexp (L12_5_Triv list)
 | L12_5_Rhs_1_mvcall sexp sexp (L12_5_Triv option) (L12_5_Triv list) (L12_5_Triv list)
 | L12_5_Rhs_2_t L12_5_Triv
 | L12_5_Rhs_3_alloc sexp L12_5_Triv
 | L12_5_Rhs_4_foreign_call sexp L12_5_Triv (L12_5_Triv list)
 | L12_5_Rhs_5_attachment_get sexp (L12_5_Triv option)
 | L12_5_Rhs_6_attachment_consume sexp (L12_5_Triv option)
 | L12_5_Rhs_7_continuation_get;
 L12_5_Triv =
   L12_5_Triv_0_lvalue L12_5_Lvalue
 | L12_5_Triv_1_literal sexp
 | L12_5_Triv_2_immediate sexp
 | L12_5_Triv_3_label_ref sexp sexp;
 L12_5_Effect =
   L12_5_Effect_0_mverror_point
 | L12_5_Effect_1_mventry_point (sexp list) sexp
 | L12_5_Effect_2_mvset sexp ((sexp # (L12_5_Triv option)) # (L12_5_Triv list)) (L12_5_Triv list) ((sexp list) list) L12_5_Effect
 | L12_5_Effect_3_do_rest sexp
 | L12_5_Effect_4_nop
 | L12_5_Effect_5_label sexp
 | L12_5_Effect_6_goto sexp
 | L12_5_Effect_7_pariah
 | L12_5_Effect_8_overflow_check
 | L12_5_Effect_9_profile sexp
 | L12_5_Effect_10_set_bang L12_5_Lvalue L12_5_Rhs
 | L12_5_Effect_11_inline sexp sexp (L12_5_Triv list)
 | L12_5_Effect_12_if L12_5_Pred L12_5_Effect L12_5_Effect
 | L12_5_Effect_13_seq L12_5_Effect L12_5_Effect
 | L12_5_Effect_14_mvcall sexp sexp (L12_5_Triv option) (L12_5_Triv list) (L12_5_Triv list)
 | L12_5_Effect_15_foreign_call sexp L12_5_Triv (L12_5_Triv list)
 | L12_5_Effect_16_attachment_set sexp (L12_5_Triv option)
 | L12_5_Effect_17_continuation_set sexp L12_5_Triv L12_5_Triv
 | L12_5_Effect_18_tail L12_5_Tail;
 L12_5_Pred =
   L12_5_Pred_0_true
 | L12_5_Pred_1_false
 | L12_5_Pred_2_inline sexp sexp (L12_5_Triv list)
 | L12_5_Pred_3_if L12_5_Pred L12_5_Pred L12_5_Pred
 | L12_5_Pred_4_seq L12_5_Effect L12_5_Pred
 | L12_5_Pred_5_goto sexp
 | L12_5_Pred_6_mlabel L12_5_Pred ((sexp # L12_5_Pred) list);
 L12_5_Tail =
   L12_5_Tail_0_entry_point (sexp list) sexp sexp L12_5_Tail
 | L12_5_Tail_1_rhs L12_5_Rhs
 | L12_5_Tail_2_if L12_5_Pred L12_5_Tail L12_5_Tail
 | L12_5_Tail_3_seq L12_5_Effect L12_5_Tail
 | L12_5_Tail_4_values sexp (L12_5_Triv list)
 | L12_5_Tail_5_goto sexp
End
Definition grammar_L12_5_def:
 grammar_L12_5 = (mkGrammar "Program" [("label", ["l"; "dcl"], NONE); ("fixnum", ["fixed-args"; "offset"], NONE); ("effect-primitive", ["effect-prim"], NONE); ("pred-primitive", ["pred-prim"], NONE); ("value-primitive", ["value-prim"], NONE); ("uvar", ["local"], NONE); ("symbol", ["sym"], NONE); ("immediate", ["imm"], NONE); ("mref-type", ["type"], NONE); ("var", ["x"], NONE); ("maybe-var", ["mcp"], NONE); ("boolean", ["reified"], NONE); ("continuation-op", ["cop"], NONE); ("attachment-op", ["aop"], NONE); ("maybe-label", ["mdcl"], NONE); ("source-object", ["src"], NONE); ("info", ["info"], NONE)] [("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Lst [(Atom "local*"); (Atom "...")]); (Atom "tlbody")]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "local*"); (Atom "...")]); (Atom "tlbody")])); ((Lst [(Atom "hand-coded"); (Atom "sym")]), NONE); ((Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]), SOME (Lst [(Atom "fcallable"); (Atom "info"); (Atom "l")]))]); ("Lvalue", ["lvalue"], [((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE); ((Atom "x"), NONE)]); ("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("Rhs", ["rhs"], [((Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])]), SOME (Lst [(Atom "mvcall"); (Atom "mdcl"); (Atom "t0"); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])])); ((Atom "t"), NONE); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "t")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "t")])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "t"); (Atom "t*"); (Atom "...")]), NONE); ((Lst [(Atom "attachment-get"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "attachment-consume"); (Atom "reified"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "continuation-get")]), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Lst [(Atom "quote"); (Atom "imm")])); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Effect", ["e"; "ebody"], [((Lst [(Atom "mverror-point")]), NONE); ((Lst [(Atom "mventry-point"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "l")]), NONE); ((Lst [(Atom "mvset"); (Atom "info"); (Lst [(Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "...")]); (Lst [(Atom "t*"); (Atom "...")]); (Lst [(Lst [(Atom "x**"); (Atom "...")]); (Atom "...")]); (Atom "ebody")]), NONE); ((Lst [(Atom "do-rest"); (Atom "fixed-args")]), NONE); ((Lst [(Atom "nop")]), NONE); ((Lst [(Atom "label"); (Atom "l")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "pariah")]), NONE); ((Lst [(Atom "overflow-check")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "if"); (Atom "p0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "mvcall"); (Atom "info"); (Atom "mdcl"); (Lst [(Atom "maybe"); (Atom "t0")]); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])]), SOME (Lst [(Atom "mvcall"); (Atom "mdcl"); (Atom "t0"); (Atom "t1"); (Atom "..."); (Lst [(Atom "t*"); (Atom "...")])])); ((Lst [(Atom "foreign-call"); (Atom "info"); (Atom "t"); (Atom "t*"); (Atom "...")]), NONE); ((Lst [(Atom "attachment-set"); (Atom "aop"); (Lst [(Atom "maybe"); (Atom "t")])]), NONE); ((Lst [(Atom "continuation-set"); (Atom "cop"); (Atom "t1"); (Atom "t2")]), NONE); ((Lst [(Atom "tail"); (Atom "tl")]), NONE)]); ("Pred", ["p"; "pbody"], [((Lst [(Atom "true")]), SOME (Atom "#t")); ((Lst [(Atom "false")]), SOME (Atom "#f")); ((Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "if"); (Atom "p0"); (Atom "p1"); (Atom "p2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "p1")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "mlabel"); (Atom "p"); (Lst [(Atom "l*"); (Atom "p*")]); (Atom "...")]), NONE)]); ("Tail", ["tl"; "tlbody"], [((Lst [(Atom "entry-point"); (Lst [(Atom "x*"); (Atom "...")]); (Atom "dcl"); (Atom "mcp"); (Atom "tlbody")]), NONE); ((Atom "rhs"), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "tl1"); (Atom "tl2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "tl1")]), NONE); ((Lst [(Atom "values"); (Atom "info"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "values"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "goto"); (Atom "l")]), NONE)])])
End
Datatype:
 L13_Program =
   L13_Program_0_labels ((sexp # L13_CaseLambdaExpr) list) sexp;
 L13_CaseLambdaExpr =
   L13_CaseLambdaExpr_0_lambda sexp sexp (sexp list) L13_Tail
 | L13_CaseLambdaExpr_1_hand_coded sexp;
 L13_Lvalue =
   L13_Lvalue_0_x sexp
 | L13_Lvalue_1_mref sexp sexp sexp sexp;
 L13_Triv =
   L13_Triv_0_lvalue L13_Lvalue
 | L13_Triv_1_literal sexp
 | L13_Triv_2_immediate sexp
 | L13_Triv_3_label_ref sexp sexp;
 L13_Rhs =
   L13_Rhs_0_t L13_Triv
 | L13_Rhs_1_alloc sexp L13_Triv
 | L13_Rhs_2_inline sexp sexp (L13_Triv list);
 L13_Pred =
   L13_Pred_0_inline sexp sexp (L13_Triv list)
 | L13_Pred_1_true
 | L13_Pred_2_false
 | L13_Pred_3_if L13_Pred L13_Pred L13_Pred
 | L13_Pred_4_seq L13_Effect L13_Pred
 | L13_Pred_5_goto sexp
 | L13_Pred_6_mlabel L13_Pred ((sexp # L13_Pred) list);
 L13_Effect =
   L13_Effect_0_overflow_check
 | L13_Effect_1_overflood_check
 | L13_Effect_2_fcallable_overflow_check
 | L13_Effect_3_new_frame sexp (sexp list) sexp
 | L13_Effect_4_return_point sexp sexp sexp sexp (sexp list)
 | L13_Effect_5_rp_header sexp sexp sexp
 | L13_Effect_6_remove_frame sexp
 | L13_Effect_7_restore_local_saves sexp
 | L13_Effect_8_shift_arg sexp sexp sexp
 | L13_Effect_9_set_bang L13_Lvalue L13_Rhs
 | L13_Effect_10_inline sexp sexp (L13_Triv list)
 | L13_Effect_11_nop
 | L13_Effect_12_pariah
 | L13_Effect_13_if L13_Pred L13_Effect L13_Effect
 | L13_Effect_14_seq L13_Effect L13_Effect
 | L13_Effect_15_label sexp
 | L13_Effect_16_goto sexp
 | L13_Effect_17_tail L13_Tail
 | L13_Effect_18_profile sexp
 | L13_Effect_19_check_live (sexp list);
 L13_Tail =
   L13_Tail_0_jump L13_Triv (sexp list)
 | L13_Tail_1_joto sexp (sexp list)
 | L13_Tail_2_asm_return (sexp list)
 | L13_Tail_3_asm_c_return sexp (sexp list)
 | L13_Tail_4_if L13_Pred L13_Tail L13_Tail
 | L13_Tail_5_seq L13_Effect L13_Tail
 | L13_Tail_6_goto sexp
End
Definition grammar_L13_def:
 grammar_L13 = (mkGrammar "Program" [("fixnum", ["max-fv"; "offset"], NONE); ("fv", ["fv"], NONE); ("reg", ["reg"], NONE); ("var", ["x"; "nfv"; "cnfv"; "var"], NONE); ("uvar", ["local"], NONE); ("effect-primitive", ["effect-prim"], NONE); ("pred-primitive", ["pred-prim"], NONE); ("value-primitive", ["value-prim"], NONE); ("immediate", ["imm"; "fs"], NONE); ("exact-integer", ["lpm"], NONE); ("info", ["info"], NONE); ("return-label", ["mrvl"], NONE); ("label", ["l"; "rpl"], NONE); ("source-object", ["src"], NONE); ("symbol", ["sym"], NONE); ("boolean", ["as-fallthrough"], NONE); ("mref-type", ["type"], NONE)] [("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "letrec"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Atom "max-fv"); (Lst [(Atom "local*"); (Atom "...")]); (Atom "tlbody")]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "local*"); (Atom "...")]); (Atom "tlbody")])); ((Lst [(Atom "hand-coded"); (Atom "sym")]), NONE)]); ("Lvalue", ["lvalue"], [((Atom "x"), NONE); ((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Rhs", ["rhs"], [((Atom "t"), NONE); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "t")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "t")])); ((Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]))]); ("Pred", ["p"; "pbody"], [((Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "true")]), NONE); ((Lst [(Atom "false")]), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "p1"); (Atom "p2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "p1")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "mlabel"); (Atom "p"); (Lst [(Atom "l*"); (Atom "p*")]); (Atom "...")]), NONE)]); ("Effect", ["e"; "ebody"], [((Lst [(Atom "overflow-check")]), NONE); ((Lst [(Atom "overflood-check")]), NONE); ((Lst [(Atom "fcallable-overflow-check")]), NONE); ((Lst [(Atom "new-frame"); (Atom "info"); (Atom "rpl*"); (Atom "..."); (Atom "rpl")]), NONE); ((Lst [(Atom "return-point"); (Atom "info"); (Atom "rpl"); (Atom "mrvl"); (Atom "as-fallthrough"); (Lst [(Atom "cnfv*"); (Atom "...")])]), NONE); ((Lst [(Atom "rp-header"); (Atom "mrvl"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "remove-frame"); (Atom "info")]), NONE); ((Lst [(Atom "restore-local-saves"); (Atom "info")]), NONE); ((Lst [(Atom "shift-arg"); (Atom "reg"); (Atom "imm"); (Atom "info")]), NONE); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "nop")]), NONE); ((Lst [(Atom "pariah")]), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "label"); (Atom "l")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "tail"); (Atom "tl")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "check-live"); (Atom "reg*"); (Atom "...")]), NONE)]); ("Tail", ["tl"; "tlbody"], [((Lst [(Atom "jump"); (Atom "t"); (Lst [(Atom "var*"); (Atom "...")])]), NONE); ((Lst [(Atom "joto"); (Atom "l"); (Lst [(Atom "nfv*"); (Atom "...")])]), NONE); ((Lst [(Atom "asm-return"); (Atom "reg*"); (Atom "...")]), NONE); ((Lst [(Atom "asm-c-return"); (Atom "info"); (Atom "reg*"); (Atom "...")]), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "tl1"); (Atom "tl2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "tl1")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE)])])
End
Datatype:
 L13_5_Program =
   L13_5_Program_0_labels ((sexp # L13_5_CaseLambdaExpr) list) sexp;
 L13_5_CaseLambdaExpr =
   L13_5_CaseLambdaExpr_0_lambda sexp sexp (sexp list) L13_5_Tail;
 L13_5_Lvalue =
   L13_5_Lvalue_0_x sexp
 | L13_5_Lvalue_1_mref sexp sexp sexp sexp;
 L13_5_Triv =
   L13_5_Triv_0_lvalue L13_5_Lvalue
 | L13_5_Triv_1_literal sexp
 | L13_5_Triv_2_immediate sexp
 | L13_5_Triv_3_label_ref sexp sexp;
 L13_5_Rhs =
   L13_5_Rhs_0_t L13_5_Triv
 | L13_5_Rhs_1_alloc sexp L13_5_Triv
 | L13_5_Rhs_2_inline sexp sexp (L13_5_Triv list);
 L13_5_Pred =
   L13_5_Pred_0_inline sexp sexp (L13_5_Triv list)
 | L13_5_Pred_1_true
 | L13_5_Pred_2_false
 | L13_5_Pred_3_if L13_5_Pred L13_5_Pred L13_5_Pred
 | L13_5_Pred_4_seq L13_5_Effect L13_5_Pred
 | L13_5_Pred_5_goto sexp
 | L13_5_Pred_6_mlabel L13_5_Pred ((sexp # L13_5_Pred) list);
 L13_5_Effect =
   L13_5_Effect_0_overflow_check
 | L13_5_Effect_1_overflood_check
 | L13_5_Effect_2_fcallable_overflow_check
 | L13_5_Effect_3_new_frame sexp (sexp list) sexp
 | L13_5_Effect_4_return_point sexp sexp sexp sexp (sexp list)
 | L13_5_Effect_5_rp_header sexp sexp sexp
 | L13_5_Effect_6_remove_frame sexp
 | L13_5_Effect_7_restore_local_saves sexp
 | L13_5_Effect_8_shift_arg sexp sexp sexp
 | L13_5_Effect_9_set_bang L13_5_Lvalue L13_5_Rhs
 | L13_5_Effect_10_inline sexp sexp (L13_5_Triv list)
 | L13_5_Effect_11_nop
 | L13_5_Effect_12_pariah
 | L13_5_Effect_13_if L13_5_Pred L13_5_Effect L13_5_Effect
 | L13_5_Effect_14_seq L13_5_Effect L13_5_Effect
 | L13_5_Effect_15_label sexp
 | L13_5_Effect_16_goto sexp
 | L13_5_Effect_17_tail L13_5_Tail
 | L13_5_Effect_18_profile sexp
 | L13_5_Effect_19_check_live (sexp list);
 L13_5_Tail =
   L13_5_Tail_0_jump L13_5_Triv (sexp list)
 | L13_5_Tail_1_joto sexp (sexp list)
 | L13_5_Tail_2_asm_return (sexp list)
 | L13_5_Tail_3_asm_c_return sexp (sexp list)
 | L13_5_Tail_4_if L13_5_Pred L13_5_Tail L13_5_Tail
 | L13_5_Tail_5_seq L13_5_Effect L13_5_Tail
 | L13_5_Tail_6_goto sexp
End
Definition grammar_L13_5_def:
 grammar_L13_5 = (mkGrammar "Program" [("fixnum", ["max-fv"; "offset"], NONE); ("fv", ["fv"], NONE); ("reg", ["reg"], NONE); ("var", ["x"; "nfv"; "cnfv"; "var"], NONE); ("uvar", ["local"], NONE); ("effect-primitive", ["effect-prim"], NONE); ("pred-primitive", ["pred-prim"], NONE); ("value-primitive", ["value-prim"], NONE); ("immediate", ["imm"; "fs"], NONE); ("exact-integer", ["lpm"], NONE); ("info", ["info"], NONE); ("return-label", ["mrvl"], NONE); ("label", ["l"; "rpl"], NONE); ("source-object", ["src"], NONE); ("boolean", ["as-fallthrough"], NONE); ("mref-type", ["type"], NONE)] [("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "letrec"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Atom "max-fv"); (Lst [(Atom "local*"); (Atom "...")]); (Atom "tlbody")]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "local*"); (Atom "...")]); (Atom "tlbody")]))]); ("Lvalue", ["lvalue"], [((Atom "x"), NONE); ((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Rhs", ["rhs"], [((Atom "t"), NONE); ((Lst [(Atom "alloc"); (Atom "info"); (Atom "t")]), SOME (Lst [(Atom "alloc"); (Atom "info"); (Atom "t")])); ((Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]))]); ("Pred", ["p"; "pbody"], [((Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "true")]), NONE); ((Lst [(Atom "false")]), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "p1"); (Atom "p2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "p1")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "mlabel"); (Atom "p"); (Lst [(Atom "l*"); (Atom "p*")]); (Atom "...")]), NONE)]); ("Effect", ["e"; "ebody"], [((Lst [(Atom "overflow-check")]), NONE); ((Lst [(Atom "overflood-check")]), NONE); ((Lst [(Atom "fcallable-overflow-check")]), NONE); ((Lst [(Atom "new-frame"); (Atom "info"); (Atom "rpl*"); (Atom "..."); (Atom "rpl")]), NONE); ((Lst [(Atom "return-point"); (Atom "info"); (Atom "rpl"); (Atom "mrvl"); (Atom "as-fallthrough"); (Lst [(Atom "cnfv*"); (Atom "...")])]), NONE); ((Lst [(Atom "rp-header"); (Atom "mrvl"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "remove-frame"); (Atom "info")]), NONE); ((Lst [(Atom "restore-local-saves"); (Atom "info")]), NONE); ((Lst [(Atom "shift-arg"); (Atom "reg"); (Atom "imm"); (Atom "info")]), NONE); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "nop")]), NONE); ((Lst [(Atom "pariah")]), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "label"); (Atom "l")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "tail"); (Atom "tl")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "check-live"); (Atom "reg*"); (Atom "...")]), NONE)]); ("Tail", ["tl"; "tlbody"], [((Lst [(Atom "jump"); (Atom "t"); (Lst [(Atom "var*"); (Atom "...")])]), NONE); ((Lst [(Atom "joto"); (Atom "l"); (Lst [(Atom "nfv*"); (Atom "...")])]), NONE); ((Lst [(Atom "asm-return"); (Atom "reg*"); (Atom "...")]), NONE); ((Lst [(Atom "asm-c-return"); (Atom "info"); (Atom "reg*"); (Atom "...")]), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "tl1"); (Atom "tl2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "tl1")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE)])])
End
Datatype:
 L14_Program =
   L14_Program_0_labels ((sexp # L14_CaseLambdaExpr) list) sexp;
 L14_CaseLambdaExpr =
   L14_CaseLambdaExpr_0_lambda sexp sexp (sexp list) L14_Tail;
 L14_Lvalue =
   L14_Lvalue_0_x sexp
 | L14_Lvalue_1_mref sexp sexp sexp sexp;
 L14_Triv =
   L14_Triv_0_lvalue L14_Lvalue
 | L14_Triv_1_literal sexp
 | L14_Triv_2_immediate sexp
 | L14_Triv_3_label_ref sexp sexp;
 L14_Rhs =
   L14_Rhs_0_t L14_Triv
 | L14_Rhs_1_inline sexp sexp (L14_Triv list);
 L14_Pred =
   L14_Pred_0_inline sexp sexp (L14_Triv list)
 | L14_Pred_1_true
 | L14_Pred_2_false
 | L14_Pred_3_if L14_Pred L14_Pred L14_Pred
 | L14_Pred_4_seq L14_Effect L14_Pred
 | L14_Pred_5_goto sexp
 | L14_Pred_6_mlabel L14_Pred ((sexp # L14_Pred) list);
 L14_Effect =
   L14_Effect_0_overflow_check
 | L14_Effect_1_overflood_check
 | L14_Effect_2_fcallable_overflow_check
 | L14_Effect_3_new_frame sexp (sexp list) sexp
 | L14_Effect_4_return_point sexp sexp sexp sexp (sexp list)
 | L14_Effect_5_rp_header sexp sexp sexp
 | L14_Effect_6_remove_frame sexp
 | L14_Effect_7_restore_local_saves sexp
 | L14_Effect_8_shift_arg sexp sexp sexp
 | L14_Effect_9_set_bang L14_Lvalue L14_Rhs
 | L14_Effect_10_inline sexp sexp (L14_Triv list)
 | L14_Effect_11_nop
 | L14_Effect_12_pariah
 | L14_Effect_13_if L14_Pred L14_Effect L14_Effect
 | L14_Effect_14_seq L14_Effect L14_Effect
 | L14_Effect_15_label sexp
 | L14_Effect_16_goto sexp
 | L14_Effect_17_tail L14_Tail
 | L14_Effect_18_profile sexp
 | L14_Effect_19_check_live (sexp list);
 L14_Tail =
   L14_Tail_0_jump L14_Triv (sexp list)
 | L14_Tail_1_joto sexp (sexp list)
 | L14_Tail_2_asm_return (sexp list)
 | L14_Tail_3_asm_c_return sexp (sexp list)
 | L14_Tail_4_if L14_Pred L14_Tail L14_Tail
 | L14_Tail_5_seq L14_Effect L14_Tail
 | L14_Tail_6_goto sexp
End
Definition grammar_L14_def:
 grammar_L14 = (mkGrammar "Program" [("fixnum", ["max-fv"; "offset"], NONE); ("fv", ["fv"], NONE); ("reg", ["reg"], NONE); ("var", ["x"; "nfv"; "cnfv"; "var"], NONE); ("uvar", ["local"], NONE); ("effect-primitive", ["effect-prim"], NONE); ("pred-primitive", ["pred-prim"], NONE); ("value-primitive", ["value-prim"], NONE); ("immediate", ["imm"; "fs"], NONE); ("exact-integer", ["lpm"], NONE); ("info", ["info"], NONE); ("return-label", ["mrvl"], NONE); ("label", ["l"; "rpl"], NONE); ("source-object", ["src"], NONE); ("boolean", ["as-fallthrough"], NONE); ("mref-type", ["type"], NONE)] [("Program", ["prog"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "letrec"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Atom "max-fv"); (Lst [(Atom "local*"); (Atom "...")]); (Atom "tlbody")]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "local*"); (Atom "...")]); (Atom "tlbody")]))]); ("Lvalue", ["lvalue"], [((Atom "x"), NONE); ((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Rhs", ["rhs"], [((Atom "t"), NONE); ((Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]))]); ("Pred", ["p"; "pbody"], [((Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "true")]), NONE); ((Lst [(Atom "false")]), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "p1"); (Atom "p2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "p1")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "mlabel"); (Atom "p"); (Lst [(Atom "l*"); (Atom "p*")]); (Atom "...")]), NONE)]); ("Effect", ["e"; "ebody"], [((Lst [(Atom "overflow-check")]), NONE); ((Lst [(Atom "overflood-check")]), NONE); ((Lst [(Atom "fcallable-overflow-check")]), NONE); ((Lst [(Atom "new-frame"); (Atom "info"); (Atom "rpl*"); (Atom "..."); (Atom "rpl")]), NONE); ((Lst [(Atom "return-point"); (Atom "info"); (Atom "rpl"); (Atom "mrvl"); (Atom "as-fallthrough"); (Lst [(Atom "cnfv*"); (Atom "...")])]), NONE); ((Lst [(Atom "rp-header"); (Atom "mrvl"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "remove-frame"); (Atom "info")]), NONE); ((Lst [(Atom "restore-local-saves"); (Atom "info")]), NONE); ((Lst [(Atom "shift-arg"); (Atom "reg"); (Atom "imm"); (Atom "info")]), NONE); ((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "inline"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "nop")]), NONE); ((Lst [(Atom "pariah")]), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "e1"); (Atom "e2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "e1")]), NONE); ((Lst [(Atom "label"); (Atom "l")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "tail"); (Atom "tl")]), NONE); ((Lst [(Atom "profile"); (Atom "src")]), SOME (Lst [(Atom "profile")])); ((Lst [(Atom "check-live"); (Atom "reg*"); (Atom "...")]), NONE)]); ("Tail", ["tl"; "tlbody"], [((Lst [(Atom "jump"); (Atom "t"); (Lst [(Atom "var*"); (Atom "...")])]), NONE); ((Lst [(Atom "joto"); (Atom "l"); (Lst [(Atom "nfv*"); (Atom "...")])]), NONE); ((Lst [(Atom "asm-return"); (Atom "reg*"); (Atom "...")]), NONE); ((Lst [(Atom "asm-c-return"); (Atom "info"); (Atom "reg*"); (Atom "...")]), NONE); ((Lst [(Atom "if"); (Atom "p0"); (Atom "tl1"); (Atom "tl2")]), NONE); ((Lst [(Atom "seq"); (Atom "e0"); (Atom "tl1")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE)])])
End
Datatype:
 L15a_Program =
   L15a_Program_0_labels ((sexp # L15a_CaseLambdaExpr) list) sexp;
 L15a_CaseLambdaExpr =
   L15a_CaseLambdaExpr_0_lambda sexp sexp (sexp list) (sexp list) (sexp list);
 L15a_Dummy =
   L15a_Dummy_0_dummy;
 L15a_Lvalue =
   L15a_Lvalue_0_x sexp
 | L15a_Lvalue_1_mref sexp sexp sexp sexp;
 L15a_Triv =
   L15a_Triv_0_lvalue L15a_Lvalue
 | L15a_Triv_1_literal sexp
 | L15a_Triv_2_immediate sexp
 | L15a_Triv_3_label_ref sexp sexp;
 L15a_Rhs =
   L15a_Rhs_0_t L15a_Triv
 | L15a_Rhs_1_inline sexp sexp (L15a_Triv list);
 L15a_Pred =
   L15a_Pred_0_inline sexp sexp sexp (L15a_Triv list);
 L15a_Effect =
   L15a_Effect_0_overflow_check sexp
 | L15a_Effect_1_overflood_check sexp
 | L15a_Effect_2_fcallable_overflow_check sexp
 | L15a_Effect_3_return_point sexp sexp sexp sexp (sexp list)
 | L15a_Effect_4_rp_header sexp sexp sexp
 | L15a_Effect_5_rp_compact_header sexp sexp sexp
 | L15a_Effect_6_remove_frame sexp sexp
 | L15a_Effect_7_restore_local_saves sexp sexp
 | L15a_Effect_8_shift_arg sexp sexp sexp sexp
 | L15a_Effect_9_set_bang sexp L15a_Lvalue L15a_Rhs
 | L15a_Effect_10_inline sexp sexp sexp (L15a_Triv list)
 | L15a_Effect_11_check_live sexp (sexp list);
 L15a_Tail =
   L15a_Tail_0_goto sexp
 | L15a_Tail_1_jump sexp L15a_Triv (sexp list)
 | L15a_Tail_2_asm_return (sexp list)
 | L15a_Tail_3_asm_c_return sexp (sexp list)
End
Definition grammar_L15a_def:
 grammar_L15a = (mkGrammar "Program" [("var", ["x"; "cnfv"; "var"], NONE); ("reg", ["reg"], NONE); ("uvar", ["local"], NONE); ("effect-primitive", ["effect-prim"], NONE); ("pred-primitive", ["pred-prim"], NONE); ("value-primitive", ["value-prim"], NONE); ("immediate", ["imm"; "fs"], NONE); ("exact-integer", ["lpm"], NONE); ("live-info", ["live-info"], NONE); ("info", ["info"], NONE); ("label", ["l"; "rpl"], NONE); ("return-label", ["mrvl"], NONE); ("boolean", ["error-on-values"; "as-fallthrough"], NONE); ("fixnum", ["max-fv"; "offset"], NONE); ("block", ["block"; "entry-block"], NONE); ("mref-type", ["type"], NONE)] [("Program", ["pgm"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "letrec"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Atom "max-fv"); (Lst [(Atom "local*"); (Atom "...")]); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "local*"); (Atom "...")]); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]))]); ("Dummy", ["dumdum"], [((Lst [(Atom "dummy")]), NONE)]); ("Lvalue", ["lvalue"], [((Atom "x"), NONE); ((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Rhs", ["rhs"], [((Atom "t"), NONE); ((Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]), NONE)]); ("Pred", ["p"], [((Lst [(Atom "inline"); (Atom "live-info"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")]), NONE)]); ("Effect", ["e"], [((Lst [(Atom "overflow-check"); (Atom "live-info")]), NONE); ((Lst [(Atom "overflood-check"); (Atom "live-info")]), NONE); ((Lst [(Atom "fcallable-overflow-check"); (Atom "live-info")]), NONE); ((Lst [(Atom "return-point"); (Atom "info"); (Atom "rpl"); (Atom "mrvl"); (Atom "as-fallthrough"); (Lst [(Atom "cnfv*"); (Atom "...")])]), NONE); ((Lst [(Atom "rp-header"); (Atom "mrvl"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "rp-compact-header"); (Atom "error-on-values"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "remove-frame"); (Atom "live-info"); (Atom "info")]), NONE); ((Lst [(Atom "restore-local-saves"); (Atom "live-info"); (Atom "info")]), NONE); ((Lst [(Atom "shift-arg"); (Atom "live-info"); (Atom "reg"); (Atom "imm"); (Atom "info")]), NONE); ((Lst [(Atom "set!"); (Atom "live-info"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "inline"); (Atom "live-info"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")]), NONE); ((Lst [(Atom "check-live"); (Atom "live-info"); (Atom "reg*"); (Atom "...")]), NONE)]); ("Tail", ["tl"], [((Lst [(Atom "goto"); (Atom "l")]), NONE); ((Lst [(Atom "jump"); (Atom "live-info"); (Atom "t"); (Lst [(Atom "var*"); (Atom "...")])]), NONE); ((Lst [(Atom "asm-return"); (Atom "reg*"); (Atom "...")]), NONE); ((Lst [(Atom "asm-c-return"); (Atom "info"); (Atom "reg*"); (Atom "...")]), NONE)])])
End
Datatype:
 L15b_Program =
   L15b_Program_0_labels ((sexp # L15b_CaseLambdaExpr) list) sexp;
 L15b_CaseLambdaExpr =
   L15b_CaseLambdaExpr_0_lambda sexp sexp (sexp list) (sexp list) (sexp list);
 L15b_Dummy =
   L15b_Dummy_0_dummy;
 L15b_Lvalue =
   L15b_Lvalue_0_x sexp
 | L15b_Lvalue_1_mref sexp sexp sexp sexp;
 L15b_Triv =
   L15b_Triv_0_lvalue L15b_Lvalue
 | L15b_Triv_1_literal sexp
 | L15b_Triv_2_immediate sexp
 | L15b_Triv_3_label_ref sexp sexp;
 L15b_Rhs =
   L15b_Rhs_0_t L15b_Triv
 | L15b_Rhs_1_inline sexp sexp (L15b_Triv list);
 L15b_Pred =
   L15b_Pred_0_inline sexp sexp sexp (L15b_Triv list);
 L15b_Effect =
   L15b_Effect_0_fp_offset sexp sexp
 | L15b_Effect_1_overflow_check sexp
 | L15b_Effect_2_overflood_check sexp
 | L15b_Effect_3_fcallable_overflow_check sexp
 | L15b_Effect_4_rp_header sexp sexp sexp
 | L15b_Effect_5_rp_compact_header sexp sexp sexp
 | L15b_Effect_6_set_bang sexp L15b_Lvalue L15b_Rhs
 | L15b_Effect_7_inline sexp sexp sexp (L15b_Triv list);
 L15b_Tail =
   L15b_Tail_0_asm_c_return sexp
 | L15b_Tail_1_asm_return
 | L15b_Tail_2_jump sexp L15b_Triv
 | L15b_Tail_3_goto sexp
End
Definition grammar_L15b_def:
 grammar_L15b = (mkGrammar "Program" [("label", ["l"], NONE); ("var", ["x"; "var"], NONE); ("uvar", ["local"], NONE); ("effect-primitive", ["effect-prim"], NONE); ("pred-primitive", ["pred-prim"], NONE); ("value-primitive", ["value-prim"], NONE); ("immediate", ["imm"; "fs"], NONE); ("exact-integer", ["lpm"], NONE); ("live-info", ["live-info"], NONE); ("info", ["info"], NONE); ("return-label", ["mrvl"], NONE); ("boolean", ["error-on-values"; "as-fallthrough"], NONE); ("fixnum", ["max-fv"; "offset"], NONE); ("block", ["block"; "entry-block"], NONE); ("mref-type", ["type"], NONE)] [("Program", ["pgm"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "letrec"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Atom "max-fv"); (Lst [(Atom "local*"); (Atom "...")]); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "local*"); (Atom "...")]); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]))]); ("Dummy", ["dumdum"], [((Lst [(Atom "dummy")]), NONE)]); ("Lvalue", ["lvalue"], [((Atom "x"), NONE); ((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Rhs", ["rhs"], [((Atom "t"), NONE); ((Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]), NONE)]); ("Pred", ["p"], [((Lst [(Atom "inline"); (Atom "live-info"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")]), NONE)]); ("Effect", ["e"], [((Lst [(Atom "fp-offset"); (Atom "live-info"); (Atom "imm")]), NONE); ((Lst [(Atom "overflow-check"); (Atom "live-info")]), NONE); ((Lst [(Atom "overflood-check"); (Atom "live-info")]), NONE); ((Lst [(Atom "fcallable-overflow-check"); (Atom "live-info")]), NONE); ((Lst [(Atom "rp-header"); (Atom "mrvl"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "rp-compact-header"); (Atom "error-on-values"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "set!"); (Atom "live-info"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "inline"); (Atom "live-info"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")]), NONE)]); ("Tail", ["tl"], [((Lst [(Atom "asm-c-return"); (Atom "info")]), NONE); ((Lst [(Atom "asm-return")]), NONE); ((Lst [(Atom "jump"); (Atom "live-info"); (Atom "t")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE)])])
End
Datatype:
 L15c_Program =
   L15c_Program_0_labels ((sexp # L15c_CaseLambdaExpr) list) sexp;
 L15c_CaseLambdaExpr =
   L15c_CaseLambdaExpr_0_lambda sexp sexp (sexp list) (sexp list) (sexp list);
 L15c_Dummy =
   L15c_Dummy_0_dummy;
 L15c_Lvalue =
   L15c_Lvalue_0_mref L15c_Lvalue L15c_Lvalue sexp sexp
 | L15c_Lvalue_1_x sexp;
 L15c_Triv =
   L15c_Triv_0_lvalue L15c_Lvalue
 | L15c_Triv_1_literal sexp
 | L15c_Triv_2_immediate sexp
 | L15c_Triv_3_label_ref sexp sexp;
 L15c_Rhs =
   L15c_Rhs_0_t L15c_Triv
 | L15c_Rhs_1_inline sexp sexp (L15c_Triv list);
 L15c_Pred =
   L15c_Pred_0_inline sexp sexp sexp (L15c_Triv list);
 L15c_Effect =
   L15c_Effect_0_overflow_check sexp
 | L15c_Effect_1_overflood_check sexp
 | L15c_Effect_2_fcallable_overflow_check sexp
 | L15c_Effect_3_rp_header sexp sexp sexp
 | L15c_Effect_4_rp_compact_header sexp sexp sexp
 | L15c_Effect_5_set_bang sexp L15c_Lvalue L15c_Rhs
 | L15c_Effect_6_inline sexp sexp sexp (L15c_Triv list);
 L15c_Tail =
   L15c_Tail_0_asm_c_return sexp
 | L15c_Tail_1_asm_return
 | L15c_Tail_2_jump sexp L15c_Triv
 | L15c_Tail_3_goto sexp
End
Definition grammar_L15c_def:
 grammar_L15c = (mkGrammar "Program" [("ur", ["x"], NONE); ("label", ["l"], NONE); ("uvar", ["local"], NONE); ("effect-primitive", ["effect-prim"], NONE); ("pred-primitive", ["pred-prim"], NONE); ("value-primitive", ["value-prim"], NONE); ("immediate", ["imm"; "fs"], NONE); ("exact-integer", ["lpm"], NONE); ("live-info", ["live-info"], NONE); ("info", ["info"], NONE); ("return-label", ["mrvl"], NONE); ("boolean", ["error-on-values"; "as-fallthrough"], NONE); ("fixnum", ["max-fv"; "offset"], NONE); ("block", ["block"; "entry-block"], NONE); ("mref-type", ["type"], NONE)] [("Program", ["pgm"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "letrec"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Atom "max-fv"); (Lst [(Atom "local*"); (Atom "...")]); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "local*"); (Atom "...")]); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]))]); ("Dummy", ["dumdum"], [((Lst [(Atom "dummy")]), NONE)]); ("Lvalue", ["lvalue"], [((Lst [(Atom "mref"); (Atom "lvalue1"); (Atom "lvalue2"); (Atom "imm"); (Atom "type")]), NONE); ((Atom "x"), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Rhs", ["rhs"], [((Atom "t"), NONE); ((Lst [(Atom "inline"); (Atom "info"); (Atom "value-prim"); (Atom "t*"); (Atom "...")]), NONE)]); ("Pred", ["p"], [((Lst [(Atom "inline"); (Atom "live-info"); (Atom "info"); (Atom "pred-prim"); (Atom "t*"); (Atom "...")]), NONE)]); ("Effect", ["e"], [((Lst [(Atom "overflow-check"); (Atom "live-info")]), NONE); ((Lst [(Atom "overflood-check"); (Atom "live-info")]), NONE); ((Lst [(Atom "fcallable-overflow-check"); (Atom "live-info")]), NONE); ((Lst [(Atom "rp-header"); (Atom "mrvl"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "rp-compact-header"); (Atom "error-on-values"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "set!"); (Atom "live-info"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "inline"); (Atom "live-info"); (Atom "info"); (Atom "effect-prim"); (Atom "t*"); (Atom "...")]), NONE)]); ("Tail", ["tl"], [((Lst [(Atom "asm-c-return"); (Atom "info")]), NONE); ((Lst [(Atom "asm-return")]), NONE); ((Lst [(Atom "jump"); (Atom "live-info"); (Atom "t")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE)])])
End
Datatype:
 L15d_Program =
   L15d_Program_0_labels ((sexp # L15d_CaseLambdaExpr) list) sexp;
 L15d_CaseLambdaExpr =
   L15d_CaseLambdaExpr_0_lambda sexp sexp (sexp list) (sexp list) (sexp list);
 L15d_Dummy =
   L15d_Dummy_0_dummy;
 L15d_Lvalue =
   L15d_Lvalue_0_mref sexp sexp sexp sexp
 | L15d_Lvalue_1_x sexp;
 L15d_Triv =
   L15d_Triv_0_lvalue L15d_Lvalue
 | L15d_Triv_1_literal sexp
 | L15d_Triv_2_immediate sexp
 | L15d_Triv_3_label_ref sexp sexp;
 L15d_Rhs =
   L15d_Rhs_0_asm sexp sexp (L15d_Triv list)
 | L15d_Rhs_1_t L15d_Triv;
 L15d_Effect =
   L15d_Effect_0_overflow_check L15d_Pred (L15d_Effect list)
 | L15d_Effect_1_move_related sexp sexp
 | L15d_Effect_2_asm sexp sexp (L15d_Triv list)
 | L15d_Effect_3_rp_header sexp sexp sexp
 | L15d_Effect_4_rp_compact_header sexp sexp sexp
 | L15d_Effect_5_set_bang sexp L15d_Lvalue L15d_Rhs;
 L15d_Tail =
   L15d_Tail_0_jump L15d_Triv
 | L15d_Tail_1_asm_c_return sexp
 | L15d_Tail_2_asm_return
 | L15d_Tail_3_goto sexp;
 L15d_Pred =
   L15d_Pred_0_asm sexp sexp (L15d_Triv list)
End
Definition grammar_L15d_def:
 grammar_L15d = (mkGrammar "Program" [("procedure", ["proc"], SOME (Atom "$procedure-name")); ("ur", ["x"], NONE); ("label", ["l"], NONE); ("uvar", ["local"], NONE); ("immediate", ["imm"; "fs"], NONE); ("exact-integer", ["lpm"], NONE); ("live-info", ["live-info"], NONE); ("info", ["info"], NONE); ("return-label", ["mrvl"], NONE); ("boolean", ["error-on-values"; "as-fallthrough"], NONE); ("fixnum", ["max-fv"; "offset"], NONE); ("block", ["block"; "entry-block"], NONE); ("mref-type", ["type"], NONE)] [("Program", ["pgm"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "letrec"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Atom "max-fv"); (Lst [(Atom "local*"); (Atom "...")]); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "local*"); (Atom "...")]); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]))]); ("Dummy", ["dumdum"], [((Lst [(Atom "dummy")]), NONE)]); ("Lvalue", ["lvalue"], [((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE); ((Atom "x"), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Rhs", ["rhs"], [((Lst [(Atom "asm"); (Atom "info"); (Atom "proc"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "asm"); (Atom "proc"); (Atom "t*"); (Atom "...")])); ((Atom "t"), NONE)]); ("Effect", ["e"], [((Lst [(Atom "overflow-check"); (Atom "p"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "move-related"); (Atom "x1"); (Atom "x2")]), NONE); ((Lst [(Atom "asm"); (Atom "info"); (Atom "proc"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "asm"); (Atom "proc"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "rp-header"); (Atom "mrvl"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "rp-compact-header"); (Atom "error-on-values"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "set!"); (Atom "live-info"); (Atom "lvalue"); (Atom "rhs")]), NONE)]); ("Tail", ["tl"], [((Lst [(Atom "jump"); (Atom "t")]), NONE); ((Lst [(Atom "asm-c-return"); (Atom "info")]), NONE); ((Lst [(Atom "asm-return")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE)]); ("Pred", ["p"; "pbody"], [((Lst [(Atom "asm"); (Atom "info"); (Atom "proc"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "asm"); (Atom "proc"); (Atom "t*"); (Atom "...")]))])])
End
Datatype:
 L15e_Program =
   L15e_Program_0_labels ((sexp # L15e_CaseLambdaExpr) list) sexp;
 L15e_Dummy =
   L15e_Dummy_0_dummy;
 L15e_Lvalue =
   L15e_Lvalue_0_mref sexp sexp sexp sexp
 | L15e_Lvalue_1_x sexp;
 L15e_Triv =
   L15e_Triv_0_lvalue L15e_Lvalue
 | L15e_Triv_1_literal sexp
 | L15e_Triv_2_immediate sexp
 | L15e_Triv_3_label_ref sexp sexp;
 L15e_Rhs =
   L15e_Rhs_0_asm sexp sexp (L15e_Triv list)
 | L15e_Rhs_1_t L15e_Triv;
 L15e_Effect =
   L15e_Effect_0_set_bang L15e_Lvalue L15e_Rhs
 | L15e_Effect_1_overflow_check L15e_Pred (L15e_Effect list)
 | L15e_Effect_2_asm sexp sexp (L15e_Triv list)
 | L15e_Effect_3_rp_header sexp sexp sexp
 | L15e_Effect_4_rp_compact_header sexp sexp sexp;
 L15e_Tail =
   L15e_Tail_0_jump L15e_Triv
 | L15e_Tail_1_asm_c_return sexp
 | L15e_Tail_2_asm_return
 | L15e_Tail_3_goto sexp;
 L15e_Pred =
   L15e_Pred_0_asm sexp sexp (L15e_Triv list);
 L15e_CaseLambdaExpr =
   L15e_CaseLambdaExpr_0_lambda sexp (sexp list) (sexp list)
End
Definition grammar_L15e_def:
 grammar_L15e = (mkGrammar "Program" [("reg", ["x"], NONE); ("procedure", ["proc"], SOME (Atom "$procedure-name")); ("label", ["l"], NONE); ("uvar", ["local"], NONE); ("immediate", ["imm"; "fs"], NONE); ("exact-integer", ["lpm"], NONE); ("live-info", ["live-info"], NONE); ("info", ["info"], NONE); ("return-label", ["mrvl"], NONE); ("boolean", ["error-on-values"; "as-fallthrough"], NONE); ("fixnum", ["max-fv"; "offset"], NONE); ("block", ["block"; "entry-block"], NONE); ("mref-type", ["type"], NONE)] [("Program", ["pgm"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "letrec"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("Dummy", ["dumdum"], [((Lst [(Atom "dummy")]), NONE)]); ("Lvalue", ["lvalue"], [((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE); ((Atom "x"), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Rhs", ["rhs"], [((Lst [(Atom "asm"); (Atom "info"); (Atom "proc"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "asm"); (Atom "proc"); (Atom "t*"); (Atom "...")])); ((Atom "t"), NONE)]); ("Effect", ["e"], [((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "overflow-check"); (Atom "p"); (Atom "e*"); (Atom "...")]), NONE); ((Lst [(Atom "asm"); (Atom "info"); (Atom "proc"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "asm"); (Atom "proc"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "rp-header"); (Atom "mrvl"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "rp-compact-header"); (Atom "error-on-values"); (Atom "fs"); (Atom "lpm")]), NONE)]); ("Tail", ["tl"], [((Lst [(Atom "jump"); (Atom "t")]), NONE); ((Lst [(Atom "asm-c-return"); (Atom "info")]), NONE); ((Lst [(Atom "asm-return")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE)]); ("Pred", ["p"; "pbody"], [((Lst [(Atom "asm"); (Atom "info"); (Atom "proc"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "asm"); (Atom "proc"); (Atom "t*"); (Atom "...")]))]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]))])])
End
Datatype:
 L16_Program =
   L16_Program_0_labels ((sexp # L16_CaseLambdaExpr) list) sexp;
 L16_Dummy =
   L16_Dummy_0_dummy;
 L16_Lvalue =
   L16_Lvalue_0_mref sexp sexp sexp sexp
 | L16_Lvalue_1_x sexp;
 L16_Triv =
   L16_Triv_0_lvalue L16_Lvalue
 | L16_Triv_1_literal sexp
 | L16_Triv_2_immediate sexp
 | L16_Triv_3_label_ref sexp sexp;
 L16_Rhs =
   L16_Rhs_0_asm sexp sexp (L16_Triv list)
 | L16_Rhs_1_t L16_Triv;
 L16_Effect =
   L16_Effect_0_set_bang L16_Lvalue L16_Rhs
 | L16_Effect_1_asm sexp sexp (L16_Triv list)
 | L16_Effect_2_rp_header sexp sexp sexp
 | L16_Effect_3_rp_compact_header sexp sexp sexp;
 L16_Tail =
   L16_Tail_0_jump L16_Triv
 | L16_Tail_1_asm_c_return sexp
 | L16_Tail_2_asm_return
 | L16_Tail_3_goto sexp;
 L16_Pred =
   L16_Pred_0_asm sexp sexp (L16_Triv list);
 L16_CaseLambdaExpr =
   L16_CaseLambdaExpr_0_lambda sexp (sexp list) (sexp list)
End
Definition grammar_L16_def:
 grammar_L16 = (mkGrammar "Program" [("reg", ["x"], NONE); ("procedure", ["proc"], SOME (Atom "$procedure-name")); ("label", ["l"], NONE); ("uvar", ["local"], NONE); ("immediate", ["imm"; "fs"], NONE); ("exact-integer", ["lpm"], NONE); ("live-info", ["live-info"], NONE); ("info", ["info"], NONE); ("return-label", ["mrvl"], NONE); ("boolean", ["error-on-values"; "as-fallthrough"], NONE); ("fixnum", ["max-fv"; "offset"], NONE); ("block", ["block"; "entry-block"], NONE); ("mref-type", ["type"], NONE)] [("Program", ["pgm"], [((Lst [(Atom "labels"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Atom "l")]), SOME (Lst [(Atom "letrec"); (Lst [(Lst [(Atom "l*"); (Atom "le*")]); (Atom "...")]); (Lst [(Atom "l")])]))]); ("Dummy", ["dumdum"], [((Lst [(Atom "dummy")]), NONE)]); ("Lvalue", ["lvalue"], [((Lst [(Atom "mref"); (Atom "x1"); (Atom "x2"); (Atom "imm"); (Atom "type")]), NONE); ((Atom "x"), NONE)]); ("Triv", ["t"], [((Atom "lvalue"), NONE); ((Lst [(Atom "literal"); (Atom "info")]), SOME (Atom "info")); ((Lst [(Atom "immediate"); (Atom "imm")]), SOME (Atom "imm")); ((Lst [(Atom "label-ref"); (Atom "l"); (Atom "offset")]), NONE)]); ("Rhs", ["rhs"], [((Lst [(Atom "asm"); (Atom "info"); (Atom "proc"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "asm"); (Atom "proc"); (Atom "t*"); (Atom "...")])); ((Atom "t"), NONE)]); ("Effect", ["e"], [((Lst [(Atom "set!"); (Atom "lvalue"); (Atom "rhs")]), NONE); ((Lst [(Atom "asm"); (Atom "info"); (Atom "proc"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "asm"); (Atom "proc"); (Atom "t*"); (Atom "...")])); ((Lst [(Atom "rp-header"); (Atom "mrvl"); (Atom "fs"); (Atom "lpm")]), NONE); ((Lst [(Atom "rp-compact-header"); (Atom "error-on-values"); (Atom "fs"); (Atom "lpm")]), NONE)]); ("Tail", ["tl"], [((Lst [(Atom "jump"); (Atom "t")]), NONE); ((Lst [(Atom "asm-c-return"); (Atom "info")]), NONE); ((Lst [(Atom "asm-return")]), NONE); ((Lst [(Atom "goto"); (Atom "l")]), NONE)]); ("Pred", ["p"; "pbody"], [((Lst [(Atom "asm"); (Atom "info"); (Atom "proc"); (Atom "t*"); (Atom "...")]), SOME (Lst [(Atom "asm"); (Atom "proc"); (Atom "t*"); (Atom "...")]))]); ("CaseLambdaExpr", ["le"], [((Lst [(Atom "lambda"); (Atom "info"); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]), SOME (Lst [(Atom "lambda"); (Lst [(Atom "entry-block*"); (Atom "...")]); (Lst [(Atom "block*"); (Atom "...")])]))])])
End
Definition generated_grammars_def:
 generated_grammars = [("L1", grammar_L1); ("L2", grammar_L2); ("L3", grammar_L3); ("L4", grammar_L4); ("L4.5", grammar_L4_5); ("L4.75", grammar_L4_75); ("L4.875", grammar_L4_875); ("L4.9375", grammar_L4_9375); ("L5", grammar_L5); ("L6", grammar_L6); ("L7", grammar_L7); ("L9", grammar_L9); ("L9.5", grammar_L9_5); ("L9.75", grammar_L9_75); ("L10", grammar_L10); ("L10.5", grammar_L10_5); ("L11", grammar_L11); ("L12", grammar_L12); ("L12.5", grammar_L12_5); ("L13", grammar_L13); ("L13.5", grammar_L13_5); ("L14", grammar_L14); ("L15a", grammar_L15a); ("L15b", grammar_L15b); ("L15c", grammar_L15c); ("L15d", grammar_L15d); ("L15e", grammar_L15e); ("L16", grammar_L16)]
End
val _ = export_theory();
