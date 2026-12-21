open GenerateTheory;
val _=new_theory "Atlas31";
val source31=let
 val inp=TextIO.openIn "self31.rows"
 val lines=String.tokens (fn c=>c = #"\n") (TextIO.inputAll inp before TextIO.closeIn inp)
 val rows=map (fn s=>Parse.typedTerm [QUOTE s] “:num # num list # datum”) lines
 val raw=listSyntax.mk_list(rows,“:num # num list # datum”)
 in Define ‘parsedSelf31 = ^raw’ end;
val table31=Define ‘selfTable31 = MAP (λ(f,vs,e). (f,formalsE vs,e)) parsedSelf31’;
val self31=Define ‘specSelf=tableI selfTable31’;
val accepted31=prove(“publicO parsedSelf31 = SOME specSelf”,EVAL_TAC);
val admitted31=prove(“specInterpreter specSelf”,metis_tac [accepted31,public_first]);
val deep31=TRANS (REWRITE_CONV [self31,srcJ_def,decodeE] “srcJ sourceO specSelf”)
 (EVAL “MAP (λ(i,v,e). (i,formJ v,sourceO i e)) selfTable31”);
(* Compare the actual static input embedded by the allocation replay. *)
val literal31=let
 val inp=TextIO.openIn "self31.literal"
 val raw=Parse.typedTerm [QUOTE (TextIO.inputAll inp before TextIO.closeIn inp)] “:datum”
 in Define ‘bootInput31 = ^raw’ end;
val sameInput31=prove(“specSelf=bootInput31”,EVAL_TAC);
