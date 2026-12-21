open AtlasSourceTheory AtlasNativeTheory AtlasSourceLinkTheory;
val _=let
 fun ensure b name=if b then () else raise Fail name
 val _=ensure (null(DB.axioms "AtlasSourceLink")) "unexpected axiom"
 fun inspect name=let val th=DB.fetch "AtlasSourceLink" name in
  ensure (null(hyp th) andalso null(free_vars(concl th)) andalso
    (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th))) name;
  print ("BEGIN "^name^"\n");print_thm th;print ("\nPASS "^name^"\n"); th end
 val _=app (fn n=>ignore(inspect n))
   ["checker_bytes","compiled_definitions","compiled_store","source_execution"]
 val _=ensure (aconv (concl(inspect "source_acceptance"))
  “∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ⇒
 (specCheck p s r d ⇔ ∃m w fuel. sourceStore shenFile=SOME m ∧
    buriKLMetatheory$run P (λw q. (REof,())) (λw. NONE) I fuel
      <|ctl:=Eval (inputU p s r d w) (ECall (of_string "cc.verify")
       [EVar [0];EVar [1];EVar [2];EVar [3];EVar [4]]);kont:=[];mem:=m|> () =
      VDone [] (Normal (VBool T)))”) "source_acceptance"
 in print "PASS AtlasSourceLink\n" end;
