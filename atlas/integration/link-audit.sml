open AtlasCheckedTheory AtlasSourceTheory AtlasNativeTheory AtlasSourceLinkTheory;
val _ = let
 fun exact name expected =
   let val th = DB.fetch "AtlasSourceLink" name
   in if aconv (concl th) expected andalso null (hyp th) andalso
         null (free_vars (concl th)) andalso
         (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
      then print ("PASS exact " ^ name ^ "\n") else raise Fail name end
 val _ = exact "checker_bytes" “psFile = checkerBytesN”
 val _ = exact "compiled_definitions" “compiledDefs shenFile = checkerN”
 val _ = exact "compiled_store" “sourceStore shenFile = SOME machineU”
 val _ = exact "source_execution" “∀P p s r d w. P.stack_limit=NONE ∧ specWF p ⇒
   ∃m b. sourceStore shenFile=SOME m ∧
    ∀fuel. runB P fuel <|ctl:=Eval (inputU p s r d w) invokeU;kont:=[];mem:=m|> =
      if fuel<b then VExhausted [] else VDone [] (Normal (VBool (sc_verify p s r d w)))”
 (* An identity interpreter returns its second argument. *)
 val witness = prove (
    “allocationWF (tableI [(2,enc [Sym 113;Sym 36],Sym 36)])”,
    simp [allocationWF_def,decodeE,rowM_def,checkedM_var,specWF_def,
          table_injE,wfTableI_def,ALOOKUP_def,legalI_lookup] >>
    qexists_tac ‘[113;36]’ >> simp [scopedI_variable])
 val _ = print_thm witness
 val instance = prove (
    “∀P s. ∃r d. checkerAccepts (P with stack_limit := NONE)
        (tableI [(2,enc [Sym 113;Sym 36],Sym 36)]) s r d ∧
        ∀x. specObsEq
         (specRun (tableI [(2,enc [Sym 113;Sym 36],Sym 36)]) [s;x])
         (specRun r [x])”,
    rpt gen_tac >>
    mp_tac (Q.SPECL [‘P with stack_limit := NONE’,
       ‘tableI [(2,enc [Sym 113;Sym 36],Sym 36)]’,‘s’] AtlasCheckedTheory.checked_specialization) >>
    simp [witness] >> metis_tac [])
 val _ = print_thm instance
in print "\nPASS allocation witness\n" end;
open AtlasCheckedTheory;
val _ = let
 fun exact name expected =
   let val th = DB.fetch "AtlasChecked" name
   in if aconv (concl th) expected andalso null (hyp th) andalso
         null (free_vars (concl th)) andalso null (DB.axioms "AtlasChecked") andalso
         (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
      then (print_thm th; print ("\nPASS exact " ^ name ^ "\n")) else raise Fail name end
 val _ = exact "checked_specialization"
   “∀P p s. P.stack_limit=NONE ∧ allocationWF p ⇒
     ∃r d. (∀a b. specOnline p s a b ⇔ a=r ∧ b=d) ∧
       checkerAccepts P p s r d ∧
       ∀x. specObsEq (specRun p [s;x]) (specRun r [x])”
 val _ = exact "online_correct"
   “∀P p s r d. P.stack_limit=NONE ∧ allocationWF p ∧ specOnline p s r d ⇒
     checkerAccepts P p s r d ∧
     ∀x. specObsEq (specRun p [s;x]) (specRun r [x])”
in print "PASS checked specialization audit\n" end;
