open Atlas27Theory Atlas28Theory Atlas29Theory Atlas30Theory;
val _=let
 fun ensure b s = if b then () else raise Fail s
 fun inspect thy name =
   let val th=DB.fetch thy name
   in ensure (null (DB.axioms thy) andalso null (hyp th) andalso null (free_vars (concl th))
      andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))) name; th end
 fun line file n =
   let val inp=TextIO.openIn file
       val txt=TextIO.inputAll inp before TextIO.closeIn inp
   in case String.fields (fn c=>c = #"|") (List.nth(String.tokens (fn c=>c = #"\n") txt,n-1)) of
        [thy,name,s] => (thy,name,Parse.Term [QUOTE ("("^s^"):bool")])
      | _ => raise Fail file end
 fun check n =
   let val (thy,name,t)=line "targets-30.txt" n
   in ensure (aconv (concl (inspect thy name)) t) name; print ("PROVED "^name^"\n") end
 val _=app check [27,28,29,30]
 val (_,_,raw)=line "targets-29.txt" 30
 val _=ensure (aconv (mk_neg raw) (concl (inspect "Atlas30" "source_target_false"))) "raw target mismatch"
 val _=print "REFUTED v16 #30\n"
 fun extra name = (print_thm (inspect "Atlas30" name);print ("\nPASS "^name^"\n"))
 val _=app extra ["specInterpreter_def","specAdmissible_def","specS_def","shape30_def","residualWF_def",
    "interpreter_admissibility","specialization_exact","unary_entry","residual_well_formed",
    "residual_disjoint","source_target_false","path_public","path_interpreter_correct",
    "pure_interpreter_transfer","path_compilation_correct","public_first","all_programs_first","futamura_first"]
 in print "PASS ATLAS30\n" end;
