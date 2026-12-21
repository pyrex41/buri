open Atlas27Theory Atlas28Theory Atlas29Theory;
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
   let val (thy,name,t)=line "targets-29.txt" n
   in ensure (aconv (concl (inspect thy name)) t) name; print ("PROVED "^name^"\n") end
 val _=app check [27,28,29]
 val (_,_,raw)=line "targets-28.txt" 29
 val _=ensure (aconv (mk_neg raw) (concl (inspect "Atlas29" "raw_correctness_false"))) "raw target mismatch"
 val _=print "REFUTED v15 #29\n"
 fun extra name = (print_thm (inspect "Atlas29" name);print ("\nPASS "^name^"\n"))
 val _=app extra ["specRun_def","specObsEq_def","prefix29_def","seen29_def",
    "execution_appends_events","guarded_trace_bound","bounded_prefix_clients",
    "residual_entry","entry_execution","checked_preservation","divergence_preserved",
    "public_observational_preservation","raw_correctness_false","universal_supercompiler_correctness"]
 in print "PASS ATLAS29\n" end;
