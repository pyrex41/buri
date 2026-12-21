open Atlas27Theory Atlas28Theory Atlas29Theory Atlas30Theory Atlas31Theory;
val _=let
 fun ensure b s = if b then () else raise Fail s
 fun inspect thy name =
   let val th=DB.fetch thy name
   in ensure (null (DB.axioms thy) andalso null (hyp th) andalso (thy<>"Atlas31" orelse null (free_vars (concl th)))
      andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))) name; th end
 fun line file n =
   let val inp=TextIO.openIn file
       val txt=TextIO.inputAll inp before TextIO.closeIn inp
   in case String.fields (fn c=>c = #"|") (List.nth(String.tokens (fn c=>c = #"\n") txt,n-1)) of
        [thy,name,s] => (thy,name,Parse.Term [QUOTE ("("^s^"):bool")])
      | _ => raise Fail file end
 fun check n =
   let val (thy,name,t)=line "targets-32.txt" n
   in ensure ((n<27 orelse null (free_vars t)) andalso aconv (concl (inspect thy name)) t) name; print ("PROVED "^name^"\n") end
 val _=app check (List.tabulate(32,fn i=>i+1))
 fun refuted n name =
   let val (_,_,old)=line "targets-30.txt" n
   in ensure (aconv (mk_neg old) (concl (inspect "Atlas31" name))) name;
      print ("REFUTED v17 #"^Int.toString n^"\n") end
 val _=refuted 31 "old_second_false"
 val _=refuted 32 "old_third_false"
 val allRows=inspect "Atlas31" "self31_machine"
 val _=ensure (length (CONJUNCTS (SPEC_ALL allRows))=56) "driver row count"
 val _=print "PASS self31_machine\n"
 fun extra name = (print_thm (inspect "Atlas31" name);print ("\nPASS "^name^"\n"))
 val _=app extra ["specSelf_def","emits31_def","specProduces_def","self_accepted","self_admitted",
   "self_static_input","self_execution","driver_bundle_execution","specialized_bundle_execution",
   "unique_returned_artifacts","exact_certified_production","second_all_data","self_residual_disjoint",
   "old_second_false","old_third_false","futamura_second","futamura_third","three_projections"]
 in print "PASS ATLAS31\n" end;
