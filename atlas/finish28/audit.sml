open Atlas27Theory Atlas28Theory;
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
   let val (thy,name,t)=line "targets-28.txt" n
   in ensure (aconv (concl (inspect thy name)) t) name; print ("PROVED "^name^"\n") end
 val _=app check [27,28]
 val (_,_,raw)=line "targets-o.txt" 28
 val _=ensure (aconv (mk_neg raw) (concl (inspect "Atlas28" "raw_issuance_false"))) "raw target mismatch"
 val _=print "REFUTED v14 #28 with specCheck\n"
 fun extra name = (print_thm (inspect "Atlas28" name);print ("\nPASS "^name^"\n"))
 val _=app extra ["raw_counterexample","raw_incompatible_with_sound_check","raw_structural_issuance",
    "public_allocationWF","allocation_alignment","check_implies_closedBound","public_certificate_issuance",
    "unconditional_certificate_issuance"]
 in print "PASS ATLAS28\n" end;
