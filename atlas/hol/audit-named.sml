load "NamedRowsTheory";
val _ = let
  fun require b = if b then () else raise Fail "row mismatch"
  val _ = require (List.all (null o DB.axioms) ["NamedRows","Extra"])
  fun check name =
    let val rows=CONJUNCTS(DB.fetch (if String.isSuffix "F2" name then "Extra" else "Certified") (name^"_heap_rows"))
        fun one (i,th) =
          let val label=name^"_row_"^Int.toString i
              val row=DB.fetch "NamedRows" label
              val _=require (null(hyp row) andalso null(free_vars(concl row)) andalso
                 (Tag.isDisk(Thm.tag row) orelse Tag.isEmpty(Thm.tag row)) andalso
                 aconv (concl th) (concl row))
              val body= #2(strip_forall(concl row))
              val (l,r)=dest_eq (if is_imp body then #2(dest_imp body) else body)
              fun index tm =
                let val (f,args)=strip_comb tm
                    val _=require (fst(dest_const f)="completes")
                in numSyntax.int_of_term(List.nth(args,1)) end
              val _=require(index r=i)
          in print ("ROW "^label^" "^Int.toString(index l)^
                     (if is_imp body then " callback" else " normal")^"\n") end
    in List.app one (Lib.mapi (fn i=>fn th=>(i,th)) rows); length rows end
  val members=List.concat(map (fn (s,n)=>List.tabulate(n,fn i=>s^"_"^Int.toString(i+1)))
               [("fast",3),("compat",3),("hosts",3),("five",5),("seven",7)])
  val count=foldl op+ 0 (map check ("generator"::"compiler"::"identityF2"::"closureF2"::"recursiveF2"::"factoryF2"::members))
  val _=require(count=5045 andalso length(DB.thms "NamedRows")=count)
in print "NAMED AUDIT PASS\n" end;
