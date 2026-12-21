load "HigherReplayTheory";
load "IdentityRowsTheory";
val _=let
 fun require b=if b then () else raise Fail "invalid higher-order certificate"
 fun secure th = require(null(hyp th) andalso null(free_vars(concl th)) andalso
                        (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th)))
 fun inspect name=require(null(DB.axioms name))
 val _=app inspect ["Heap","ClosureRows","HigherKeys","HigherReplay","IdentityRows"]
 val _=app (secure o GEN_ALL) [ClosureRowsTheory.shape_derivation,
   ClosureRowsTheory.shape_sealed,ClosureRowsTheory.symbolic_row,ClosureRowsTheory.indirect_call,
   HigherKeysTheory.fields_sound,HigherKeysTheory.schema_sound,HigherKeysTheory.higher_generated,
   HigherKeysTheory.higher_root,HigherKeysTheory.higher_clients,
   IdentityRowsTheory.same_handle,IdentityRowsTheory.alias_preserved,IdentityRowsTheory.adaptive_row]
 fun fetch s=DB.fetch "HigherReplay" s
 fun check (name,n) =
   let fun row k =
        let val suffix=Int.toString k
            val schema=fetch(name^"_schema_"^suffix)
            val label=name^"_row_"^suffix
            val _=app secure [schema,fetch label,fetch(name^"_key_"^suffix)]
            val (f,args)=strip_comb(concl schema)
            val _=require(fst(dest_const f)="schema" andalso numSyntax.int_of_term(List.nth(args,4))=k)
            val i=numSyntax.int_of_term(List.nth(args,3))
        in print("ROW "^label^" "^Int.toString i^" heap\n") end
   in app (fn s=>secure(fetch(name^s))) ["_coverage","_enter","_files","_heap_accepted","_clients"];
      List.app row (List.tabulate(n,fn i=>i)) end
 val _=app check [("identity",2),("closure",3),("recursive",2),("factory",4)]
 val _=app (secure o fetch) ["lost_capture_impossible","wrong_body_impossible"]
in print "HIGHER AUDIT PASS\n" end;
