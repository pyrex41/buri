open HigherKeysTheory KeysTheory;
fun proveKeys name cov pdef qdef c solve =
 let val inp=TextIO.openIn(name^".keys")
     val p=lhs(concl pdef) and q=lhs(concl qdef)
     fun next ty=Parse.typedTerm [QUOTE(valOf(TextIO.inputLine inp))] ty
     fun walk g =
       ((irule fields_empty >> simp [] >> solve) ORELSE
        (irule fields_fixed >> BETA_TAC >> walk) ORELSE
        (irule fields_live >> simp [staticD_def,quoteD_def] >> gen_tac >> walk)) g
     fun loop k =
       case TextIO.inputLine inp of NONE => TextIO.closeIn inp
       | SOME s =>
         let val u=Parse.typedTerm [QUOTE s] “:num”
             val v=next “:num”
             val ps=next “:datum list”
             val cert=prove(“schema ^p ^q ^c ^u ^v ^ps”,
               simp [schema_def,pdef,qdef] >> walk)
             val result=prove(“∀vs. LIST_REL holds ^ps vs ⇒
                ∀n w t. worlds (shape ^p ^q ^c) w t ⇒
                agrees (shape ^p ^q ^c) (entryK ^p ^u vs n w)
                 (entryK ^q ^v (Search$prune ^ps vs) n t)”,
                 metis_tac [schema_sound,cov,cert])
             val _=save_thm(name^"_schema_"^Int.toString k,closed cert)
             val _=save_thm(name^"_key_"^Int.toString k,closed result)
         in loop(k+1) end
 in loop 0 end;
val _=app (heapProofWith proveKeys) ["identity","recursive","closure","factory"];
