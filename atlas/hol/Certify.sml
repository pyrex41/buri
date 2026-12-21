open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory
     ClockTheory InlineTheory AtlasRowsTheory AtlasReplayTheory BridgeTheory;
val depth=“depth:num”;
fun secure th =
 if null(hyp th) andalso null(free_vars(concl th)) andalso
    (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th)) then th
 else raise Fail "unexpected proof dependencies";
fun balanced [th] = th
 | balanced [] = raise Fail "empty certificate"
 | balanced xs = let val (l,r)=Lib.split_after (length xs div 2) xs
                  in CONJ (balanced l) (balanced r) end;
fun instances th = map (GEN depth) (CONJUNCTS(SPEC depth th));
fun atPath rows path =
 case List.find (fn th => aconv (rand(rand(concl(SPEC depth th)))) path) rows of
   SOME th => th | NONE => raise Fail "missing machine definition";
fun certify name src dst acc rel =
 let val sources=instances src
     val targets=instances dst
     val table=SPEC depth (MATCH_MP accepted_rows acc)
     val (_,fs)=strip_comb(concl table)
     val rows=CONJUNCTS(EQ_MP (RIGHT_LIST_BETA (foldl (fn (x,a)=>AP_THM a x) rel fs)) table)
     fun row (eq,target) =
       let val (vs,tm)=strip_forall(concl eq)
           val (l,r)=dest_eq tm
           val [_,_,path,xs,cb]=snd(strip_comb r)
           val ys=List.nth(snd(strip_comb l),3)
           val source=atPath sources path
           val unfolded=SPECL vs eq
       in if aconv cb “unused” then
          GENL vs (MATCH_MP row_sound (LIST_CONJ[source,target,EVAL “LENGTH ^xs”,EVAL “LENGTH ^ys”,GEN depth unfolded]))
          else GENL (filter (fn v=>not(aconv v cb)) vs)
            (MATCH_MP ready_sound (LIST_CONJ[source,target,GENL [depth,cb] unfolded]))
       end
     val results=ListPair.mapEq row (rows,targets)
     val _=save_thm(name^"_heap_rows",secure (balanced results))
     val [_,_,u,v,_,_]=snd(strip_comb(concl acc))
     val th=secure (MATCH_MP clock_sound (LIST_CONJ [atPath sources u,atPath targets v,acc]))
     val _=save_thm(name^"_heap_entry",th)
 in print ("CERTIFIED "^name^" "^Int.toString(length rows)^"\n");th end;
fun projections name a b c =
 ignore(save_thm(name^"_heap_projections",secure (LIST_CONJ [c,b,a])));
