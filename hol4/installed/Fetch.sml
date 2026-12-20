(* Each rewrite retains the installation hypothesis. Offsets enumerate
   the 18 observed instruction starts, skipping the unobserved branch gap. *)
fun installedFetch sub =
 let
   val premise = if sub then ``installed021 T m ex`` else ``installed021 F m ex``
   val facts = CONJUNCTS (SIMP_RULE (srw_ss())
       [installed021_def,bytesAdd021_def,bytesSub021_def] (ASSUME premise))
   val base = if sub then 0x13df60 else 0x13d830
   val offsets = [0,2,10,12,14,18,22,26,30,if sub then 34 else 32,36,40,44,48,52,54,56,60]
   val read2 = EVAL ``readLE021 2 mem addr``
   val reduce = SIMP_CONV (srw_ss() ++ WORD_GROUND_ss)
     (fetchBytes021_def :: LET_THM :: read2 :: facts)
   fun atPC off =
     let val pc = wordsSyntax.mk_word (Arbnum.fromInt (base+off),Arbnum.fromInt 64)
         val tm = ``fetchBytes021 m ex ^pc``
         val th = reduce tm
         val result = rhs (concl th)
     in if ListPair.allEq (fn (a,b) => aconv a b) (hyp th,[premise]) andalso aconv (lhs (concl th)) tm andalso
           optionSyntax.is_some result andalso wordsSyntax.is_word_literal (rand result)
        then th else (print_thm th; raise Fail "unresolved installed fetch")
     end
 in map atPC offsets end;
