val _ = computeLib.add_funs
 [Decode_def,DecodeRVC_def,boolify16_n2w,boolify32_n2w,
  bitstringTheory.v2w_def,bitstringTheory.v2n_def,asImm12_def,asImm20_def];

(* Derive a contiguous partition from the encoded lengths. Each rewrite
   depends on the very same installation hypothesis as the walk. *)
fun partition sub =
 let
   val premise = if sub then “fullBlock021 T m ex” else “fullBlock021 F m ex”
   val facts = CONJUNCTS (SIMP_RULE (srw_ss())
     [fullBlock021_def,installed021_def,bytesAdd021_def,bytesSub021_def,
      jumpBytes021_def] (ASSUME premise))
   val read2 = EVAL “readLE021 2 mem addr”
   val reduce = SIMP_CONV (srw_ss() ++ WORD_GROUND_ss)
     (fetchBytes021_def :: LET_THM :: read2 :: facts)
   fun walk 0 pc = []
     | walk n pc =
       let val fetch = reduce “fetchBytes021 m ex ^pc”
           val ins = optionSyntax.dest_some (rhs (concl fetch))
           val agrees = EVAL “l3Matches021 ^pc ^ins”
           val next = rhs (concl (EVAL “^pc + if ^ins && 3w = 3w then 4w else 2w”))
       in if aconv (rhs (concl agrees)) T then
            DISCH_ALL fetch :: agrees :: walk (n-1) next
          else (print_thm agrees; raise Fail "L3 decode mismatch")
       end
 in walk 19 (if sub then “0x13df60w:word64” else “0x13d830w:word64”) end;

val _ = solve "decode_blocks"
 (Cases >> rpt gen_tac >> strip_tac >>
  simp ((DB.fetch "-" "l3Walk021_compute")::entry_pc021_def::partition true @ partition false));

(* Reversing SLTU operands or moving the target by one halfword must fail. *)
val _ = app (fn tm =>
  if aconv (rhs (concl (EVAL tm))) F then () else raise Fail "L3 negative control")
 [“projectL3021 (Decode 0xB53E33w) = SOME (RVSltu 28 11 10)”,
  “jalL3021 0x13d836w (Decode 0x98d2806fw) 0x661c4w”];
