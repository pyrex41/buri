val _ = computeLib.add_funs
 [Decode_def,DecodeRVC_def,boolify16_n2w,boolify32_n2w,
  bitstringTheory.v2w_def,bitstringTheory.v2n_def,asImm12_def,asImm20_def];
fun jumpRewrite sub =
 let val (premise,pc) =
       if sub then (``fullBlock021 T m ex``,``0x13df66w:word64``)
       else (``fullBlock021 F m ex``,``0x13d836w:word64``)
     val known = REWRITE_RULE [fullBlock021_def] (ASSUME premise)
     val bytes = CONJUNCTS (SIMP_RULE (srw_ss()) [jumpBytes021_def] (CONJUNCT2 known))
     val read2 = EVAL ``readLE021 2 mem addr``
     val fetch = SIMP_CONV (srw_ss() ++ WORD_GROUND_ss)
       (fetchBytes021_def :: read2 :: LET_THM :: bytes) ``fetchBytes021 m ex ^pc``
     val word = rand (rhs (concl fetch))
 in [DISCH_ALL (CONJUNCT1 known), DISCH_ALL fetch, EVAL ``jalZero021 ^pc ^word``] end;

val _ = solve "jal_execution"
 (Cases >> rpt gen_tac >> strip_tac >>
  fs (entry_pc021_def :: jumpRewrite true @ jumpRewrite false) >>
  simp [jalExecL3021_def, EVAL “Decode 0x98d2806fw”, EVAL “Decode 0xa5c2806fw”,
        jalL3021_def, jalPostL3021_def, dfn'JAL_def, LET_THM,
        branchTo_def, write'GPR_def, write'NextFetch_def,
        EVAL “jalZero021 0x13d836w 0x98d2806fw”,
        EVAL “jalZero021 0x13df66w 0xa5c2806fw”] >>
  fs [NextFetch_def, PC_def, GPR_def, gpr_def, combinTheory.UPDATE_def]);
