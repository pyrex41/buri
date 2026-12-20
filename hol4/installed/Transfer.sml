val _ = solve "block_witness"
 (gen_tac >>
  map_every qexists_tac
   [`ALOOKUP (jumpBytes021 sub ++ (if sub then bytesSub021 else bytesAdd021))`,`K T`] >>
  Cases_on `sub` >> EVAL_TAC);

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

val _ = solve "count_transfer"
 (Cases >> rpt gen_tac >> strip_tac >>
  simp (countTransfer021_def::entry_pc021_def::LET_THM::
        (jumpRewrite true @ jumpRewrite false @ addSteps @ subSteps)) >>
  TRY (simp[FUN_EQ_THM] >> rw[] >> gvs[]));
