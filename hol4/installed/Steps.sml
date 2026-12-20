val _ = numLib.prefer_num();
val runSteps =
 let val (zero,suc) = CONJ_PAIR byteRun021_def
     fun at n = CONV_RULE (LAND_CONV
       (RATOR_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV EVAL))))))
       (Q.SPEC `^(numSyntax.term_of_int n)` (Q.GEN `n` (SPEC_ALL suc)))
 in zero :: List.tabulate (18,at) end;

fun decodeSite fetch =
 let val (req,word) = dest_eq (concl fetch)
     val pc = rand req and ins = rand word
 in [DISCH_ALL fetch,EVAL ``rv_step mem ^ins ^pc regs``] end;
fun rewrites sub = runSteps @ List.concat (map decodeSite (installedFetch sub));
val addSteps = rewrites false;
val subSteps = rewrites true;
