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
val _ = solve "installed_wrong_count"
 (Cases >> rpt gen_tac >> strip_tac >>
  simp (byteArity021_def::entry_pc021_def::LET_THM::(addSteps @ subSteps)));

fun installedTac sub =
 let val ok = Q.SPECL [`(regs:num -> word64) 18`,`y:word64`]
                       (if sub then fnSubOk else fnAddOk)
              |> SIMP_RULE (srw_ss()) []
     val steps = fnAlign::fnTags::(if sub then subSteps else addSteps)
 in rpt gen_tac >>
    simp[frame021_def,byteFunction021_def,entry_pc021_def,LET_THM] >> strip_tac >>
    Cases_on `3w && regs 18 = 0w` >> Cases_on `3w && y = 0w` >>
    simp steps >>
    assume_tac ok >> imp_res_tac fnTagOut >>
    Cases_on (if sub then `fit021 (value021 T (regs 18) y)`
              else `fit021 (value021 F (regs 18) y)`) >>
    fs steps
 end;
val _ = solve "installed_function"
 (Cases >- installedTac true >> installedTac false);
