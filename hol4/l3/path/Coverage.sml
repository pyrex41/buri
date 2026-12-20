val coverageSteps =
 let val (zero,suc) = CONJ_PAIR covered021_def
     fun at n = CONV_RULE (LAND_CONV
       (RATOR_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV EVAL)))))))
       (Q.SPEC `^(numSyntax.term_of_int n)` (Q.GEN `n` (SPEC_ALL suc)))
 in zero :: List.tabulate (16,at) end;

fun coverageTac sub =
 let val ok = Q.SPECL [`(regs:num -> word64) 18`,`y:word64`]
                       (if sub then fnSubOk else fnAddOk)
              |> SIMP_RULE (srw_ss()) []
     val steps = [fnAlign,fnTags,bodyPC021_def,entry_pc021_def,countRegsL3021_def] @
                 coverageSteps @ (if sub then subSteps else addSteps)
 in rpt gen_tac >>
    simp[fullBlock021_def,frame021_def,arithmeticStepsL3021_def,entry_pc021_def,LET_THM] >>
    strip_tac >>
    Cases_on `3w && regs 18 = 0w` >> Cases_on `3w && y = 0w` >>
    simp steps >>
    assume_tac ok >>
    Cases_on (if sub then `fit021 (value021 T (regs 18) y)`
              else `fit021 (value021 F (regs 18) y)`) >>
    fs steps
 end;
val covered = solve "body_covered"
 (Cases >- coverageTac true >> coverageTac false);
