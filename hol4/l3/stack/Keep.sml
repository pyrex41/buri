val stack_live = prove(
 “!sp ex vm fp m mem x y. stackLayout021 ex vm fp sp ==>
    !p. stackLive021 ex vm fp p ==>
      stackMem021 SOME m sp x y p = m p /\ stackMem021 I mem sp x y p = mem p”,
 rewrite_tac [stackMem021_def] >> rpt strip_tac >> metis_tac [stack_keep]);
