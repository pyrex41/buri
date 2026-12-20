val read8_stable = prove(
 “!m m' vm a v. readLE021 8 m a = SOME v /\
    EVERY (λd. w2n (a + d - vm) < 72) [0w;1w;2w;3w;4w;5w;6w;7w] /\
    (!p b. w2n (p - vm) < 72 /\ m p = SOME b ==> m' p = SOME b) ==>
    readLE021 8 m' a = SOME v”,
 rpt gen_tac >> strip_tac >>
 fs [EVAL “readLE021 8 m a”] >>
 Cases_on ‘m a’ >> fs [] >>
 Cases_on ‘m (a + 1w)’ >> fs [] >>
 Cases_on ‘m (a + 2w)’ >> fs [] >>
 Cases_on ‘m (a + 3w)’ >> fs [] >>
 Cases_on ‘m (a + 4w)’ >> fs [] >>
 Cases_on ‘m (a + 5w)’ >> fs [] >>
 Cases_on ‘m (a + 6w)’ >> fs [] >>
 Cases_on ‘m (a + 7w)’ >> gvs [] >>
 qpat_x_assum ‘!p b. _’ (fn th => imp_res_tac th) >> simp []);

val operands_stable = solve "operands_stable"
 (rpt gen_tac >> rewrite_tac [runOperands021_def] >> strip_tac >>
  rpt conj_tac >> match_mp_tac read8_stable >>
  map_every qexists_tac [`m`,`vm`] >> simp []);
