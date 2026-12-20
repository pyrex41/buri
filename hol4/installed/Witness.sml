val _ = solve "installed_witness"
  (rpt gen_tac >>
   map_every qexists_tac [
    `λa:word64. if w2n a < 8 then SOME (w2w (ret >>> (8 * w2n a)):word8)
                else if 24 <= w2n a /\ w2n a < 32 then SOME (w2w (y >>> (8 * (w2n a - 24))):word8)
                else ALOOKUP (if sub then bytesSub021 else bytesAdd021) a`,
    `λa:word64. 32 <= w2n a`,
    `λi:num. if i = 12 then 2w else if i = 18 then 28w else 0w:word64`] >>
   Cases_on `sub` >> EVAL_TAC >> blastLib.BBLAST_TAC);
