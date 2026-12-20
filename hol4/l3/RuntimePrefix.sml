val installed_prefix_byte = prove(
 “!image m ex n prefix p.
    helperImage021 image m ex /\ TAKE n image = prefix /\ n <= 8190 /\
    w2n (p - 0x1da80w) < n ==>
    m p = SOME (EL (w2n (p - 0x1da80w)) prefix) /\ ex p”,
 rpt gen_tac >> rewrite_tac [helperImage021_def] >> strip_tac >>
 `w2n (p - 0x1da80w) < 8190` by decide_tac >>
 qpat_x_assum `!p. _` (mp_tac o Q.SPEC `p`) >>
 qpat_x_assum `TAKE n image = _` (fn th => once_rewrite_tac [GSYM th]) >>
 simp [EL_TAKE]);

fun prefixBytes start count prefix =
 MAP_EVERY (fn i =>
   let val pc = wordsSyntax.mk_word(Arbnum.fromInt (0x1da80+i), Arbnum.fromInt 64)
       val n = numSyntax.term_of_int (start+count)
   in mp_tac (Q.SPECL [`image`,`m`,`ex`,`^n`,`^prefix`,`^pc`] installed_prefix_byte) end)
   (List.tabulate(count,fn i => start+i));
