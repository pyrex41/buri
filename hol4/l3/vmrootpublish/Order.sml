val pub_order = prove(
 “!a b:word64. w2n a + 8 < 2 ** 64 /\ a + 8w <=+ b ==> w2n a < w2n b”,
 PURE_REWRITE_TAC [WORD_LS,word_add_def,w2n_n2w] >> rpt gen_tac >> strip_tac >> fs [LESS_MOD] >>
 imp_res_tac LESS_MOD >> fs [] >> decide_tac);
val pub_three = prove(
 “!a b c:word64.
    w2n a + 8 < 2 ** 64 /\ w2n b + 8 < 2 ** 64 /\
    a + 8w <=+ b /\ b + 8w <=+ c ==>
    a <> b /\ b <> c /\ a <> c”,
 rpt gen_tac >> strip_tac >>
 `w2n a < w2n b` by metis_tac [pub_order] >>
 `w2n b < w2n c` by metis_tac [pub_order] >>
 rpt conj_tac >> strip_tac >> gvs [] >> decide_tac);
