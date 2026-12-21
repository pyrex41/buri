val edgeUnique=prove(“∀y a b. sc_edges y a ∧ sc_edges y b ⇒ a=b”,simp [sc_edges_def] >> metis_tac [uniqueU]);
val nextExact=REWRITE_RULE [item_def,enc_def] nextU;
val alignedRow=align rowSpec (SPEC_ALL clean);
val rowU=prove(“∀p root keys r d w seen. specWF p ⇒
 callU P (of_string "cc.rows") [wireU p;wireU root;wireU keys;wireU r;wireU d;wireU w;VBool seen]
 (VBool (sc_rows p root keys r d w seen))”,
 simp [of_string_def] >> ho_match_mp_tac sc_rows_ind >>
 rpt conj_tac >> rpt gen_tac >> rpt strip_tac >> irule alignedRow >>
 simp (sc_rows_def::short) >> rw [] >> gvs [] >> TRY (drule_all choiceU >> strip_tac) >> TRY (metis_tac [nextExact] >> NO_TAC) >> eq_tac >> strip_tac >> gvs [] >> metis_tac [choiceU,nextExact,uniqueU,edgeUnique]);
