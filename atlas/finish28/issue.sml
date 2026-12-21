(* Replay the same lowering induction with allocation checking as
   the sole additional source condition beyond the raw syntax. *)
val align28=prove(
 “∀p s r d. allocationWF p ∧ specOnline p s r d ⇒ alignedRowsO p r d”,
 rpt gen_tac >> strip_tac >> ‘specWF p’ by metis_tac [admissible28] >>
 sg gen27 >| [strong27,finish28] >|
 [hd first27,List.nth(first27,1),doneLam27,effect27,yes27 >> select27,no27 >> select27,
  open27,enter27,ALL_TAC,nil27,more27] >>
 shape27 >> changed27 >> getNode27 >> (closeQuote27 ORELSE closeView27));
val issue28=prove(
 “∀p s. allocationWF p ⇒ ∃r d. (∀a b. specOnline p s a b ⇔ a=r ∧ b=d) ∧ specCheck p s r d”,
 rpt gen_tac >> strip_tac >> ‘specWF p’ by metis_tac [admissible28] >>
 mp_tac (Q.SPECL [‘p’,‘s’] rawTotal28) >> simp [] >> strip_tac >>
 qexistsl_tac [‘r’,‘d’] >> simp [check28] >> metis_tac [align28]);
