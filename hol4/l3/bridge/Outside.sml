val bridge_store_outside = prove(
 “!a p put m v. 8 <= w2n (p - a) ==> storeLE021 put m a v p = m p”,
 rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs []);

val call_mem_keep = prove(
 “!ex regs put m y p.
    helperLayout021 ex (regs 8) (regs 9) (regs 2) /\ helperLive021 ex (regs 8) p ==>
    callMem021 put m regs y p = m p”,
 rpt gen_tac >> rewrite_tac [helperLayout021_def] >> strip_tac >>
 qpat_x_assum `!p. _` (mp_tac o Q.SPEC `p`) >>
 simp [] >> strip_tac >>
 simp [callMem021_def,transferMem021_def,bridge_store_outside]);
