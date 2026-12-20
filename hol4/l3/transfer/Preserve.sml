val store_outside = prove(
 “!a p m v. outsideStore021 a p ==> storeLE021 SOME m a v p = m p”,
 rw [outsideStore021_def,storeLE021_def,combinTheory.UPDATE_def] >> gvs []);

val preserve_inputs = solve "preserve_inputs"
 (rpt gen_tac >> simp [transferInput021_def,isolatedStore021_def,transferBytes021_def] >>
  strip_tac >> simp [store_outside,EVAL “readLE021 8 m a”] >>
  fs [EVAL “readLE021 8 m a”]);
