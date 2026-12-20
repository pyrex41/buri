val outside_write = prove(
 “!a p m v. 8 <= w2n (p - a) ==> storeLE021 SOME m a v p = m p”,
 rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs []);

val keep_stub = prove(
 “!m ex a v. stubInput021 m ex /\ stubLayout021 a ==>
   stubInput021 (storeLE021 SOME m a v) ex”,
 simp [stubInput021_def,stubLayout021_def] >> rpt strip_tac >>
 simp [outside_write]);
