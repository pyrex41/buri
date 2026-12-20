val publish_outside = prove(
 “!a p put m v. 4 <= w2n (p - a) ==> publish32_021 put m a v p = m p”,
 rw [publish32_021_def,combinTheory.UPDATE_def] >> gvs []);
