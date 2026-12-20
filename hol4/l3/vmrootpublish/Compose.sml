val publish_execution = prove(
 “!m ex r st. (vmRootPublishCode021 m ex /\
   bareStateL3021 m r 0x1110ew st /\
   (r 8 + 0x138w) && 7w = 0w /\ (r 8 + 0x140w) && 7w = 0w /\ (r 10 + (r 13 << 3)) && 7w = 0w /\
   0x1111e <= w2n (r 8 + 0x138w) /\ 0x1111e <= w2n (r 8 + 0x140w) /\
   0x1111e <= w2n (r 10 + (r 13 << 3))) ==>
   let post = FUNPOW Next 5 st in
   bareStateL3021 (storeLE021 SOME (storeLE021 SOME (storeLE021 SOME m (r 8 + 0x138w) (r 10)) (r 8 + 0x140w) (r 12)) (r 10 + (r 13 << 3)) (r 18)) ((10 =+ (r 10 + (r 13 << 3))) ((13 =+ (r 13 << 3)) r)) 0x1111ew post /\
   post.MEM8 = storeLE021 I (storeLE021 I (storeLE021 I st.MEM8 (r 8 + 0x138w) (r 10)) (r 8 + 0x140w) (r 12)) (r 10 + (r 13 << 3)) (r 18) /\
   vmRootHostFrame021 st post”,
 rpt gen_tac >> strip_tac >>
 drule_all pub_first >> strip_tac >>
 `vmRootPublishCode021 (storeLE021 SOME m (r 8 + 312w) (r 10)) ex` by
   (irule pub_preserve >> simp []) >>
 drule_all pub_second >> strip_tac >>
 `vmRootPublishCode021 (storeLE021 SOME (storeLE021 SOME m (r 8 + 312w) (r 10)) (r 8 + 320w) (r 12)) ex` by
   (irule pub_preserve >> simp []) >>
 drule_all pub_shift >> strip_tac >> drule_all pub_add >> strip_tac >>
 qpat_assum `bareStateL3021 _ _ 0x1111aw _` (fn asm =>
   let val args = snd (strip_comb (concl asm))
   in mp_tac (SPECL [hd args,“ex:word64 -> bool”,List.nth(args,1),List.nth(args,3)] pub_final) end) >>
 impl_tac >- fs [combinTheory.UPDATE_def] >>
 strip_tac >>
 rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“5”,“4”,“3”,“2”,“1”]) >>
 gvs [LET_THM,hostFrameL3021_def,vmRootHostFrame021_def,combinTheory.UPDATE_def]);
