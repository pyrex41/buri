(* vm_root at 0x1110e..0x1111e from the locked v0.21 ELF. *)
Definition vmRootPublishBytes021_def:
 vmRootPublishBytes021 : (word64 # word8) list =
   [(0x1110ew,0x23w);(0x1110fw,0x3cw);(0x11110w,0xa4w);(0x11111w,0x12w);
    (0x11112w,0x23w);(0x11113w,0x30w);(0x11114w,0xc4w);(0x11115w,0x14w);
    (0x11116w,0x8ew);(0x11117w,0x06w);
    (0x11118w,0x36w);(0x11119w,0x95w);
    (0x1111aw,0x23w);(0x1111bw,0x30w);(0x1111cw,0x25w);(0x1111dw,0x01w)]
End
Definition vmRootPublishCode021_def:
 vmRootPublishCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) vmRootPublishBytes021
End
Definition vmRootHostFrame021_def:
 vmRootHostFrame021 (st:riscv_state) (post:riscv_state) <=>
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode /\
   (MCSR post).mtohost = (MCSR st).mtohost
End

Definition vmRootPublishMap021_def:
 vmRootPublishMap021 m r =
   storeLE021 SOME (storeLE021 SOME (storeLE021 SOME m
      (r 8 + 0x138w) (r 10)) (r 8 + 0x140w) (r 12))
      (r 10 + (r 13 << 3)) (r 18)
End
Definition vmRootLiveRegs021_def:
 vmRootLiveRegs021 n =
   if n = 8 then 0x20000w else if n = 10 then 0x30000w else
   if n = 12 then 5w else if n = 13 then 4w else
   if n = 18 then 0x1234w else 0w
End
Definition vmRootPriorMemory021_def:
 vmRootPriorMemory021 m base count =
   FOLDL (\mem i. storeLE021 SOME mem (base + n2w (8 * i)) (n2w (0x100 + i)))
         m (GENLIST I count)
End

Definition vmRootLiveLayout021_def:
 vmRootLiveLayout021 m r cap <=>
   readLE021 8 m (r 8 + 328w) = SOME cap /\
   w2n (r 13) < w2n cap /\ r 12 = r 13 + 1w /\ r 18 <> 0w /\
   w2n (r 8) + 336 < 2 ** 64 /\
   w2n (r 10) + 8 * w2n cap < 2 ** 64 /\
   ((w2n (r 8) + 336 <= w2n (r 10)) \/
    (w2n (r 10) + 8 * w2n cap <= w2n (r 8))) /\
   0x1111e <= w2n (r 8) /\ 0x1111e <= w2n (r 10)
End

val goals = [
 ("vm_root_publish_first", “!m ex r st. vmRootPublishCode021 m ex /\
   (r 8 + 0x138w) && 7w = 0w /\ 0x1111e <= w2n (r 8 + 0x138w) /\ bareStateL3021 m r 0x1110ew st ==>
   bareStateL3021 (storeLE021 SOME m (r 8 + 0x138w) (r 10)) r 0x11112w (Next st) /\
   (Next st).MEM8 = storeLE021 I st.MEM8 (r 8 + 0x138w) (r 10) /\
   vmRootHostFrame021 st (Next st)” ),
 ("vm_root_publish_second", “!m ex r st. vmRootPublishCode021 m ex /\
   (r 8 + 0x140w) && 7w = 0w /\ 0x1111e <= w2n (r 8 + 0x140w) /\ bareStateL3021 m r 0x11112w st ==>
   bareStateL3021 (storeLE021 SOME m (r 8 + 0x140w) (r 12)) r 0x11116w (Next st) /\
   (Next st).MEM8 = storeLE021 I st.MEM8 (r 8 + 0x140w) (r 12) /\
   vmRootHostFrame021 st (Next st)” ),
 ("vm_root_publish_slli", “!m ex r st. vmRootPublishCode021 m ex /\
   bareStateL3021 m r 0x11116w st ==>
   bareStateL3021 m ((13 =+ (r 13 << 3)) r) 0x11118w (Next st) /\
   (!p. (Next st).MEM8 p = st.MEM8 p) /\ hostFrameL3021 st (Next st)” ),
 ("vm_root_publish_add", “!m ex r st. vmRootPublishCode021 m ex /\
   bareStateL3021 m r 0x11118w st ==>
   bareStateL3021 m ((10 =+ (r 10 + r 13)) r) 0x1111aw (Next st) /\
   (!p. (Next st).MEM8 p = st.MEM8 p) /\ hostFrameL3021 st (Next st)” ),
 ("vm_root_publish_final_store", “!m ex r st. vmRootPublishCode021 m ex /\
   r 10 && 7w = 0w /\ 0x1111e <= w2n (r 10) /\ bareStateL3021 m r 0x1111aw st ==>
   bareStateL3021 (storeLE021 SOME m (r 10) (r 18)) r 0x1111ew (Next st) /\
   (Next st).MEM8 = storeLE021 I st.MEM8 (r 10) (r 18) /\
   vmRootHostFrame021 st (Next st)” ),
 ("vm_root_publish_composed", “!m ex r st. (vmRootPublishCode021 m ex /\
   bareStateL3021 m r 0x1110ew st /\
   (r 8 + 0x138w) && 7w = 0w /\ (r 8 + 0x140w) && 7w = 0w /\ (r 10 + (r 13 << 3)) && 7w = 0w /\
   0x1111e <= w2n (r 8 + 0x138w) /\ 0x1111e <= w2n (r 8 + 0x140w) /\
   0x1111e <= w2n (r 10 + (r 13 << 3)) /\
   w2n (r 8 + 0x138w) + 8 < 2 ** 64 /\ w2n (r 8 + 0x140w) + 8 < 2 ** 64 /\
   w2n (r 10 + (r 13 << 3)) + 8 < 2 ** 64 /\
   (r 8 + 0x138w) + 8w <=+ r 8 + 0x140w /\
   (r 8 + 0x140w) + 8w <=+ r 10 + (r 13 << 3)) ==>
   let post = FUNPOW Next 5 st in
   bareStateL3021 (storeLE021 SOME (storeLE021 SOME (storeLE021 SOME m (r 8 + 0x138w) (r 10)) (r 8 + 0x140w) (r 12)) (r 10 + (r 13 << 3)) (r 18)) ((10 =+ (r 10 + (r 13 << 3))) ((13 =+ (r 13 << 3)) r)) 0x1111ew post /\
   post.MEM8 = storeLE021 I (storeLE021 I (storeLE021 I st.MEM8 (r 8 + 0x138w) (r 10)) (r 8 + 0x140w) (r 12)) (r 10 + (r 13 << 3)) (r 18) /\
   readLE021 8 (storeLE021 SOME (storeLE021 SOME (storeLE021 SOME m (r 8 + 0x138w) (r 10)) (r 8 + 0x140w) (r 12)) (r 10 + (r 13 << 3)) (r 18)) (r 8 + 0x138w) = SOME (r 10) /\
   readLE021 8 (storeLE021 SOME (storeLE021 SOME (storeLE021 SOME m (r 8 + 0x138w) (r 10)) (r 8 + 0x140w) (r 12)) (r 10 + (r 13 << 3)) (r 18)) (r 8 + 0x140w) = SOME (r 12) /\
   readLE021 8 (storeLE021 SOME (storeLE021 SOME (storeLE021 SOME m (r 8 + 0x138w) (r 10)) (r 8 + 0x140w) (r 12)) (r 10 + (r 13 << 3)) (r 18)) (r 10 + (r 13 << 3)) = SOME (r 18) /\
   vmRootHostFrame021 st post”),
 ("vm_root_publish_witness", “?r m ex st.
   r = ((12 =+ 5w) ((13 =+ 4w) ((10 =+ 0x30000w) ((8 =+ 0x20000w) (K 0w))))) /\
   vmRootPublishCode021 m ex /\ bareStateL3021 m r 0x1110ew st /\ ~st.done /\
   (r 8 + 0x138w) && 7w = 0w /\ (r 8 + 0x140w) && 7w = 0w /\ r 10 && 7w = 0w /\
   (r 8 + 0x138w) + 8w <=+ r 8 + 0x140w /\
   (r 8 + 0x140w) + 8w <=+ r 10 + (r 13 << 3) /\
   w2n (r 8 + 0x138w) + 8 < 2 ** 64 /\
   w2n (r 8 + 0x140w) + 8 < 2 ** 64 /\
   w2n (r 10 + (r 13 << 3)) + 8 < 2 ** 64 /\
   0x1111e <= w2n (r 8 + 0x138w) /\ 0x1111e <= w2n (r 8 + 0x140w) /\
   0x1111e <= w2n (r 10 + (r 13 << 3))” ),
 ("vm_root_publish_live", “!m ex r st cap. (vmRootPublishCode021 m ex /\
   vmRootLiveLayout021 m r cap /\ bareStateL3021 m r 0x1110ew st /\
   (r 8 + 0x138w) && 7w = 0w /\ (r 8 + 0x140w) && 7w = 0w /\ r 10 && 7w = 0w /\
   (r 10 + (r 13 << 3)) && 7w = 0w /\
   w2n (r 8 + 0x138w) + 8 <= w2n (r 8 + 0x140w) /\
   w2n (r 8 + 0x140w) + 8 <= w2n (r 8) + 328 /\
   (r 8 + 0x138w) + 8w <=+ r 8 + 0x140w /\
   (r 8 + 0x140w) + 8w <=+ r 8 + 328w) ==>
   let post = FUNPOW Next 5 st in
   (!p. w2n (r 10) <= w2n p /\ w2n p < w2n (r 10) + 8 * w2n cap /\
      (w2n p < w2n (r 10) + 8 * w2n (r 13) \/
       w2n (r 10) + 8 * (w2n (r 13) + 1) <= w2n p) ==>
      post.MEM8 p = st.MEM8 p) /\
   (!i. i < w2n cap /\ i <> w2n (r 13) ==>
      readLE021 8 (vmRootPublishMap021 m r) (r 10 + n2w (8 * i)) =
      readLE021 8 m (r 10 + n2w (8 * i))) /\
   readLE021 8 (vmRootPublishMap021 m r) (r 8 + 0x138w) = SOME (r 10) /\
   readLE021 8 (vmRootPublishMap021 m r) (r 8 + 0x140w) = SOME (r 12) /\
   readLE021 8 (vmRootPublishMap021 m r) (r 10 + (r 13 << 3)) = SOME (r 18) /\
   readLE021 8 (vmRootPublishMap021 m r) (r 8 + 328w) = SOME cap /\
   vmRootHostFrame021 st post”),
 ("vm_root_publish_live_witness", “?r m ex st.
   r = vmRootLiveRegs021 /\
   m = storeLE021 SOME (vmRootPriorMemory021 (ALOOKUP vmRootPublishBytes021) 0x30000w 4)
       (r 8 + 328w) 8w /\ ex = K T /\
   vmRootPublishCode021 m ex /\ vmRootLiveLayout021 m r 8w /\
   bareStateL3021 m r 0x1110ew st /\ ~st.done /\
   !i. i < 4 ==> readLE021 8 m (r 10 + n2w (8 * i)) = SOME (n2w (0x100 + i))” )
];
