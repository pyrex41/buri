(* resume after realloc returns, before the two field publications *)
Definition vmRootResumeBytes021_def:
 vmRootResumeBytes021 : (word64 # word8) list =
  [(0x110few,0x83w);(0x110ffw,0x36w);(0x11100w,0x04w);(0x11101w,0x14w);
   (0x11102w,0x23w);(0x11103w,0x34w);(0x11104w,0x94w);(0x11105w,0x14w);
   (0x11106w,0x13w);(0x11107w,0x86w);(0x11108w,0x16w);(0x11109w,0x00w);
   (0x1110aw,0x11w);(0x1110bw,0xa0w);(0x1110cw,0x19w);(0x1110dw,0xcdw)]
End

Definition vmRootResumeCode021_def:
 vmRootResumeCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) vmRootResumeBytes021
End

Definition vmRootResumeEntry021_def:
 vmRootResumeEntry021 m ex r st <=>
   vmRootResumeCode021 m ex /\ bareStateL3021 m r 0x110few st
End

Definition vmRootResumeMeta021_def:
 vmRootResumeMeta021 (st:riscv_state) (post:riscv_state) <=>
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode
End

val goals = [
 ("vm_root_resume_projection_slice", “
   LENGTH lockedVmRootProjection021 = 148 /\
   TAKE 16 (DROP 62 lockedVmRootProjection021) = MAP SND vmRootResumeBytes021”),
 ("vm_root_resume_count_reload", “!m ex r st count.
   vmRootResumeEntry021 m ex r st /\
   (r 8 + 0x140w) && 7w = 0w /\
   readLE021 8 m (r 8 + 0x140w) = SOME count ==>
   bareStateL3021 m ((13 =+ count) r) 0x11102w (Next st) /\
   (!p. (Next st).MEM8 p = st.MEM8 p) /\
   vmRootResumeMeta021 st (Next st)” ),
 ("vm_root_resume_capacity_store", “!m ex r st.
   vmRootResumeCode021 m ex /\ (r 8 + 0x148w) && 7w = 0w /\
   (w2n (r 8 + 0x148w) + 8 <= 0x110fe \/ 0x1110e <= w2n (r 8 + 0x148w)) /\
   bareStateL3021 m r 0x11102w st ==>
   bareStateL3021 (storeLE021 SOME m (r 8 + 0x148w) (r 9)) r 0x11106w (Next st) /\
   vmRootResumeCode021 (storeLE021 SOME m (r 8 + 0x148w) (r 9)) ex /\
   (!p. (Next st).MEM8 p = storeLE021 I st.MEM8 (r 8 + 0x148w) (r 9) p) /\
   vmRootResumeMeta021 st (Next st)” ),
 ("vm_root_resume_modulo_increment", “!m ex r st.
   vmRootResumeCode021 m ex /\ bareStateL3021 m r 0x11106w st ==>
   bareStateL3021 m ((12 =+ (r 13 + 1w)) r) 0x1110aw (Next st) /\
   (!p. (Next st).MEM8 p = st.MEM8 p) /\
   vmRootResumeMeta021 st (Next st)” ),
 ("vm_root_resume_jump", “!m ex r st.
   vmRootResumeCode021 m ex /\ bareStateL3021 m r 0x1110aw st ==>
   bareStateL3021 m r 0x1110ew (Next st) /\
   (!p. (Next st).MEM8 p = st.MEM8 p) /\
   vmRootResumeMeta021 st (Next st)” ),
 ("vm_root_resume_composed", “!m ex r st count.
   vmRootResumeEntry021 m ex r st /\
   (r 8 + 0x140w) && 7w = 0w /\ (r 8 + 0x148w) && 7w = 0w /\
   (w2n (r 8 + 0x148w) + 8 <= 0x110fe \/ 0x1110e <= w2n (r 8 + 0x148w)) /\
   readLE021 8 m (r 8 + 0x140w) = SOME count ==>
   let post = FUNPOW Next 4 st in
   bareStateL3021 (storeLE021 SOME m (r 8 + 0x148w) (r 9))
     ((12 =+ (count + 1w)) ((13 =+ count) r)) 0x1110ew post /\
   vmRootResumeCode021 (storeLE021 SOME m (r 8 + 0x148w) (r 9)) ex /\
   (!p. post.MEM8 p = storeLE021 I st.MEM8 (r 8 + 0x148w) (r 9) p) /\
   vmRootResumeMeta021 st post” ),
 ("vm_root_resume_general_witness", “?m ex r st count.
   vmRootResumeEntry021 m ex r st /\
   (r 8 + 0x140w) && 7w = 0w /\ (r 8 + 0x148w) && 7w = 0w /\
   (w2n (r 8 + 0x148w) + 8 <= 0x110fe \/ 0x1110e <= w2n (r 8 + 0x148w)) /\
   readLE021 8 m (r 8 + 0x140w) = SOME count” )
];
