Definition clear32_021_def:
 clear32_021 (put:word8 -> 'a) (m:word64 -> 'a) a =
   (a =+ put 0w) ((a + 1w =+ put 0w) ((a + 2w =+ put 0w) ((a + 3w =+ put 0w) m)))
End

Definition epilogueBytes021_def:
 epilogueBytes021 : (word64 # word8) list =
   [(0x1da72w,0x23w);(0x1da73w,0x24w);(0x1da74w,0x04w);(0x1da75w,0x3cw);
    (0x1da76w,0xa2w);(0x1da77w,0x60w);(0x1da78w,0x02w);(0x1da79w,0x64w);
    (0x1da7aw,0x41w);(0x1da7bw,0x01w);(0x1da7cw,0x82w);(0x1da7dw,0x80w)]
End

Definition epilogueCode021_def:
 epilogueCode021 m ex <=> EVERY (λ(p,b). m p = SOME b /\ ex p) epilogueBytes021
End

Definition epilogueFrame021_def:
 epilogueFrame021 m sp saved ret <=>
   readLE021 8 m sp = SOME saved /\ readLE021 8 m (sp + 8w) = SOME ret
End

Definition epilogueLayout021_def:
 epilogueLayout021 (sp:word64) (a:word64) <=>
   sp && 7w = 0w /\ a && 7w = 0w /\
   EVERY (λ(p,b). 4 <= w2n (p - a)) epilogueBytes021 /\
   EVERY (λi. 4 <= w2n (sp + i - a))
     [0w;1w;2w;3w;4w;5w;6w;7w;8w;9w;10w;11w;12w;13w;14w;15w]
End

val goals = [
 ("clear_count", “!m ex regs st.
   epilogueCode021 m ex /\ (regs 8 + 968w) && 7w = 0w /\
   bareStateL3021 m regs 0x1da72w st ==>
   bareStateL3021 (clear32_021 SOME m (regs 8 + 968w)) regs 0x1da76w (Next st) /\
   (Next st).MEM8 = clear32_021 I st.MEM8 (regs 8 + 968w) /\
   (Next st).procID = st.procID /\ (Next st).done = st.done /\
   (Next st).c_ExitCode = st.c_ExitCode”),
 ("restore_frame", “!m ex regs saved ret st.
   epilogueCode021 m ex /\ epilogueFrame021 m (regs 2) saved ret /\
   regs 2 && 7w = 0w /\ bareStateL3021 m regs 0x1da76w st ==>
   let post = FUNPOW Next 4 st in
   bareStateL3021 m ((2 =+ (regs 2 + 16w)) ((8 =+ saved) ((1 =+ ret) regs)))
       (ret && ~~~1w) post /\ hostFrameL3021 st post”),
 ("primitive_return", “!m ex regs saved ret st.
   epilogueCode021 m ex /\ epilogueFrame021 m (regs 2) saved ret /\
   epilogueLayout021 (regs 2) (regs 8 + 968w) /\ bareStateL3021 m regs 0x1da72w st ==>
   let post = FUNPOW Next 5 st in
   let m' = clear32_021 SOME m (regs 8 + 968w) in
   bareStateL3021 m' ((2 =+ (regs 2 + 16w)) ((8 =+ saved) ((1 =+ ret) regs)))
       (ret && ~~~1w) post /\ GPR 10w post = regs 10 /\
   epilogueCode021 m' ex /\ epilogueFrame021 m' (regs 2) saved ret /\
   post.MEM8 = clear32_021 I st.MEM8 (regs 8 + 968w) /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("return_witness", “!saved ret result. ?m ex regs st.
   epilogueCode021 m ex /\ epilogueFrame021 m (regs 2) saved ret /\
   epilogueLayout021 (regs 2) (regs 8 + 968w) /\ bareStateL3021 m regs 0x1da72w st /\
   regs 10 = result /\ ~st.done”)
];
