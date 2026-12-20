(* sj_primitive at 0x1da64 through the JALR at 0x1da6e. *)
Definition enterBytes021_def:
 enterBytes021 : (word64 # word8) list =
   [(0x1da64w,0x23w);(0x1da65w,0x24w);(0x1da66w,0xa4w);(0x1da67w,0x3cw);
    (0x1da68w,0x22w);(0x1da69w,0x85w);
    (0x1da6aw,0x97w);(0x1da6bw,0w);(0x1da6cw,0w);(0x1da6dw,0w);
    (0x1da6ew,0xe7w);(0x1da6fw,0x80w);(0x1da70w,0x60w);(0x1da71w,1w)]
End

Definition enterCode021_def:
 enterCode021 m ex <=> EVERY (λ(p,b). m p = SOME b /\ ex p) enterBytes021
End

Definition enterLayout021_def:
 enterLayout021 (sp:word64) (a:word64) <=>
   a && 7w = 0w /\
   EVERY (λ(p,b). 4 <= w2n (p - a)) enterBytes021 /\
   EVERY (λi. 4 <= w2n (sp + i - a))
     [0w;1w;2w;3w;4w;5w;6w;7w;8w;9w;10w;11w;12w;13w;14w;15w]
End

Definition publish32_021_def:
 publish32_021 (put:word8 -> 'a) (m:word64 -> 'a) a (v:word64) =
   (a =+ put ((7 >< 0) v)) ((a + 1w =+ put ((15 >< 8) v))
   ((a + 2w =+ put ((23 >< 16) v)) ((a + 3w =+ put ((31 >< 24) v)) m)))
End

val goals = [
 ("publish_count", “!m ex regs st.
   enterCode021 m ex /\ enterLayout021 (regs 2) (regs 8 + 968w) /\
   bareStateL3021 m regs 0x1da64w st ==>
   let a = regs 8 + 968w in
   let m' = publish32_021 SOME m a (regs 10) in
   bareStateL3021 m' regs 0x1da68w (Next st) /\ enterCode021 m' ex /\
   (Next st).MEM8 = publish32_021 I st.MEM8 a (regs 10) /\
   (Next st).procID = st.procID /\ (Next st).done = st.done /\
   (Next st).c_ExitCode = st.c_ExitCode”),
 ("enter_steps", “!m ex regs st.
   enterCode021 m ex /\ bareStateL3021 m regs 0x1da68w st ==>
   let post = FUNPOW Next 3 st in
   bareStateL3021 m ((1 =+ 0x1da72w) ((10 =+ regs 8) regs)) 0x1da80w post /\
   hostFrameL3021 st post”),
 ("primitive_enter", “!m ex regs st.
   enterCode021 m ex /\ enterLayout021 (regs 2) (regs 8 + 968w) /\
   bareStateL3021 m regs 0x1da64w st ==>
   let a = regs 8 + 968w in
   let m' = publish32_021 SOME m a (regs 10) in
   let post = FUNPOW Next 4 st in
   bareStateL3021 m' ((1 =+ 0x1da72w) ((10 =+ regs 8) regs)) 0x1da80w post /\
   GPR 1w post = 0x1da72w /\ GPR 10w post = regs 8 /\ GPR 11w post = regs 11 /\
   enterCode021 m' ex /\ readLE021 4 m' a = SOME (regs 10 && 0xffffffffw) /\
   readLE021 8 m' (regs 2) = readLE021 8 m (regs 2) /\
   readLE021 8 m' (regs 2 + 8w) = readLE021 8 m (regs 2 + 8w) /\
   (!p. 4 <= w2n (p - a) ==> m' p = m p /\ post.MEM8 p = st.MEM8 p) /\
   post.MEM8 = publish32_021 I st.MEM8 a (regs 10) /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("enter_witness", “!count selector. ?m ex regs st.
   enterCode021 m ex /\ enterLayout021 (regs 2) (regs 8 + 968w) /\
   bareStateL3021 m regs 0x1da64w st /\ regs 10 = count /\ regs 11 = selector /\ ~st.done”)
];
