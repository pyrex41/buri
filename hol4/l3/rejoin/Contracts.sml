Definition returnEntry021_def:
 returnEntry021 sub m ex regs saved hp st <=>
   epilogueCode021 m ex /\ epilogueFrame021 m (regs 2) saved 0x661a0w /\
   epilogueLayout021 (regs 2) (regs 8 + 968w) /\ bareStateL3021 m regs 0x1da72w st /\
   regs 8 = regs 9 /\ regs 9 && 7w = 0w /\ regs 18 = entry_pc021 sub + 254w /\
   readLE021 8 m (regs 9) = SOME hp /\ resumeCode021 m ex /\
   EVERY (λp. 4 <= w2n (p - (regs 8 + 968w)))
     [0x661a0w;0x661a1w;0x661a2w;0x661a3w;0x661a4w;0x661a5w;
      0x661a6w;0x661a7w;0x661a8w;0x661a9w;0x661aaw;0x661abw]
End

val goals = [
 ("return_dispatch", “!sub m ex regs saved hp st.
   returnEntry021 sub m ex regs saved hp st ==>
   let cleared = (regs 10 = 26w) in
   let post = FUNPOW Next (if cleared then 8 else 9) st in
   let m' = clear32_021 SOME m (regs 8 + 968w) in
   let restored = (2 =+ (regs 2 + 16w)) ((8 =+ saved) ((1 =+ 0x661a0w) regs)) in
   bareStateL3021 m' (resumeRegs021 restored hp)
     (if cleared then 0x66182w else entry_pc021 sub + 254w) post /\
   GPR 10w post = regs 10 /\ GPR 19w post = hp /\
   post.MEM8 = clear32_021 I st.MEM8 (regs 8 + 968w) /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("dispatch_witness", “!sub saved hp result. ?m ex regs st.
   returnEntry021 sub m ex regs saved hp st /\ regs 10 = result /\ ~st.done”)
];
