Definition stubInput021_def:
 stubInput021 (m:word64 -> word8 option) ex <=>
   EVERY (λ(a,b). m a = SOME b /\ ex a)
     [(0x66196w,0x26w);(0x66197w,0x85w);
      (0x66198w,0x23w);(0x66199w,0xb0w);(0x6619aw,0x34w);(0x6619bw,1w);
      (0x6619cw,0xefw);(0x6619dw,0x70w);(0x6619ew,0x5bw);(0x6619fw,0x8aw)]
End

Definition stubLayout021_def:
 stubLayout021 (vm:word64) <=>
   vm && 7w = 0w /\
   EVERY (λp. 8 <= w2n (p - vm))
     [0x66196w;0x66197w;0x66198w;0x66199w;0x6619aw;
      0x6619bw;0x6619cw;0x6619dw;0x6619ew;0x6619fw]
End

val goals = [
 ("stub_call", “!m ex regs st.
   stubInput021 m ex /\ stubLayout021 (regs 9) /\ bareStateL3021 m regs 0x66196w st ==>
   let post = FUNPOW Next 3 st in
   let m' = storeLE021 SOME m (regs 9) (regs 19) in
   bareStateL3021 m' ((1 =+ 0x661a0w) ((10 =+ regs 9) regs)) 0x1da40w post /\
   stubInput021 m' ex /\ post.MEM8 = storeLE021 I st.MEM8 (regs 9) (regs 19) /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("stub_witness", “!hp selector link. ?m ex regs st.
   stubInput021 m ex /\ stubLayout021 (regs 9) /\ bareStateL3021 m regs 0x66196w st /\
   regs 19 = hp /\ regs 11 = selector /\ regs 18 = link /\ ~st.done”)
];
