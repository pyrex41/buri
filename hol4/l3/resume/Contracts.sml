Definition resumeCode021_def:
 resumeCode021 (m:word64 -> word8 option) ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p)
    [(0x661a0w,0x83w);(0x661a1w,0xb9w);(0x661a2w,4w);(0x661a3w,0w);
     (0x661a4w,0x69w);(0x661a5w,0x43w);
     (0x661a6w,0xe3w);(0x661a7w,0x0ew);(0x661a8w,0x65w);(0x661a9w,0xfcw);
     (0x661aaw,2w);(0x661abw,0x89w)]
End

Definition resumeRegs021_def:
 resumeRegs021 regs hp = (6 =+ (26w:word64)) ((19 =+ hp) (regs:num -> word64))
End

val goals = [
 ("resume_stub", “!m ex regs hp st.
   resumeCode021 m ex /\ regs 9 && 7w = 0w /\ readLE021 8 m (regs 9) = SOME hp /\
   bareStateL3021 m regs 0x661a0w st ==>
   let cleared = (regs 10 = 26w) in
   let post = FUNPOW Next (if cleared then 3 else 4) st in
   bareStateL3021 m (resumeRegs021 regs hp)
     (if cleared then 0x66182w else regs 18 && ~~~1w) post /\ hostFrameL3021 st post”),
 ("resume_witness", “!hp result link. ?m ex regs st.
   resumeCode021 m ex /\ regs 9 && 7w = 0w /\ readLE021 8 m (regs 9) = SOME hp /\
   bareStateL3021 m regs 0x661a0w st /\ regs 10 = result /\ regs 18 = link /\ ~st.done”)
];
