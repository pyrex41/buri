(* run_primitive + 0x10d6. ADDIW x14,x11,0 then C.LI x15,3 and BNE x14,x15. *)
Definition runOpClassBytes021_def:
 runOpClassBytes021 : (word64 # word8) list =
   [(0x1eb56w,0x1bw);(0x1eb57w,0x87w);(0x1eb58w,5w);(0x1eb59w,0w);
    (0x1eb5aw,0x8dw);(0x1eb5bw,0x47w);
    (0x1eb5cw,0x63w);(0x1eb5dw,0x1bw);(0x1eb5ew,0xf7w);(0x1eb5fw,0x26w)]
End

Definition runOpClassCode021_def:
 runOpClassCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) runOpClassBytes021
End

Definition runOpWord021_def:
 runOpWord021 (selector:word64) :word64 = sw2sw ((31 >< 0) selector :word32)
End

val goals = [
 ("op_sext", “!m ex regs st.
   runOpClassCode021 m ex /\ bareStateL3021 m regs 0x1eb56w st ==>
   bareStateL3021 m ((14 =+ runOpWord021 (regs 11)) regs) 0x1eb5aw (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("op_class", “!m ex regs st.
   runOpClassCode021 m ex /\ bareStateL3021 m regs 0x1eb56w st ==>
   let post = FUNPOW Next 3 st in
   let opword = runOpWord021 (regs 11) in
   bareStateL3021 m ((15 =+ 3w) ((14 =+ opword) regs))
      (if opword = 3w then 0x1eb60w else 0x1edd2w) post /\
   hostFrameL3021 st post”),
 ("op_arithmetic", “!sub m ex regs st.
   runOpClassCode021 m ex /\ bareStateL3021 m regs 0x1eb56w st /\
   regs 11 = (if sub then 1w else 0w) ==>
   let post = FUNPOW Next 3 st in
   bareStateL3021 m ((15 =+ 3w) ((14 =+ regs 11) regs)) 0x1edd2w post /\
   GPR 14w post = (if sub then 1w else 0w) /\ hostFrameL3021 st post”),
 ("op_class_witness", “!regs. ?m ex st.
   runOpClassCode021 m ex /\ bareStateL3021 m regs 0x1eb56w st /\ ~st.done”)
];
