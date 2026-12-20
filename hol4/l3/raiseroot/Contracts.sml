Definition raiseRootBytes021_def:
 raiseRootBytes021 : (word64 # word8) list =
   [(0x1c528w,0x2cw);(0x1c529w,0x00w);
    (0x1c52aw,0x22w);(0x1c52bw,0x85w);
    (0x1c52cw,0x97w);(0x1c52dw,0x50w);
    (0x1c52ew,0xffw);(0x1c52fw,0xffw);
    (0x1c530w,0xe7w);(0x1c531w,0x80w);
    (0x1c532w,0x40w);(0x1c533w,0xb9w)]
End

Definition raiseRootCode021_def:
 raiseRootCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) raiseRootBytes021
End

val goals = [
 ("raise_root", “!m ex regs st vm saved.
    raiseRootCode021 m ex /\
    regs 8 = vm /\
    readLE021 8 m (regs 2 + 8w) = SOME saved /\
    bareStateL3021 m regs 0x1c528w st ==>
    let post = FUNPOW Next 4 st in
    bareStateL3021 m
      ((11 =+ (regs 2 + 8w)) ((10 =+ vm) ((1 =+ 0x1c534w) regs)))
      0x110c0w post /\
    hostFrameL3021 st post /\
    (!p. post.MEM8 p = st.MEM8 p)”),
 ("raise_root_witness", “!vm saved.
    ?regs m ex st.
      regs 8 = vm /\
      readLE021 8 m (regs 2 + 8w) = SOME saved /\
      raiseRootCode021 m ex /\
      bareStateL3021 m regs 0x1c528w st /\
      ~st.done”)
];
