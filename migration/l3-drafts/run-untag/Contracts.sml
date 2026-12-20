(* run_primitive offsets 5830..5837. The selector comparison at
   0x1f14e is the next instruction, outside this packet. *)
Definition runUntagBytes021_def:
 runUntagBytes021 : (word64 # word8) list =
   [(0x1f146w,0x09w);(0x1f147w,0x86w);(0x1f148w,0x89w);(0x1f149w,0x45w);
    (0x1f14aw,0x93w);(0x1f14bw,0xd4w);(0x1f14cw,0x2aw);(0x1f14dw,0x40w)]
End

Definition runUntagCode021_def:
 runUntagCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) runUntagBytes021
End

Definition runUntagRegs021_def:
 runUntagRegs021 (regs:num -> word64) =
   (9 =+ word_asr (regs 21) 2) ((11 =+ 2w) ((12 =+ word_asr (regs 12) 2) regs))
End

val goals = [
 ("run_untag", “!m ex regs st.
    runUntagCode021 m ex /\ bareStateL3021 m regs 0x1f146w st ==>
    let post = FUNPOW Next 3 st in
    bareStateL3021 m (runUntagRegs021 regs) 0x1f14ew post /\
    hostFrameL3021 st post”),
 ("run_untag_witness", “!regs. ?m ex st.
    runUntagCode021 m ex /\ bareStateL3021 m regs 0x1f146w st /\ ~st.done”)
];
