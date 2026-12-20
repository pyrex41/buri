Definition runSelectorBytes021_def:
 runSelectorBytes021 : (word64 # word8) list =
   [(0x1da94w,0x63w);(0x1da95w,0x74w);(0x1da96w,0xb6w);(0x1da97w,0x00w);
    (0x1da98w,0x6fw);(0x1da99w,0x10w);(0x1da9aw,0x20w);(0x1da9bw,0x08w);
    (0x1da9cw,0x13w);(0x1da9dw,0x96w);(0x1da9ew,0x25w);(0x1da9fw,0x00w);
    (0x1daa0w,0x97w);(0x1daa1w,0x06w);(0x1daa2w,0x04w);(0x1daa3w,0x00w);
    (0x1daa4w,0x93w);(0x1daa5w,0x86w);(0x1daa6w,0x06w);(0x1daa7w,0xb0w);
    (0x1daa8w,0x36w);(0x1daa9w,0x96w);(0x1daaaw,0x18w);(0x1daabw,0x42w)]
End

Definition runSelectorCode021_def:
 runSelectorCode021 m ex <=>
    EVERY (λ(p,b). m p = SOME b /\ ex p) runSelectorBytes021
End

Definition runSlot021_def:
 runSlot021 m (i:word64) (raw:word32) <=>
    readLE021 4 m (0x5d5a0w + (i << 2)) = SOME (w2w raw)
End

Definition runSelectorRegs021_def:
 runSelectorRegs021 (regs:num -> word64) (raw:word32) =
    (14 =+ sw2sw raw) ((13 =+ 0x5d5a0w)
      ((12 =+ (0x5d5a0w + (regs 11 << 2))) regs))
End

val goals = [
 ("run_reject", “!m ex regs st.
    runSelectorCode021 m ex /\ bareStateL3021 m regs 0x1da94w st /\
    regs 12 = 148w /\ 149 <= w2n (regs 11) ==>
    let post = FUNPOW Next 2 st in
    bareStateL3021 m regs 0x1eb1aw post /\ hostFrameL3021 st post”),
 ("run_lookup", “!m ex regs st raw.
    runSelectorCode021 m ex /\ bareStateL3021 m regs 0x1da94w st /\
    regs 12 = 148w /\ w2n (regs 11) < 149 /\ runSlot021 m (regs 11) raw ==>
    let post = FUNPOW Next 6 st in
    bareStateL3021 m (runSelectorRegs021 regs raw) 0x1daacw post /\
    hostFrameL3021 st post”),
 ("run_selector_witness", “!regs raw. regs 12 = 148w ==>
    ?m ex st. runSelectorCode021 m ex /\ bareStateL3021 m regs 0x1da94w st /\
       (w2n (regs 11) < 149 ==> runSlot021 m (regs 11) raw) /\ ~st.done”)
];
