val goals = [
 ("vm_root_growth_args_full_count_capacity",
  “!m ex regs st.
    vmRootResourcesCode021 m ex /\ vmRootCode021 m ex /\
    regs 12 = n2w (w2n (regs 14) + 1) /\
    0 < w2n (regs 14) /\ w2n (regs 14) < 2 ** 60 /\
    bareStateL3021 m regs 0x110e2w st ==>
    let count = w2n (regs 14) in
    let post = FUNPOW Next 10 st in
    bareStateL3021 m
      ((1 =+ 0x110fcw)
       ((11 =+ n2w (16 * count))
        ((14 =+ n2w (4 * count)) ((9 =+ n2w (2 * count)) regs))))
      0x4e1eew post /\
    GPR 11w post = n2w (16 * count) /\ GPR 10w post = regs 10 /\
    hostFrameL3021 st post /\ (!p. post.MEM8 p = st.MEM8 p)” ),
 ("vm_root_growth_args_zero_fallback",
  “!m ex regs st.
    vmRootResourcesCode021 m ex /\ vmRootCode021 m ex /\
    regs 14 = 0w /\ regs 12 = 1w /\
    bareStateL3021 m regs 0x110e2w st ==>
    let post = FUNPOW Next 8 st in
    bareStateL3021 m
      ((1 =+ 0x110fcw) ((11 =+ 512w) ((14 =+ 128w) ((9 =+ 64w) regs))))
      0x4e1eew post /\
    GPR 11w post = 512w /\ GPR 10w post = regs 10 /\
    hostFrameL3021 st post /\ (!p. post.MEM8 p = st.MEM8 p)” ),
 ("vm_root_growth_args_safe_input",
  “!cap:word64. 0 < w2n cap /\ w2n cap < 2 ** 60 ==>
    vmRootSafeInput021 cap (n2w (w2n cap + 1)) 1 /\
    vmRootSafeInput021 64w 1w 0” ),
 ("vm_root_growth_args_fallback_witness",
  “?m ex regs st.
    vmRootResourcesCode021 m ex /\ vmRootCode021 m ex /\
    regs 14 = 0w /\ regs 12 = 1w /\
    bareStateL3021 m regs 0x110e2w st /\ ~st.done” ),
 ("vm_root_growth_args_positive_witness",
  “?m ex regs st.
    vmRootResourcesCode021 m ex /\ vmRootCode021 m ex /\
    0 < w2n (regs 14) /\ w2n (regs 14) < 2 ** 60 /\
    regs 12 = n2w (w2n (regs 14) + 1) /\
    bareStateL3021 m regs 0x110e2w st /\ ~st.done” )
];
