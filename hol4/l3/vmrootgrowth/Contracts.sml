(* Locked vm_root bytes [0x110e2,0x110f0), ELF sha256 verified against v0.21 lock. *)
Definition vmRootGrowthBytes021_def:
 vmRootGrowthBytes021 : (word64 # word8) list =
   [(0x110e2w,0x19w);(0x110e3w,0xe3w);
    (0x110e4w,0x13w);(0x110e5w,0x07w);(0x110e6w,0x00w);(0x110e7w,0x04w);
    (0x110e8w,0xbaw);(0x110e9w,0x84w);
    (0x110eaw,0x06w);(0x110ebw,0x07w);
    (0x110ecw,0xe3w);(0x110edw,0xeew);(0x110eew,0xc4w);(0x110efw,0xfew)]
End

Definition vmRootGrowthCode021_def:
 vmRootGrowthCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) vmRootGrowthBytes021
End

val goals = [
 ("vm_root_growth_init", “!m ex regs st.
    vmRootGrowthCode021 m ex /\ bareStateL3021 m regs 0x110e2w st ==>
    let post = if regs 14 = 0w then FUNPOW Next 2 st else Next st in
    bareStateL3021 m
      (if regs 14 = 0w then ((14 =+ 0x40w) regs) else regs)
      0x110e8w post /\ hostFrameL3021 st post”),
 ("vm_root_growth_step", “!m ex regs st.
    vmRootGrowthCode021 m ex /\ bareStateL3021 m regs 0x110e8w st ==>
    let old = regs 14 in
    let doubled = old << 1 in
    let post = FUNPOW Next 3 st in
    bareStateL3021 m ((14 =+ doubled) ((9 =+ old) regs))
      (if old <+ regs 12 then 0x110e8w else 0x110f0w) post /\
    hostFrameL3021 st post /\ (!p. post.MEM8 p = st.MEM8 p)”),
 ("vm_root_growth_bounded", “!m ex regs st (n:num) (cap:num) (target:num).
    vmRootGrowthCode021 m ex /\ n <> 0 /\ w2n (regs 14) = cap /\ w2n (regs 12) = target /\
    (!i. i + 1 < n ==> cap * 2 ** i < target) /\
    target <= cap * 2 ** (n - 1) /\
    (!i. i <= n ==> cap * 2 ** i < 2 ** 64) /\
    bareStateL3021 m regs 0x110e8w st ==>
    let post = FUNPOW Next (3 * n) st in
    bareStateL3021 m
      ((14 =+ n2w (cap * 2 ** n))
       ((9 =+ n2w (cap * 2 ** (n - 1))) regs)) 0x110f0w post /\
    hostFrameL3021 st post /\ (!p. post.MEM8 p = st.MEM8 p)”),
 ("vm_root_growth_witness", “?m ex regs st.
    vmRootGrowthCode021 m ex /\ bareStateL3021 m regs 0x110e2w st /\
    regs 14 = 0w /\ regs 12 = 65w /\ ~st.done”)
 ,("vm_root_growth_bounded_witness", “?m ex regs st.
    vmRootGrowthCode021 m ex /\ 2 <> 0 /\
    w2n (regs 14) = 64 /\ w2n (regs 12) = 65 /\ regs 13 = 64w /\
    (!i. i + 1 < 2 ==> 64 * 2 ** i < 65) /\
    65 <= 64 * 2 ** (2 - 1) /\
    (!i. i <= 2 ==> 64 * 2 ** i < 2 ** 64) /\
    bareStateL3021 m regs 0x110e8w st /\ ~st.done”)
];
