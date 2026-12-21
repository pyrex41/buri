Definition rootGrowthLoaded021_def:
 rootGrowthLoaded021 m ex r st <=>
   vmRootResourcesCode021 m ex /\ vmRootCode021 m ex /\
   allocatorReallocEntryCode021 m ex /\ allocatorGuardCode021 m ex /\
   bareStateL3021 m r 0x110e2w st
End
Definition rootGrowthFull021_def:
 rootGrowthFull021 m ex r st floor <=>
   rootGrowthLoaded021 m ex r st /\ r 10 <> 0w /\
   (r 2) && 0x0fw = 0w /\ w2n (r 2) >= 0x50 /\
   (0x4e232 <= w2n (r 2 - 0x50w) \/ w2n (r 2) <= 0x4e1f6) /\
   0 < w2n (r 14) /\ r 12 = n2w (w2n (r 14) + 1) /\
   vmRootResourceInvariant021 floor (w2n (r 14)) (w2n (r 14))
End
val goals = [
 ("root_growth_nonnull_guard", “!m ex r st floor.
   rootGrowthFull021 m ex r st floor ==>
   let c = w2n (r 14) in
   let a = (6 =+ 0x4e1eew) ((1 =+ 0x110fcw) ((11 =+ n2w (16*c))
     ((14 =+ n2w (4*c)) ((9 =+ n2w (2*c)) r)))) in
   let post = FUNPOW Next 27 st in
   bareStateL3021 (allocatorGuardSavedMem021 m a) (allocatorGuardRegs021 a)
     (if 16*c < 2 ** 63 - 4097 then 0x4e232w else 0x4e216w) post /\
   (!p. post.MEM8 p = allocatorGuardSavedTotalMem021 st a p) /\
   GPR 1w post = 0x110fcw /\ GPR 10w post = r 10 /\
   w2n (GPR 11w post) = 16*c /\ post.done = st.done /\
   post.procID = st.procID /\ post.c_ExitCode = st.c_ExitCode /\
   (PC post = 0x4e232w <=> vmRootRequestGuardArithmetic021 (GPR 11w post)) /\
   (PC post = 0x4e232w ==> vmRootResourceInvariant021 floor (c+1) (2*c))”),
 ("root_growth_zero_to_malloc", “!m ex r st.
   rootGrowthLoaded021 m ex r st /\ r 10 = 0w /\ r 14 = 0w /\ r 12 = 1w ==>
   let post = FUNPOW Next 14 st in
   bareStateL3021 m ((6 =+ 0x4d22aw) ((10 =+ 512w) ((1 =+ 0x110fcw)
     ((11 =+ 512w) ((14 =+ 128w) ((9 =+ 64w) r)))))) 0x4d64ew post /\
   GPR 1w post = 0x110fcw /\ GPR 10w post = 512w /\
   hostFrameL3021 st post /\ (!p. post.MEM8 p = st.MEM8 p)”),
 ("root_growth_full_witnesses", “!c:num. 0 < c /\ c < 2 ** 60 ==>
   ?m ex r st. rootGrowthFull021 m ex r st 0 /\ w2n (r 14) = c /\ ~st.done”),
 ("root_growth_zero_witness", “?m ex r st.
   rootGrowthLoaded021 m ex r st /\ r 10 = 0w /\ r 14 = 0w /\ r 12 = 1w /\ ~st.done”)
];
