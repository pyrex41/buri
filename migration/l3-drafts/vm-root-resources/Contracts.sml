Definition vmRootResourcesBytes021_def:
 vmRootResourcesBytes021 : (word64 # word8) list =
   [(0x110e2w,0x19w);(0x110e3w,0xe3w);
    (0x110e4w,0x13w);(0x110e5w,0x07w);(0x110e6w,0x00w);(0x110e7w,0x04w);
    (0x110e8w,0xbaw);(0x110e9w,0x84w);
    (0x110eaw,0x06w);(0x110ebw,0x07w);
    (0x110ecw,0xe3w);(0x110edw,0xeew);(0x110eew,0xc4w);(0x110efw,0xfew)]
End
Definition vmRootResourcesCode021_def:
 vmRootResourcesCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) vmRootResourcesBytes021
End
Definition vmRootCapacityAt021_def:
 vmRootCapacityAt021 (cap:word64) (i:num) = cap << i
End
Definition vmRootStopAfter021_def:
 vmRootStopAfter021 (cap:word64) (target:word64) (n:num) <=>
   0 < n /\
   (!j:num . j + 1 < n ==> w2n (vmRootCapacityAt021 cap j) < w2n target) /\
   w2n target <= w2n (vmRootCapacityAt021 cap (n - 1))
End
Definition vmRootSafeInput021_def:
 vmRootSafeInput021 (cap:word64) (target:word64) (k:num) <=>
   cap <> 0w /\ w2n target <= w2n cap * 2 ** k /\
   (!j:num . j <= k + 1 ==> w2n cap * 2 ** j < 2 ** 64)
End
val goals = [
 ("vm_root_resource_iterations", “!m ex regs st (n:num).
   vmRootResourcesCode021 m ex /\ bareStateL3021 m regs 0x110e8w st /\
   vmRootStopAfter021 (regs 14) (regs 12) n /\
   (!j:num . j <= n ==> w2n (vmRootCapacityAt021 (regs 14) j) = w2n (regs 14) * 2 ** j) ==>
   let post = FUNPOW Next (3 * n) st in
   let capN = w2n (regs 14) in
   let targetN = w2n (regs 12) in
   bareStateL3021 m
      ((14 =+ n2w (capN * 2 ** n))
       ((9 =+ n2w (capN * 2 ** (n - 1))) regs)) 0x110f0w post /\
   hostFrameL3021 st post /\ targetN <= capN * 2 ** (n - 1) /\
   (n = 1 \/ capN * 2 ** (n - 2) < targetN) /\
   capN * 2 ** n < 2 ** 64”),
 ("vm_root_resource_finite_safe", “!(cap:word64) (target:word64) k.
   vmRootSafeInput021 cap target k ==>
   ?n:num. vmRootStopAfter021 cap target n /\ n <= k + 1 /\
      (!j:num . j <= n ==> w2n (vmRootCapacityAt021 cap j) = w2n cap * 2 ** j)”),
 ("vm_root_resource_iteration_bound", “!(cap:word64) (target:word64) n.
   vmRootStopAfter021 cap target n /\ cap <> 0w /\
   (!j:num . j <= n ==> w2n (vmRootCapacityAt021 cap j) = w2n cap * 2 ** j) ==>
   1 <= n /\ n <= 64”),
 ("vm_root_resource_equal_capacity", “!(cap:word64).
   vmRootStopAfter021 cap cap 1 /\
   vmRootCapacityAt021 cap 0 = cap /\ vmRootCapacityAt021 cap 1 = cap << 1”),
 ("vm_root_resource_zero_target", “!(cap:word64).
   vmRootStopAfter021 cap 0w 1 /\ vmRootCapacityAt021 cap 1 = cap << 1”),
 ("vm_root_resource_zero_capacity_positive_target", “!(target:word64). target <> 0w ==>
   !n:num . ~vmRootStopAfter021 0w target n”),
 ("vm_root_resource_overflow_boundary", “!n:num .
   ~vmRootStopAfter021 0x8000000000000000w 0x8000000000000001w n”),
 ("vm_root_resource_final_double_wrap_boundary", “
   vmRootStopAfter021 0x4000000000000000w 0x4000000000000001w 2 /\
   vmRootCapacityAt021 0x4000000000000000w 1 = 0x8000000000000000w /\
   vmRootCapacityAt021 0x4000000000000000w 2 = 0w /\
   ~vmRootSafeInput021 0x4000000000000000w 0x4000000000000001w 1”),
 ("vm_root_resource_init", “!m ex regs st.
   vmRootResourcesCode021 m ex /\ bareStateL3021 m regs 0x110e2w st ==>
   let post = if regs 14 = 0w then FUNPOW Next 2 st else Next st in
   bareStateL3021 m
     (if regs 14 = 0w then ((14 =+ 64w) regs) else regs) 0x110e8w post /\
   hostFrameL3021 st post”),
 ("vm_root_resource_init_zero_witness", “?m ex regs st.
   vmRootResourcesCode021 m ex /\ regs 14 = 0w /\ regs 12 = 65w /\
   bareStateL3021 m regs 0x110e2w st /\ ~st.done /\
   let post = FUNPOW Next 2 st in
   bareStateL3021 m ((14 =+ 64w) regs) 0x110e8w post”),
 ("vm_root_resource_safe_loop_witness", “?m ex regs st.
   vmRootResourcesCode021 m ex /\ regs 14 = 64w /\ regs 12 = 65w /\
   vmRootStopAfter021 64w 65w 2 /\ bareStateL3021 m regs 0x110e8w st /\ ~st.done /\
   let post = FUNPOW Next 6 st in
   bareStateL3021 m ((14 =+ 256w) ((9 =+ 128w) regs)) 0x110f0w post”),
 ("vm_root_resource_fallback_safe_execution", “?m ex regs st.
   vmRootResourcesCode021 m ex /\ regs 14 = 0w /\ regs 12 = 65w /\
   bareStateL3021 m regs 0x110e2w st /\ ~st.done /\
   bareStateL3021 m ((14 =+ 256w) ((9 =+ 128w) regs)) 0x110f0w (FUNPOW Next 8 st)”),
 ("vm_root_resource_final_double_wrap_execution", “?m ex regs st.
   vmRootResourcesCode021 m ex /\
   regs 14 = 0x4000000000000000w /\ regs 12 = 0x4000000000000001w /\
   bareStateL3021 m regs 0x110e8w st /\ ~st.done /\
   bareStateL3021 m ((14 =+ 0w) ((9 =+ 0x8000000000000000w) regs))
     0x110f0w (FUNPOW Next 6 st)”)
];
