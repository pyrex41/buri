(* Locked __libc_realloc entry prefix and null delegation bytes from the
   v0.21 allocator symbol in migration/rv64-allocator.json. Execution remains
   unknown; these statements concern only the decoded machine path. *)
Definition allocatorGuardPrefixBytes021_def:
 allocatorGuardPrefixBytes021 : (word64 # word8) list =
  [(0x4e1f6w,0x0dw);(0x4e1f7w,0xc9w);
   (0x4e1f8w,0x5dw);(0x4e1f9w,0x71w);
   (0x4e1faw,0x86w);(0x4e1fbw,0xe4w);
   (0x4e1fcw,0xa2w);(0x4e1fdw,0xe0w);
   (0x4e1few,0x26w);(0x4e1ffw,0xfcw);
   (0x4e200w,0x4aw);(0x4e201w,0xf8w);
   (0x4e202w,0x4ew);(0x4e203w,0xf4w);
   (0x4e204w,0x52w);(0x4e205w,0xf0w);
   (0x4e206w,0x56w);(0x4e207w,0xecw);
   (0x4e208w,0x5aw);(0x4e209w,0xe8w);
   (0x4e20aw,0x5ew);(0x4e20bw,0xe4w);
   (0x4e20cw,0x79w);(0x4e20dw,0x76w);
   (0x4e20ew,0x7dw);(0x4e20fw,0x36w);
   (0x4e210w,0x05w);(0x4e211w,0x82w);
   (0x4e212w,0x63w);(0x4e213w,0xe0w);
   (0x4e214w,0xc5w);(0x4e215w,0x02w)]
End
Definition allocatorNullDelegateBytes021_def:
 allocatorNullDelegateBytes021 : (word64 # word8) list =
  [(0x4e228w,0x2ew);(0x4e229w,0x85w);
   (0x4e22aw,0x17w);(0x4e22bw,0xf3w);(0x4e22cw,0xffw);(0x4e22dw,0xffw);
   (0x4e22ew,0x67w);(0x4e22fw,0x00w);(0x4e230w,0x43w);(0x4e231w,0x42w)]
End
Definition allocatorGuardCode021_def:
 allocatorGuardCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) allocatorGuardPrefixBytes021 /\
   EVERY (λ(p,b). m p = SOME b /\ ex p) allocatorNullDelegateBytes021
End
Definition allocatorGuardSavedMem021_def:
 allocatorGuardSavedMem021 (m:word64 -> word8 option) (r:num -> word64) =
   storeLE021 SOME
    (storeLE021 SOME
     (storeLE021 SOME
      (storeLE021 SOME
       (storeLE021 SOME
        (storeLE021 SOME
         (storeLE021 SOME
          (storeLE021 SOME
            (storeLE021 SOME m (r 2 - 0x48w) (r 23))
            (r 2 - 0x08w) (r 1))
          (r 2 - 0x10w) (r 8))
         (r 2 - 0x18w) (r 9))
        (r 2 - 0x20w) (r 18))
       (r 2 - 0x28w) (r 19))
      (r 2 - 0x30w) (r 20))
     (r 2 - 0x38w) (r 21))
    (r 2 - 0x40w) (r 22)
End
Definition allocatorGuardSavedTotalMem021_def:
 allocatorGuardSavedTotalMem021 (s:riscv_state) (r:num -> word64) =
   storeLE021 I
    (storeLE021 I
     (storeLE021 I
      (storeLE021 I
       (storeLE021 I
        (storeLE021 I
         (storeLE021 I
          (storeLE021 I
            (storeLE021 I s.MEM8 (r 2 - 0x48w) (r 23))
            (r 2 - 0x08w) (r 1))
          (r 2 - 0x10w) (r 8))
         (r 2 - 0x18w) (r 9))
        (r 2 - 0x20w) (r 18))
       (r 2 - 0x28w) (r 19))
      (r 2 - 0x30w) (r 20))
     (r 2 - 0x38w) (r 21))
    (r 2 - 0x40w) (r 22)
End
Definition allocatorGuardRegs021_def:
 allocatorGuardRegs021 (r:num -> word64) =
   (12 =+ 0x7fffffffffffefffw) ((2 =+ (r 2 - 0x50w)) r)
End
val goals = [
 ("allocator_nonnull_prefix_to_size_guard", “!m ex r st.
   allocatorGuardCode021 m ex /\ r 10 <> 0w /\
   (r 2) && 0x0fw = 0w /\ w2n (r 2) >= 0x50 /\
   (0x4e232 <= w2n (r 2 - 0x50w) \/ w2n (r 2) <= 0x4e1f6) /\
   bareStateL3021 m r 0x4e1f6w st ==>
   let post = FUNPOW Next 14 st in
   bareStateL3021 (allocatorGuardSavedMem021 m r)
     (allocatorGuardRegs021 r) 0x4e212w post /\
   allocatorGuardCode021 (allocatorGuardSavedMem021 m r) ex /\
   GPR 10w post = r 10 /\ GPR 11w post = r 11 /\
   GPR 12w post = 0x7fffffffffffefffw /\
   GPR 2w post = r 2 - 0x50w /\
   (!p. post.MEM8 p = allocatorGuardSavedTotalMem021 st r p) /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode” ),
 ("allocator_size_guard_two_way", “!m ex r st.
   allocatorGuardCode021 m ex /\ bareStateL3021 m r 0x4e212w st ==>
   let post = Next st in
   bareStateL3021 m r (if r 11 <+ r 12 then 0x4e232w else 0x4e216w) post /\
   hostFrameL3021 st post /\ (!p. post.MEM8 p = st.MEM8 p)” ),
 ("allocator_null_delegation", “!m ex r st.
   allocatorGuardCode021 m ex /\ r 10 = 0w /\
   bareStateL3021 m r 0x4e1f6w st ==>
   let post = FUNPOW Next 4 st in
   bareStateL3021 m
     ((6 =+ 0x4d22aw) ((10 =+ r 11) r)) 0x4d64ew post /\
   GPR 10w post = r 11 /\ GPR 11w post = r 11 /\
   GPR 6w post = 0x4d22aw /\ hostFrameL3021 st post /\
   (!p. post.MEM8 p = st.MEM8 p) /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode” ),
 ("allocator_guard_entry_witness", “?m ex r st.
   allocatorGuardCode021 m ex /\ bareStateL3021 m r 0x4e1f6w st /\
   r 10 <> 0w /\ ~st.done” ),
 ("allocator_nonnull_prefix_reachability_witness", “?m ex r st.
   allocatorGuardCode021 m ex /\ bareStateL3021 m r 0x4e1f6w st /\
   r 10 <> 0w /\ (r 2) && 0x0fw = 0w /\ w2n (r 2) >= 0x50 /\
   (0x4e232 <= w2n (r 2 - 0x50w) \/ w2n (r 2) <= 0x4e1f6) /\ ~st.done” ),
 ("allocator_null_branch_witness", “?m ex r st.
   allocatorGuardCode021 m ex /\ bareStateL3021 m r 0x4e1f6w st /\
   r 10 = 0w /\ ~st.done /\
   let post = FUNPOW Next 4 st in
   bareStateL3021 m ((6 =+ 0x4d22aw) ((10 =+ r 11) r)) 0x4d64ew post /\
   hostFrameL3021 st post /\ GPR 10w post = r 11 /\
   (!p. post.MEM8 p = st.MEM8 p)” ),
 ("allocator_size_guard_taken_witness", “?m ex r st.
   allocatorGuardCode021 m ex /\ bareStateL3021 m r 0x4e1f6w st /\
   r 10 <> 0w /\ (r 2) && 0x0fw = 0w /\ w2n (r 2) >= 0x50 /\
   (0x4e232 <= w2n (r 2 - 0x50w) \/ w2n (r 2) <= 0x4e1f6) /\
   r 11 = 0w /\ ~st.done /\
   let post = FUNPOW Next 14 st in
   bareStateL3021 (allocatorGuardSavedMem021 m r)
     (allocatorGuardRegs021 r) 0x4e212w post /\
   (!p. post.MEM8 p = allocatorGuardSavedTotalMem021 st r p) /\
   (allocatorGuardRegs021 r) 11 <+ (allocatorGuardRegs021 r) 12 /\
   let branch = Next post in
   bareStateL3021 (allocatorGuardSavedMem021 m r) (allocatorGuardRegs021 r)
     0x4e232w branch /\ hostFrameL3021 post branch” ),
 ("allocator_size_guard_fallthrough_witness", “?m ex r st.
   allocatorGuardCode021 m ex /\ bareStateL3021 m r 0x4e1f6w st /\
   r 10 <> 0w /\ (r 2) && 0x0fw = 0w /\ w2n (r 2) >= 0x50 /\
   (0x4e232 <= w2n (r 2 - 0x50w) \/ w2n (r 2) <= 0x4e1f6) /\
   r 11 = 0x7fffffffffffefffw /\ ~st.done /\
   let post = FUNPOW Next 14 st in
   bareStateL3021 (allocatorGuardSavedMem021 m r)
     (allocatorGuardRegs021 r) 0x4e212w post /\
   (!p. post.MEM8 p = allocatorGuardSavedTotalMem021 st r p) /\
   (allocatorGuardRegs021 r) 12 <=+ (allocatorGuardRegs021 r) 11 /\
   let branch = Next post in
   bareStateL3021 (allocatorGuardSavedMem021 m r) (allocatorGuardRegs021 r)
     0x4e216w branch /\ hostFrameL3021 post branch” )
];
