(* Draft contracts for the locked __libc_malloc_impl comparison.  The bytes
   describe a decoded path only; allocator execution remains UNKNOWN. *)
Definition allocatorMallocPrefixBytes021_def:
 allocatorMallocPrefixBytes021 : (word64 # word8) list =
  [(0x4d64ew,0x39w);(0x4d64fw,0x71w);(0x4d650w,0x06w);(0x4d651w,0xfcw);
   (0x4d652w,0x22w);(0x4d653w,0xf8w);(0x4d654w,0x26w);(0x4d655w,0xf4w);
   (0x4d656w,0x4aw);(0x4d657w,0xf0w);(0x4d658w,0x4ew);(0x4d659w,0xecw);
   (0x4d65aw,0x52w);(0x4d65bw,0xe8w);(0x4d65cw,0x56w);(0x4d65dw,0xe4w);
   (0x4d65ew,0xf9w);(0x4d65fw,0x75w);(0x4d660w,0xfdw);(0x4d661w,0x35w);
   (0x4d662w,0x85w);(0x4d663w,0x81w);(0x4d664w,0x63w);(0x4d665w,0x62w);
   (0x4d666w,0xb5w);(0x4d667w,0x02w)]
End
Definition allocatorMallocCode021_def:
 allocatorMallocCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) allocatorMallocPrefixBytes021
End
Definition allocatorMallocSavedMem021_def:
 allocatorMallocSavedMem021 (m:word64 -> word8 option) (r:num -> word64) =
   storeLE021 SOME
    (storeLE021 SOME
     (storeLE021 SOME
      (storeLE021 SOME
       (storeLE021 SOME
        (storeLE021 SOME
         (storeLE021 SOME m (r 2 - 0x38w) (r 21))
           (r 2 - 0x30w) (r 20))
          (r 2 - 0x28w) (r 19))
         (r 2 - 0x20w) (r 18))
        (r 2 - 0x18w) (r 9))
       (r 2 - 0x10w) (r 8))
      (r 2 - 0x08w) (r 1)
End
Definition allocatorMallocSavedTotalMem021_def:
 allocatorMallocSavedTotalMem021 (s:riscv_state) (r:num -> word64) =
   storeLE021 I
    (storeLE021 I
     (storeLE021 I
      (storeLE021 I
       (storeLE021 I
        (storeLE021 I
         (storeLE021 I s.MEM8 (r 2 - 0x38w) (r 21))
           (r 2 - 0x30w) (r 20))
          (r 2 - 0x28w) (r 19))
         (r 2 - 0x20w) (r 18))
        (r 2 - 0x18w) (r 9))
       (r 2 - 0x10w) (r 8))
      (r 2 - 0x08w) (r 1)
End
Definition allocatorMallocPrefixRegs021_def:
 allocatorMallocPrefixRegs021 (r:num -> word64) =
   (11 =+ 0x7fffffffffffefffw) ((2 =+ (r 2 - 0x40w)) r)
End
Definition allocatorMallocStackSafe021_def:
 allocatorMallocStackSafe021 (r:num -> word64) <=>
   (r 2) && 0x07w = 0w /\ w2n (r 2) >= 0x40 /\
   EVERY (λ(p,b). w2n p < w2n (r 2 - 0x40w) \/
                   w2n (r 2) <= w2n p) allocatorMallocPrefixBytes021
End
val goals = [
 ("allocator_malloc_prefix_to_size_compare", “!m ex r st.
   allocatorMallocCode021 m ex /\
   allocatorMallocStackSafe021 r /\ bareStateL3021 m r 0x4d64ew st ==>
   let post = FUNPOW Next 11 st in
   bareStateL3021 (allocatorMallocSavedMem021 m r)
     (allocatorMallocPrefixRegs021 r) 0x4d664w post /\
   allocatorMallocCode021 (allocatorMallocSavedMem021 m r) ex /\
   (!p. post.MEM8 p = allocatorMallocSavedTotalMem021 st r p) /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode /\
   (MCSR post).mtohost = (MCSR st).mtohost” ),
 ("allocator_malloc_size_comparison_step", “!m ex r st.
   allocatorMallocCode021 m ex /\ bareStateL3021 m r 0x4d664w st ==>
   let post = Next st in
   bareStateL3021 m r
     (if r 10 <+ r 11 then 0x4d688w else 0x4d668w) post /\
   post.MEM8 = st.MEM8 /\ post.procID = st.procID /\
   post.done = st.done /\ post.c_ExitCode = st.c_ExitCode /\
   (MCSR post).mtohost = (MCSR st).mtohost” ),
 ("allocator_malloc_size_guard_512_witness", “?m ex r st.
   allocatorMallocCode021 m ex /\ allocatorMallocStackSafe021 r /\
   r 2 = 512w /\ r 10 = 512w /\ bareStateL3021 m r 0x4d64ew st /\ ~st.done /\
   let post = FUNPOW Next 12 st in
   bareStateL3021 (allocatorMallocSavedMem021 m r)
     (allocatorMallocPrefixRegs021 r) 0x4d688w post /\
   allocatorMallocCode021 (allocatorMallocSavedMem021 m r) ex /\
   (!p. post.MEM8 p = allocatorMallocSavedTotalMem021 st r p) /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode /\
   (MCSR post).mtohost = (MCSR st).mtohost” ),
 ("allocator_malloc_size_guard_equality_witness", “?m ex r st.
   allocatorMallocCode021 m ex /\ allocatorMallocStackSafe021 r /\
   r 2 = 512w /\ r 10 = 0x7fffffffffffefffw /\
   bareStateL3021 m r 0x4d64ew st /\ ~st.done /\
   let post = FUNPOW Next 12 st in
   bareStateL3021 (allocatorMallocSavedMem021 m r)
     (allocatorMallocPrefixRegs021 r) 0x4d668w post /\
   allocatorMallocCode021 (allocatorMallocSavedMem021 m r) ex /\
   (!p. post.MEM8 p = allocatorMallocSavedTotalMem021 st r p) /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode /\
   (MCSR post).mtohost = (MCSR st).mtohost” )
];
