(* Statement-only draft for migration/l3-queue.json: vm-root-allocator-size.
   The input word is kept distinct from its natural-number request until the
   request bridge is applied.  allocatorSizeSuccess021 is size-independent. *)
val goals = [
 ("allocator_size_limit_word_projection", “
   allocatorSizeLimit021 = 2 ** 63 - 4097 /\
   allocatorSizeLimitWord021 = 0x7fffffffffffefffw /\
   w2n allocatorSizeLimitWord021 = allocatorSizeLimit021” ),

 (* Same entry state, nonnull backing: entry forwarding (2), realloc prefix
    (14), then the actual unsigned compare (1).  This is a desired composed
    statement; it is not supplied by the current individual prefix theorem. *)
 ("allocator_size_nonnull_same_state_comparison", “!m ex r st.
   allocatorSizeComparedCode021 m ex /\
   r 10 <> 0w /\ (r 2) && 0x0fw = 0w /\ w2n (r 2) >= 0x50 /\
   (0x4e232 <= w2n (r 2 - 0x50w) \/ w2n (r 2) <= 0x4e1f6) /\
   r 1 = 0x110fcw /\ bareStateL3021 m r 0x4e1eew st ==>
   let post = FUNPOW Next 17 st in
   let reallocRegs = (6 =+ 0x4e1eew) r in
   bareStateL3021 (allocatorGuardSavedMem021 m reallocRegs)
     (allocatorGuardRegs021 reallocRegs)
     (if r 11 <+ allocatorSizeLimitWord021 then 0x4e232w else 0x4e216w)
     post /\
   GPR 10w post = r 10 /\ GPR 11w post = r 11 /\
   GPR 1w post = r 1 /\ GPR 6w post = 0x4e1eew /\
   GPR 12w post = allocatorSizeLimitWord021 /\
   (w2n (r 11) < allocatorSizeLimit021 <=>
      r 11 <+ allocatorSizeLimitWord021) /\
   allocatorGuardCode021 (allocatorGuardSavedMem021 m reallocRegs) ex /\
   (!p. post.MEM8 p = allocatorGuardSavedTotalMem021 st reallocRegs p) /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode /\
   (MCSR post).mtohost = (MCSR st).mtohost” ),

 (* Same entry state, null backing: the realloc null delegation forwards the
    received x11 word to malloc x10; malloc setup then performs its real
    comparison at 0x4d664.  Total is 2 + 4 + 11 + 1 steps. *)
 ("allocator_size_null_same_state_comparison", “!m ex r st.
   allocatorSizeComparedCode021 m ex /\ r 10 = 0w /\ r 1 = 0x110fcw /\
   allocatorMallocStackSafe021
     ((10 =+ r 11) ((6 =+ 0x4d22aw) r)) /\
   bareStateL3021 m r 0x4e1eew st ==>
   let mallocRegs =
       allocatorMallocPrefixRegs021
         ((10 =+ r 11) ((6 =+ 0x4d22aw) r)) in
   let post = FUNPOW Next 18 st in
   bareStateL3021 (allocatorMallocSavedMem021 m
       ((10 =+ r 11) ((6 =+ 0x4d22aw) r))) mallocRegs
     (if r 11 <+ allocatorSizeLimitWord021 then 0x4d688w else 0x4d668w)
     post /\
   GPR 10w post = r 11 /\ GPR 11w post = allocatorSizeLimitWord021 /\
   GPR 1w post = r 1 /\ GPR 6w post = 0x4d22aw /\
   (w2n (r 11) < allocatorSizeLimit021 <=>
      r 11 <+ allocatorSizeLimitWord021) /\
   allocatorMallocCode021 (allocatorMallocSavedMem021 m
       ((10 =+ r 11) ((6 =+ 0x4d22aw) r))) ex /\
   (!p. post.MEM8 p = allocatorMallocSavedTotalMem021
       (FUNPOW Next 6 st)
       ((10 =+ r 11) ((6 =+ 0x4d22aw) r)) p) /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode /\
   (MCSR post).mtohost = (MCSR st).mtohost” ),

 (* The >= side is the real failure path.  The failure precondition makes
    caller RA, aligned writable stack, errno word mapping and separation
    explicit.  No request-size conclusion is a premise. *)
 ("allocator_size_nonnull_oversize_returns_null", “!m ex r entry.
   allocatorSizeFullCode021 m ex /\ allocatorSizeFailurePre021 m ex r /\
   r 10 <> 0w /\
   ~(r 11 <+ allocatorSizeLimitWord021) /\
   bareStateL3021 m r 0x4e1eew entry ==>
   let branchState = FUNPOW Next 17 entry in
   let reallocRegs = (6 =+ 0x4e1eew) r in
   bareStateL3021 (allocatorGuardSavedMem021 m reallocRegs)
     (allocatorGuardRegs021 reallocRegs) 0x4e216w branchState /\
   GPR 6w branchState = 0x4e1eew /\
   (!i. 0 < i /\ i < 38 ==>
      PC (FUNPOW Next i entry) <> GPR 1w entry) /\
   PC (FUNPOW Next 38 entry) = GPR 1w entry /\
   GPR 10w (FUNPOW Next 38 entry) = 0w /\
   GPR 1w (FUNPOW Next 38 entry) = r 1 /\
   GPR 2w (FUNPOW Next 38 entry) = r 2 /\
   GPR 8w (FUNPOW Next 38 entry) = r 8 /\
   GPR 9w (FUNPOW Next 38 entry) = r 9 /\
   GPR 18w (FUNPOW Next 38 entry) = r 18 /\
   GPR 19w (FUNPOW Next 38 entry) = r 19 /\
   GPR 20w (FUNPOW Next 38 entry) = r 20 /\
   GPR 21w (FUNPOW Next 38 entry) = r 21 /\
   GPR 22w (FUNPOW Next 38 entry) = r 22 /\
   GPR 23w (FUNPOW Next 38 entry) = r 23 /\
   GPR 24w (FUNPOW Next 38 entry) = r 24 /\
   GPR 25w (FUNPOW Next 38 entry) = r 25 /\
   GPR 26w (FUNPOW Next 38 entry) = r 26 /\
   GPR 27w (FUNPOW Next 38 entry) = r 27 /\
   (!p. (FUNPOW Next 38 entry).MEM8 p =
     allocatorSizeStoreWord4_021 I
       (allocatorGuardSavedTotalMem021 entry reallocRegs)
       (r 4 - 164w) 12w p)” ),
 ("allocator_size_null_oversize_returns_null", “!m ex r entry.
   allocatorSizeFullCode021 m ex /\ allocatorSizeFailurePre021 m ex r /\
   allocatorMallocStackSafe021 ((10 =+ r 11) ((6 =+ 0x4d22aw) r)) /\
   r 10 = 0w /\
   ~(r 11 <+ allocatorSizeLimitWord021) /\
   bareStateL3021 m r 0x4e1eew entry ==>
   let branchState = FUNPOW Next 18 entry in
   PC branchState = 0x4d668w /\ GPR 6w branchState = 0x4d22aw /\
   (!i. 0 < i /\ i < 35 ==>
      PC (FUNPOW Next i entry) <> GPR 1w entry) /\
   PC (FUNPOW Next 35 entry) = GPR 1w entry /\
   GPR 10w (FUNPOW Next 35 entry) = 0w /\
   GPR 1w (FUNPOW Next 35 entry) = r 1 /\
   GPR 2w (FUNPOW Next 35 entry) = r 2 /\
   GPR 8w (FUNPOW Next 35 entry) = r 8 /\
   GPR 9w (FUNPOW Next 35 entry) = r 9 /\
   GPR 18w (FUNPOW Next 35 entry) = r 18 /\
   GPR 19w (FUNPOW Next 35 entry) = r 19 /\
   GPR 20w (FUNPOW Next 35 entry) = r 20 /\
   GPR 21w (FUNPOW Next 35 entry) = r 21 /\
   GPR 22w (FUNPOW Next 35 entry) = r 22 /\
   GPR 23w (FUNPOW Next 35 entry) = r 23 /\
   GPR 24w (FUNPOW Next 35 entry) = r 24 /\
   GPR 25w (FUNPOW Next 35 entry) = r 25 /\
   GPR 26w (FUNPOW Next 35 entry) = r 26 /\
   GPR 27w (FUNPOW Next 35 entry) = r 27 /\
   (!p. (FUNPOW Next 35 entry).MEM8 p =
     allocatorSizeStoreWord4_021 I
       (allocatorMallocSavedTotalMem021 (FUNPOW Next 6 entry)
         ((10 =+ r 11) ((6 =+ 0x4d22aw) r)))
       (r 4 - 164w) 12w p)” ),

 (* Operational success does not contain a size test.  The implication below
    is the actual missing semantic claim: any nonnull return through either
    allocator path must have crossed the strict size guard. *)
 ("allocator_size_existing_backing_success_bound", “!m ex r st steps.
   allocatorSizeFullCode021 m ex /\ allocatorSizeFailurePre021 m ex r /\
   r 10 <> 0w /\
   bareStateL3021 m r 0x4e1eew st /\
   allocatorSizeReturnTrace021 st steps ==>
   w2n (r 11) < allocatorSizeLimit021” ),
 ("allocator_size_null_backing_success_bound", “!m ex r st steps.
   allocatorSizeFullCode021 m ex /\ allocatorSizeFailurePre021 m ex r /\
   allocatorMallocStackSafe021 ((10 =+ r 11) ((6 =+ 0x4d22aw) r)) /\
   r 10 = 0w /\
   bareStateL3021 m r 0x4e1eew st /\
   allocatorSizeReturnTrace021 st steps ==>
   w2n (r 11) < allocatorSizeLimit021” ),

 (* Bridge the allocator result to mathematical growth requests and the
    512-byte empty-state fallback.  These conclusions must be derived from
    the operational success bounds above, not assumed in their premises. *)
 ("allocator_size_existing_growth_request_bound", “!m ex r st cap floor count steps.
   allocatorSizeFullCode021 m ex /\ allocatorSizeFailurePre021 m ex r /\
   r 10 <> 0w /\
   vmRootResourceInvariant021 floor count cap /\ count = cap /\
   allocatorSizeReceivedRequest021 r (16 * cap) /\
   bareStateL3021 m r 0x4e1eew st /\
   allocatorSizeReturnTrace021 st steps ==>
   16 * cap < allocatorSizeLimit021 /\
   w2n (r 11) = 16 * cap” ),
 ("allocator_size_null_fallback_or_growth_bound", “!m ex r st cap floor count request steps.
   allocatorSizeFullCode021 m ex /\ allocatorSizeFailurePre021 m ex r /\
   allocatorMallocStackSafe021 ((10 =+ r 11) ((6 =+ 0x4d22aw) r)) /\
   r 10 = 0w /\
   vmRootResourceInvariant021 floor count cap /\
   (request = 512 \/ (count = cap /\ request = 16 * cap)) /\
   allocatorSizeReceivedRequest021 r request /\
   bareStateL3021 m r 0x4e1eew st /\
   allocatorSizeReturnTrace021 st steps ==>
   request < allocatorSizeLimit021 /\ w2n (r 11) = request” ),
 ("allocator_size_received_word_wrap_witness", “
   ?request. request = 2 ** 64 /\
     allocatorSizeReceivedRequest021 (K (0w:word64)) request /\
     w2n (n2w request:word64) = 0 /\
     w2n (0w:word64) < allocatorSizeLimit021 /\
     ~(request < allocatorSizeLimit021)” ),
 ("allocator_size_nonnull_oversized_entry_witness", “?m ex r st.
   allocatorSizeFullCode021 m ex /\ allocatorSizeFailurePre021 m ex r /\
   r 10 <> 0w /\ r 11 = allocatorSizeLimitWord021 /\
   bareStateL3021 m r 0x4e1eew st /\ ~st.done” ),
 ("allocator_size_null_oversized_entry_witness", “?m ex r st.
   allocatorSizeFullCode021 m ex /\ allocatorSizeFailurePre021 m ex r /\
   r 10 = 0w /\ r 11 = allocatorSizeLimitWord021 /\
   allocatorMallocStackSafe021 ((10 =+ r 11) ((6 =+ 0x4d22aw) r)) /\
   bareStateL3021 m r 0x4e1eew st /\ ~st.done” ),
 ("allocator_size_small_success_trace_witness", “?m ex r st steps.
   allocatorSizeFullCode021 m ex /\ allocatorSizeFailurePre021 m ex r /\
   allocatorMallocStackSafe021 ((10 =+ r 11) ((6 =+ 0x4d22aw) r)) /\
   r 1 = 0x110fcw /\ r 10 = 0w /\ r 11 = 512w /\
   bareStateL3021 m r 0x4e1eew st /\
   allocatorSizeReturnTrace021 st steps” ),
 ("allocator_size_existing_success_trace_witness", “?m ex r st steps.
   allocatorSizeFullCode021 m ex /\ allocatorSizeFailurePre021 m ex r /\
   r 10 <> 0w /\ r 11 = 1024w /\
   vmRootResourceInvariant021 0 64 64 /\
   allocatorSizeReceivedRequest021 r (16 * 64) /\
   bareStateL3021 m r 0x4e1eew st /\
   allocatorSizeReturnTrace021 st steps” )
];
