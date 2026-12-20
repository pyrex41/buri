(* Statement-only projection from migration/rv64-allocator.json, ELF v0.21
   revision 264d552e81bbd81e7005620435379cd84c62cadd, symbol realloc at
   0x4e1ee, size 8. Byte SHA256 is
   6904b729777635902da20058470733f1d3b99e4b97f64097cd6a094681fb980d.
   The locked artifact records execution=UNKNOWN. *)
Definition allocatorReallocEntryBytes021_def:
 allocatorReallocEntryBytes021 : (word64 # word8) list =
  [(0x4e1eew,0x17w);(0x4e1efw,0x03w);(0x4e1f0w,0x00w);(0x4e1f1w,0x00w);
   (0x4e1f2w,0x67w);(0x4e1f3w,0x00w);(0x4e1f4w,0x83w);(0x4e1f5w,0x00w)]
End

Definition allocatorReallocEntryCode021_def:
 allocatorReallocEntryCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) allocatorReallocEntryBytes021
End

val goals = [
 ("allocator_realloc_entry_projection", “
   LENGTH allocatorReallocEntryBytes021 = 8 /\
   MAP FST allocatorReallocEntryBytes021 =
     [0x4e1eew;0x4e1efw;0x4e1f0w;0x4e1f1w;0x4e1f2w;0x4e1f3w;0x4e1f4w;0x4e1f5w] /\
   MAP SND allocatorReallocEntryBytes021 = lockedAllocatorReallocProjection021 /\
   lockedAllocatorReallocProjection021 =
     [0x17w;0x03w;0x00w;0x00w;0x67w;0x00w;0x83w;0x00w] /\
   lockedAllocatorLibcReallocAddress021 = 0x4e1f6w” ),
 ("allocator_realloc_code_projection", “!m ex.
   allocatorReallocEntryCode021 m ex ==>
   !i. i < 8 ==> m (0x4e1eew + n2w i) =
     SOME (EL i [0x17w;0x03w;0x00w;0x00w;0x67w;0x00w;0x83w;0x00w]) /\
     ex (0x4e1eew + n2w i)” ),
 ("allocator_realloc_two_step_forwarding", “!m ex regs st.
   allocatorReallocEntryCode021 m ex /\ bareStateL3021 m regs 0x4e1eew st ==>
   let post = FUNPOW Next 2 st in
   bareStateL3021 m ((6 =+ 0x4e1eew) regs) 0x4e1f6w post /\
   GPR 6w post = 0x4e1eew /\ GPR 1w post = regs 1 /\
   GPR 10w post = regs 10 /\ GPR 11w post = regs 11 /\
   GPR 12w post = regs 12 /\ GPR 13w post = regs 13 /\
   GPR 14w post = regs 14 /\ GPR 15w post = regs 15 /\
   GPR 16w post = regs 16 /\ GPR 17w post = regs 17 /\
   hostFrameL3021 st post /\ (!p. post.MEM8 p = st.MEM8 p)” ),
 ("allocator_realloc_entry_nonhalted_witness", “?m ex regs st.
   allocatorReallocEntryCode021 m ex /\
   bareStateL3021 m regs 0x4e1eew st /\ ~st.done” )
];
