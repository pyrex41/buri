(* Statement-only first packet: vm_root through its realloc call. *)
Definition vmRootBytes021_def:
 vmRootBytes021 : (word64 # word8) list =
   [(0x110f0w,0x93w);(0x110f1w,0x95w);(0x110f2w,0x34w);(0x110f3w,0x00w);
    (0x110f4w,0x97w);(0x110f5w,0xd0w);(0x110f6w,0x03w);(0x110f7w,0x00w);
    (0x110f8w,0xe7w);(0x110f9w,0x80w);(0x110faw,0xa0w);(0x110fbw,0x0fw)]
End

Definition vmRootCode021_def:
 vmRootCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) vmRootBytes021
End

(* The segment boundary is deliberately at the indirect call instruction.
   The continuation link is PC+4; argument registers are exposed as state
   values so later statements can constrain them from the preceding setup. *)
Definition vmRootReallocEntry021_def:
 vmRootReallocEntry021 m ex regs st <=>
   vmRootCode021 m ex /\ bareStateL3021 m regs 0x110f0w st
End


val goals = [
 ("vm_root_realloc_call", “!m ex regs st.
   vmRootReallocEntry021 m ex regs st ==>
   let post = FUNPOW Next 3 st in
   bareStateL3021 m ((1 =+ 0x110fcw) ((11 =+ (regs 9 << 3)) regs))
     0x4e1eew post /\
   GPR 10w post = regs 10 /\ GPR 11w post = (regs 9 << 3) /\
   GPR 1w post = 0x110fcw /\ hostFrameL3021 st post /\
   (!p. post.MEM8 p = st.MEM8 p) /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode”),
 ("vm_root_realloc_call_witness", “!capacity pointer:word64. ?m ex regs st.
   vmRootCode021 m ex /\
   regs 9 = capacity /\ regs 10 = pointer /\
   bareStateL3021 m regs 0x110f0w st /\ ~st.done”)
];
