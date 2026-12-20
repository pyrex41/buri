(* vm_root at the locked ELF interval [0x110c0,0x110cc). *)
Definition vmRootFrameBytes021_def:
 vmRootFrameBytes021 : (word64 # word8) list =
  [(0x110c0w,0x01w);(0x110c1w,0x11w);(0x110c2w,0x06w);(0x110c3w,0xecw);
   (0x110c4w,0x22w);(0x110c5w,0xe8w);(0x110c6w,0x26w);(0x110c7w,0xe4w);
   (0x110c8w,0x4aw);(0x110c9w,0xe0w);(0x110caw,0x2aw);(0x110cbw,0x84w)]
End
Definition vmRootFrameCode021_def:
 vmRootFrameCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) vmRootFrameBytes021
End
Definition vmRootFrameBase021_def:
 vmRootFrameBase021 (sp:word64) = sp - 32w
End
Definition vmRootFrameMem021_def:
 vmRootFrameMem021 put mem (r:num -> word64) =
  let s = r 2 in
  storeLE021 put
   (storeLE021 put
    (storeLE021 put
     (storeLE021 put mem (s - 8w) (r 1))
     (s - 16w) (r 8))
    (s - 24w) (r 9))
   (s - 32w) (r 18)
End
Definition vmRootFrameWrite021_def:
 vmRootFrameWrite021 (sp:word64) (p:word64) <=>
   w2n (p - (sp - 32w)) < 32
End
Definition vmRootFrameLayout021_def:
 vmRootFrameLayout021 ex (sp:word64) <=>
   sp && 15w = 0w /\
   (!p:word64 . ex p ==> 32 <= w2n (p - (sp - 32w)))
End
val goals = [
 ("vm_root_frame", “!m ex regs st.
   vmRootFrameCode021 m ex /\
   vmRootFrameLayout021 ex (regs 2) /\
   bareStateL3021 m regs 0x110c0w st ==>
   let post = FUNPOW Next 6 st in
   let base = vmRootFrameBase021 (regs 2) in
   let rr = (8 =+ regs 10) ((2 =+ base) regs) in
   bareStateL3021 (vmRootFrameMem021 SOME m regs) rr 0x110ccw post /\
   post.MEM8 = vmRootFrameMem021 I st.MEM8 regs /\
   (!p:word64 . ~vmRootFrameWrite021 (regs 2) p ==>
      vmRootFrameMem021 SOME m regs p = m p) /\
   readLE021 8 (vmRootFrameMem021 SOME m regs) (base + 24w) = SOME (regs 1) /\
   readLE021 8 (vmRootFrameMem021 SOME m regs) (base + 16w) = SOME (regs 8) /\
   readLE021 8 (vmRootFrameMem021 SOME m regs) (base + 8w) = SOME (regs 9) /\
   readLE021 8 (vmRootFrameMem021 SOME m regs) base = SOME (regs 18) /\
   base && 15w = 0w /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode”),
 ("vm_root_frame_witness", “!arg ret:word64. ?m ex regs st.
   vmRootFrameCode021 m ex /\ vmRootFrameLayout021 ex (regs 2) /\
   bareStateL3021 m regs 0x110c0w st /\ ~st.done /\
   regs 1 = ret /\ regs 2 = 2048w /\ regs 10 = arg”)];
