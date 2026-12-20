(* vm_root return tail, locked ELF bytes [0x1111e,0x1112a). *)
Definition vmRootReturnBytes021_def:
 vmRootReturnBytes021 : (word64 # word8) list =
  [(0x1111ew,0xe2w);(0x1111fw,0x60w);(0x11120w,0x42w);(0x11121w,0x64w);
   (0x11122w,0xa2w);(0x11123w,0x64w);(0x11124w,0x02w);(0x11125w,0x69w);
   (0x11126w,0x05w);(0x11127w,0x61w);(0x11128w,0x82w);(0x11129w,0x80w)]
End
Definition vmRootReturnCode021_def:
 vmRootReturnCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) vmRootReturnBytes021
End
Definition vmRootReturnFrame021_def:
 vmRootReturnFrame021 (mem:word64 -> word8 option) (sp:word64)
                      (ra:word64) (s0:word64) (s1:word64) (s2:word64) <=>
   sp && 15w = 0w /\
   readLE021 8 mem sp = SOME s2 /\
   readLE021 8 mem (sp + 8w) = SOME s1 /\
   readLE021 8 mem (sp + 16w) = SOME s0 /\
   readLE021 8 mem (sp + 24w) = SOME ra
End
val goals = [
 ("vm_root_return", “!m ex regs st (ra:word64) (s0:word64) (s1:word64) (s2:word64).
   vmRootReturnCode021 m ex /\
   vmRootReturnFrame021 m (regs 2) ra s0 s1 s2 /\
   bareStateL3021 m regs 0x1111ew st ==>
   let post = FUNPOW Next 6 st in
   let rr = (2 =+ (regs 2 + 32w))
             ((18 =+ s2) ((9 =+ s1) ((8 =+ s0) ((1 =+ ra) regs)))) in
   bareStateL3021 m rr (ra && ~~~1w) post /\
   post.MEM8 = st.MEM8 /\ post.procID = st.procID /\
   post.done = st.done /\ post.c_ExitCode = st.c_ExitCode /\
   GPR 1w post = ra /\ GPR 2w post = regs 2 + 32w /\
   GPR 8w post = s0 /\ GPR 9w post = s1 /\ GPR 18w post = s2 /\
   hostFrameL3021 st post”),
 ("vm_root_return_witness", “!(ra:word64) (s0:word64) (s1:word64) (s2:word64). ?m ex regs st.
   vmRootReturnCode021 m ex /\
   vmRootReturnFrame021 m (regs 2) ra s0 s1 s2 /\
   bareStateL3021 m regs 0x1111ew st /\ ~st.done /\
   regs 1 <> ra /\ regs 8 <> s0 /\ regs 9 <> s1 /\ regs 18 <> s2 /\
   regs 2 && 15w = 0w”)
];
