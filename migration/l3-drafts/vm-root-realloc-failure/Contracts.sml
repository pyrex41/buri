open buriL3VmRootNullDraftTheory;
val goals = [
 ("vm_root_null_to_fprintf_entry", “!m ex regs st p stream.
   vmRootBranchA021 m ex /\ vmRootFatalCode021 m ex /\
   bareStateL3021 m regs 0x110fcw st /\ regs 10 = 0w /\
   readLE021 8 m 0x61758w = SOME p /\ readLE021 8 m p = SOME stream ==>
   bareStateL3021 m ((1 =+ 0x1114cw)
     ((12 =+ 0x5b010w) ((11 =+ 0x5cd16w) ((10 =+ stream) regs))))
     0x4f710w (FUNPOW Next 10 st) /\
   GPR 10w (FUNPOW Next 10 st) = stream /\
   GPR 11w (FUNPOW Next 10 st) = 0x5cd16w /\
   GPR 12w (FUNPOW Next 10 st) = 0x5b010w /\
   GPR 1w (FUNPOW Next 10 st) = 0x1114cw /\
   hostFrameL3021 st (FUNPOW Next 10 st) /\
   (!a. (FUNPOW Next 10 st).MEM8 a = st.MEM8 a)” ),
 ("vm_root_null_fprintf_joint_witness", “?m ex regs st p stream.
   vmRootBranchA021 m ex /\ vmRootFatalCode021 m ex /\
   bareStateL3021 m regs 0x110fcw st /\ regs 10 = 0w /\
   readLE021 8 m 0x61758w = SOME p /\ readLE021 8 m p = SOME stream /\
   (!a. (FUNPOW Next 10 st).MEM8 a = st.MEM8 a) /\ ~st.done” )
];
